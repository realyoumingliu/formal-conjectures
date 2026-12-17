#!/usr/bin/env python3
"""Full transitive verification of WOWII #190 unconditional theorem (Theorem_Master)."""
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN_SRC = ROOT / "_w" / "out" / "R34_190" / "lean_src"


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ blocks conservatively and line comments -- ...
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif text[i:i+2] == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def collect_transitive_modules(entry_mod: str) -> list[str]:
    seen = set()
    order = []
    imp_re = re.compile(r"^\s*import\s+WOWII190\.([A-Za-z0-9_]+)", re.MULTILINE)

    def dfs(mod: str) -> None:
        if mod in seen:
            return
        seen.add(mod)
        p = LEAN_SRC / f"{mod}.lean"
        if not p.exists():
            raise FileNotFoundError(f"Missing local module file: {p}")
        for m in imp_re.findall(p.read_text(encoding="utf-8")):
            dfs(m)
        order.append(mod)

    dfs(entry_mod)
    return order


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    mods = collect_transitive_modules("Theorem_Master")
    print(f"=== Transitive WOWII190 Closure of Theorem_Master ({len(mods)} modules) ===")
    local_hashes = {}
    for mod in mods:
        name = f"{mod}.lean"
        p = LEAN_SRC / name
        raw = p.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        h = sha256_file(p)
        local_hashes[name] = h
        has_sorry = bool(re.search(r"\bsorry\b", code))
        has_axiom = bool(re.search(r"^\s*axiom\b", code, flags=re.MULTILINE))
        has_native = bool(re.search(r"\bnative_decide\b", code))
        has_reduce_bool = bool(re.search(r"\bofReduceBool\b|\btrustCompiler\b", code))
        if has_sorry or has_axiom or has_native or has_reduce_bool:
            print(f"FAIL in {name}: sorry={has_sorry}, axiom={has_axiom}, native={has_native}, reduceBool={has_reduce_bool}")
            return 3
    print(f"  All {len(mods)} transitive modules passed code-only scan (0 sorry, 0 axiom, 0 native_decide).")

    # Verify all local SHA256s match remote SHA256s + fresh lake build + axiom check
    sha_args = " ".join(f"WOWII190/{m}.lean" for m in mods)
    remote_cmd = (
        f"cd /root/wowii190 && sha256sum {sha_args} && "
        "/root/.elan/bin/lake build WOWII190.Theorem_Master 2>&1 | tail -n 35 && "
        "/root/.elan/bin/lake env lean WOWII190/Theorem_Master.lean 2>&1 | grep -E 'depends on axioms|error:|sorry'"
    )
    print("\n=== Remote SHA256 Parity + Lake Build + Axiom Audit ===")
    proc = subprocess.run(
        [sys.executable, str(ROOT / "vast_proxy_ssh.py"), "run", "141.195.21.87", "47464", remote_cmd],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
    )
    print(proc.stdout)
    if proc.stderr:
        print("STDERR:", proc.stderr)
    if proc.returncode != 0:
        return proc.returncode

    mismatches = []
    for name, lh in local_hashes.items():
        if f"{lh}  WOWII190/{name}" not in proc.stdout:
            mismatches.append(name)
    if mismatches:
        print(f"SHA256 MISMATCHES: {mismatches}")
        return 2
    print(f"ALL {len(mods)}/{len(mods)} LOCAL == REMOTE SHA256 VERIFIED!")

    for thm in ("WOWII190.wowii_190_all_connected", "WOWII190.conjecture190_uncond", "WOWII190.conjecture190_s3_uncond"):
        expected = f"'{thm}' depends on axioms: [propext, choice, Quot.sound]"
        if expected not in proc.stdout:
            print(f"MISSING EXPECTED AXIOM AUDIT LINE: {expected}")
            return 4
    print("ALL MASTER UNCONDITIONAL AXIOM AUDITS CLEAN: [propext, choice, Quot.sound]!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
