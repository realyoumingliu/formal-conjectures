# WOWII Conjecture #190 — Complete 0-`sorry` Lean 4 Formalization

Complete, unconditional Lean 4.32.0-rc1 + Mathlib formalization of **Written on the Wall II (WOWII) Conjecture #190** (`363` transitive modules, `9,011` `lake build` jobs, `0 sorry`, `0 native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only).

- **Authors**: Xiqiu Yan (`yanxiqiu25@shphschool.com`, Shanghai Pinghe School) and Youming Liu (`youmingliu@wustl.edu`, Chongqing University of Technology)
- **Zenodo v2 Preprint & Archive**: https://doi.org/10.5281/zenodo.25337507 (Concept DOI: https://doi.org/10.5281/zenodo.25140111)
- **Upstream `formal-conjectures` PR**: https://github.com/google-deepmind/formal-conjectures/pull/10726

## Master Theorems (`WOWII190/Theorem_Master.lean`)

- `WOWII190.wowii_190_all_connected`: for every connected finite simple graph `G` (including `|V| = 1`), `(Ls G + 1) / 2 ≤ secondSmallestDegree G → IsTraceable G`.
- `WOWII190.conjecture190_uncond`: `[Nontrivial V]` version matching `WrittenOnTheWallII.GraphConjecture190.conjecture190` in `google-deepmind/formal-conjectures` verbatim.

## Reproducing the Build

```bash
lake exe cache get
lake build WOWII190.Theorem_Master
lake env lean WOWII190/Theorem_Master.lean
```
