> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# odd-prime-tree-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact finite obstructions, degree-excess identity (`Lemma excess`), Youssef-Almoreed `mult3` bound, and threshold certificate from **arXiv:2612.45069v1** (Qi Chen and Yuan Li, *"An odd prime labeling for any tree and a sharp feedback vertex threshold"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `5/9` public theorems use **zero axioms** and remaining `4/9` use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes the **finite obstructions, degree-excess identity, and rational threshold check** from arXiv:2612.45069v1:

- `order_le_4_pairwise_coprime`: `1, 3, 5, 7` are pairwise coprime.
- `k77_noncoprime_component_size_8`: `[3, 9, 15, 21, 27, 5, 25, 7]` in `oddLabels 14` form an 8-element connected component under `gcd > 1` (exceeding class size `7` of `K_{7,7}`).
- `k33_plus_2_apex_obstruction`: `[3, 9, 15, 5]` in `oddLabels 8` form a 4-element connected component under `gcd > 1` (unique order-8 exception in Theorem `apex (i)`).
- `oddMult3_pairwise_noncoprime`, `oddMult3_count_small`: Youssef-Almoreed necessary condition `alpha >= floor((n+1)/3)`.
- `excess_eq_m_sub_A_add_iso`, `excess_eq_h_add_r_sub_c_add_iso`, `excess_le_h_add_r_sub_1`: Lemma `excess` (a)-(c) for all finite degree lists `ds : List Nat`.
- `threshold_53_log_217_gt_200`: rational certificate `e < 2719/1000`, `e^4 < 217`, `53 * 4 = 212 > 200`.

It does **not** formalize the analytic rank inequalities above `200,000,000` or the full tree-labeling algorithm.

## Public Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `OddPrimeTreeCore.order_le_4_pairwise_coprime` | none (`0` axioms) |
| `OddPrimeTreeCore.k77_noncoprime_component_size_8` | none (`0` axioms) |
| `OddPrimeTreeCore.k33_plus_2_apex_obstruction` | none (`0` axioms) |
| `OddPrimeTreeCore.oddMult3_count_small` | none (`0` axioms) |
| `OddPrimeTreeCore.threshold_53_log_217_gt_200` | none (`0` axioms) |
| `OddPrimeTreeCore.oddMult3_pairwise_noncoprime` | `[propext, Classical.choice, Quot.sound]` |
| `OddPrimeTreeCore.excess_eq_m_sub_A_add_iso` | `[propext, Classical.choice, Quot.sound]` |
| `OddPrimeTreeCore.excess_eq_h_add_r_sub_c_add_iso` | `[propext, Classical.choice, Quot.sound]` |
| `OddPrimeTreeCore.excess_le_h_add_r_sub_1` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OddPrimeTreeCore.lean
shasum -a 256 -c SHA256SUMS.txt
```
