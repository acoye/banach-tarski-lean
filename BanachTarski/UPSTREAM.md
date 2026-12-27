# Upstream geometric proof

The Lean sources in this directory adapt the seven modules in the
`aetilley/banach-tarski` formalization at revision
`a920deea0a3f3207049f8201fc1e7a0bb8cf4c93`. Its Lake project pins Lean
4.25.0 and mathlib revision `2116c7f024a78346b2bd9d0d34642ce38a4d0731`.
An isolated `lake build` of the unmodified upstream checkout completed
with that lockfile. This repository uses Lean 4.36.0 and mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
[Upstream source and history](https://github.com/aetilley/banach-tarski/tree/a920deea0a3f3207049f8201fc1e7a0bb8cf4c93) · [Apache License, Version 2.0](../LICENSE)

The original `Basic.lean` is split at the Hausdorff paradox.
`Algebra.lean` proves the free-group result and its transfer through a free
action. `Basic.lean` imports it and proves the geometric results for the
sphere and closed ball. The remaining files retain their upstream module
names. Compatibility changes cover mathlib API names, explicit
noncomputability and proof steps affected by simplifier changes.

| Upstream proof affected | Lean 4.36 change |
| --- | --- |
| Matrix invertibility in `Common` and `GeometricUtils` | `Matrix.invertibleOfRightInverse` moved to `invertibleOfRightInverse`. `FixedPointLemma` uses `Matrix.mem_orthogonalGroup_iff` and its primed form to recover each matrix identity explicitly. |
| Projection onto the rotation plane in `Rot` | `orthogonalProjectionOnto` replaces `orthogonalProjection`. The two-component identity now follows from `Submodule.starProjection_add_starProjection_orthogonal`. |
| Reduced-word proofs in `SatoUtils` and `Algebra` | `List.prod_eq_pow_length`, `List.getLast?_eq_some_getLast` and `List.head?_eq_some_head` replace the old lemma names. The new `FreeGroup.toWord_of_zpow` simp rule must be withheld where the proof analyzes the unreduced expression. |
| Sphere and closed-ball geometry | The sphere, ball and Sato subgroup require explicit `noncomputable` declarations. The skew rotation composition proof unfolds its translation once and applies the rotation composition identity directly. |

On both toolchains, `#print axioms` for `free_group_of_rank_two_is_self_paradoxical`,
`sato_fg3_iso`, `hausdorff_paradox` and `banach_tarski_paradox_B3` reports
`propext`, `Classical.choice` and `Quot.sound`.

Upstream's `Paradoxical G E` provides two disjoint subsets of `E`, each
equidecomposable with all of `E`. Its definition allows unused source points.
The original spellings of `Equidecomposible` and the exported theorem
`banach_tarski_paradox_B3` are retained.
