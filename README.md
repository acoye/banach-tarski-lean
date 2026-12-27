# Banach–Tarski for the closed ball, in Lean 4 and mathlib

This repository proves in Lean 4 that the closed unit ball in ℝ³ is paradoxical. It splits into two disjoint pieces whose union is the whole ball. Each piece can be cut into finitely many parts and moved by rigid motions to form a full copy of the ball. The statement uses mathlib's equidecompositions (`Equidecomp`). Abridged from [GeometricTarget.lean](GeometricTarget.lean):

```lean
/-- Two reassemblies of one body. The two sources partition the body, and
each target is a separate copy of the full body. -/
structure Decomposition (G : Type*) [SMul G X] (body : Set X) where
  left : Equidecomp X G
  right : Equidecomp X G
  source_disjoint : Disjoint left.source right.source
  source_union : left.source ∪ right.source = body
  left_target : left.target = body
  right_target : right.target = body

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev RigidMotion := Point ≃ᵢ Point

def RigidParadox (body : Set Point) : Prop := Nonempty (Decomposition RigidMotion body)
def BanachTarskiParadox : Prop := RigidParadox (Metric.closedBall (0 : Point) 1)

theorem GeometricTarget.closedBall_paradox : BanachTarskiParadox
```

Every point of the ball is used exactly once, and each copy is covered exactly. As a sanity check, `GeometricTarget.not_rigidParadox_singleton` proves that no single point admits such a decomposition, whatever the motions.

## What is new here, and what is not

The geometric proof is **Arthur Tilley's** [formalization](https://github.com/aetilley/banach-tarski/tree/a920deea0a3f3207049f8201fc1e7a0bb8cf4c93) (Apache-2.0). It covers the free group of rank two inside `SO(3)` using Sato's matrices, the Hausdorff paradox, and the sphere, ball-minus-origin and ball results. The `BanachTarski/` directory ports it from Lean 4.25 to Lean 4.36 and mathlib `v4.36.0`. [BanachTarski/UPSTREAM.md](BanachTarski/UPSTREAM.md) records every compatibility change.

Tilley's `Paradoxical` provides two disjoint subsets of the body, each equidecomposable with the whole body. It allows unused source points. The `GeometricTarget/` directory strengthens this to the decomposition above, which has a full cover and uses mathlib's `Equidecomp`.
- `Cover.lean` keeps one reassembly and enlarges the other source to the rest of the body. It uses a relational Schröder–Bernstein argument with finitely many allowed motions.
- `Indexed.lean` turns two finite indexed partitions, with one motion per index, into an `Equidecomp`.
- `FreeGroupPieces.lean` gives an explicit reduced-word decomposition of the free group of rank two.
- `Transport.lean` and `Representatives.lean` lift decompositions along a free orbit section.

Like Tilley's statement, `RigidMotion` ranges over all isometries of ℝ³, so reflections are allowed. The proof only needs rotations and translations; a statement restricted to orientation-preserving motions is planned.

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get   # download prebuilt mathlib
lake build
lake env lean AxiomCheck.lean
```

`AxiomCheck.lean` prints the axioms the main theorems depend on. Each depends on exactly `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of mathlib. The code contains no `sorry`.

## Upstreaming to mathlib

The plan is to move this development into mathlib in small, reviewed pieces:
- the first piece, a Schröder–Bernstein theorem for `Equidecomp`, is [mathlib4#47875](https://github.com/leanprover-community/mathlib4/pull/47875);
- later pieces will be coordinated on the [Lean Zulip](https://leanprover.zulipchat.com) with others working towards the same goal.

Code here is not in mathlib style yet; expect it to change substantially on the way.

## License and credit

Apache License 2.0; see [LICENSE](LICENSE).
- The files in `BanachTarski/` are adapted from Arthur Tilley's formalization and say so in their headers.
- `GeometricTarget/` is by Adrien Coye de Brunélis. Its original proof work, including the relational Schröder–Bernstein argument in `Cover.lean`, was discovered with **Astra 6.3**.
- The mathlib version of that argument ([mathlib4#47875](https://github.com/leanprover-community/mathlib4/pull/47875)) was adapted from `Cover.lean` with Claude Code.
