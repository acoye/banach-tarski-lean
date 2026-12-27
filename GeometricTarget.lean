module

public import Mathlib.Algebra.Group.Action.Equidecomp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

namespace GeometricTarget

variable {X : Type*}

/-- Two reassemblies of one body. Each mathlib equidecomposition is a partial
bijection given piecewise by finitely many allowed moves. The two sources
partition the original body. Each target is a separate copy of the full body. -/
structure Decomposition (G : Type*) [SMul G X] (body : Set X) where
  left : Equidecomp X G
  right : Equidecomp X G
  source_disjoint : Disjoint left.source right.source
  source_union : left.source ∪ right.source = body
  left_target : left.target = body
  right_target : right.target = body

namespace Decomposition

variable {G : Type*} [SMul G X] {body : Set X}

/-- A set used by both copies contains no source points. -/
theorem shared_piece_eq_empty (d : Decomposition G body) {piece : Set X}
    (hl : piece ⊆ d.left.source) (hr : piece ⊆ d.right.source) : piece = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    Set.disjoint_left.mp d.source_disjoint (hl hx) (hr hx)

/-- Tagging the two outputs exhibits single use of every source point and
exactly one preimage for every point in each copy. -/
noncomputable def equivTwoCopies (d : Decomposition G body) : body ≃ body ⊕ body := by
  classical
  exact (Set.equivOfEq d.source_union.symm).trans <|
    (Equiv.Set.union d.source_disjoint).trans <| Equiv.sumCongr
      (d.left.toPartialEquiv.toEquiv.trans (Set.equivOfEq d.left_target))
      (d.right.toPartialEquiv.toEquiv.trans (Set.equivOfEq d.right_target))

end Decomposition

/-- A finite nonempty source lacks enough points to cover two tagged copies,
even before imposing geometric restrictions on the moves. -/
theorem no_decomposition_of_finite_nonempty (G : Type*) [SMul G X] {body : Set X}
    (hfin : body.Finite) (hne : body.Nonempty) : ¬ Nonempty (Decomposition G body) := by
  rintro ⟨d⟩
  let := hfin.fintype
  have hcard := Fintype.card_congr d.equivTwoCopies
  rw [Fintype.card_sum] at hcard
  have hpos : 0 < Fintype.card body := Fintype.card_pos_iff.mpr hne.to_subtype
  omega

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev RigidMotion := Point ≃ᵢ Point

/-- Ambient rigid motions act by evaluation, including on points outside the ball. -/
scoped instance rigidMotionAction : MulAction RigidMotion Point where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A paradoxical decomposition in Euclidean three-space by rigid motions. -/
def RigidParadox (body : Set Point) : Prop := Nonempty (Decomposition RigidMotion body)

/-- The geometric target for the closed unit ball. -/
def BanachTarskiParadox : Prop := RigidParadox (Metric.closedBall (0 : Point) 1)

/-- No choice of rigid motions can reassemble one point into two copies. -/
theorem not_rigidParadox_singleton (p : Point) : ¬ RigidParadox {p} :=
  no_decomposition_of_finite_nonempty RigidMotion (Set.finite_singleton p) (Set.singleton_nonempty p)

end GeometricTarget
