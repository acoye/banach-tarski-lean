module

public import GeometricTarget.Cover
public import Mathlib.Data.Set.Lattice.Disjoint

@[expose] public section

namespace GeometricTarget

variable {X G ι : Type*} [Group G] [MulAction G X] [Fintype ι]

/-- Convert two finite partitions, with one motion per position, into a
mathlib equidecomposition. On each named source piece the resulting map
agrees with that position's motion. Empty positions are allowed. -/
theorem reassembly_of_partition (src dst : ι → Set X) (move : ι → G)
    (hs : Pairwise (fun i j => Disjoint (src i) (src j)))
    (ht : Pairwise (fun i j => Disjoint (dst i) (dst j)))
    (hm : ∀ i, (fun x => move i • x) '' src i = dst i) :
    ∃ e : Equidecomp X G, e.source = ⋃ i, src i ∧ e.target = ⋃ i, dst i ∧
      ∀ i x, x ∈ src i → e x = move i • x := by
  classical
  let piece (i : ι) : src i ≃ dst i := {
    toFun := fun x => ⟨move i • x.val, hm i ▸ Set.mem_image_of_mem _ x.property⟩
    invFun := fun y => ⟨(move i)⁻¹ • y.val, by
      have hy : y.val ∈ (fun x => move i • x) '' src i := (hm i).symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := hy
      simpa [← hxy] using hx⟩
    left_inv := fun _ => Subtype.ext (inv_smul_smul ..)
    right_inv := fun _ => Subtype.ext (smul_inv_smul ..) }
  let spread := Set.unionEqSigmaOfDisjoint hs
  let collect := (Set.unionEqSigmaOfDisjoint ht).symm
  let bij := spread.trans ((Equiv.sigmaCongrRight piece).trans collect)
  have on_piece (i : ι) (x : src i) :
      (bij (spread.symm ⟨i, x⟩)).val = move i • x.val := by
    simp [bij, piece, collect, Equiv.sigmaCongrRight]
  let moves : Finset G := Finset.univ.image move
  have finite_moves (x : ↥(⋃ i, src i)) : ∃ g ∈ moves, (bij x).val = g • x.val := by
    obtain ⟨⟨i, z⟩, rfl⟩ := spread.symm.surjective x
    exact ⟨move i, Finset.mem_image_of_mem _ (Finset.mem_univ _), on_piece i z⟩
  refine ⟨ofFiniteMoves bij moves finite_moves, rfl, rfl, ?_⟩
  intro i x hx
  have hu : x ∈ ⋃ i, src i := Set.mem_iUnion.mpr ⟨i, hx⟩
  change (if h : x ∈ ⋃ i, src i then (bij ⟨x, h⟩).val else x) = _
  rw [dite_eq_left hu]
  exact on_piece i ⟨x, hx⟩

end GeometricTarget
