module

public import GeometricTarget
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section

namespace GeometricTarget

open Set

variable {X G : Type*} [Group G] [MulAction G X]

/-- Convert a bijection of subtypes into an ambient equidecomposition.
The same finite list of motions witnesses the result. Outside the specified
sets the forward and inverse functions default to the identity. -/
noncomputable def ofFiniteMoves {s t : Set X} (e : s ≃ t) (moves : Finset G)
    (hm : ∀ x : s, ∃ g ∈ moves, (e x).val = g • x.val) : Equidecomp X G := by
  classical
  exact {
    source := s
    target := t
    toFun := fun x => if h : x ∈ s then (e ⟨x, h⟩).val else x
    invFun := fun y => if h : y ∈ t then (e.symm ⟨y, h⟩).val else y
    map_source' := fun {x} hx => by simp [hx]
    map_target' := fun {y} hy => by simp [hy]
    left_inv' := fun {x} hx => by simp [hx, (e ⟨x, hx⟩).property]
    right_inv' := fun {y} hy => by simp [hy, (e.symm ⟨y, hy⟩).property]
    isDecompOn' := ⟨moves, fun x hx => by simpa [hx] using hm ⟨x, hx⟩⟩ }

/-- Keep the right reassembly and enlarge the left source to its complement
in the body. Relational Schröder–Bernstein chooses a bijection using either
the identity or an original left motion, including when there are leftovers. -/
theorem cover_of_disjoint_sources (left right : Equidecomp X G) {body : Set X}
    (hlt : left.target = body) (hrt : right.target = body)
    (hl : left.source ⊆ body) (hr : right.source ⊆ body)
    (hd : Disjoint left.source right.source) : Nonempty (Decomposition G body) := by
  classical
  let larger := body \ right.source
  let e : left.source ≃ body := left.toPartialEquiv.toEquiv.trans (Set.equivOfEq hlt)
  let includePoint : larger → body := fun x => ⟨x.val, x.property.1⟩
  let intoLeft : body → larger := fun y =>
    ⟨(e.symm y).val, hl (e.symm y).property, Set.disjoint_left.mp hd (e.symm y).property⟩
  have hi : Function.Injective includePoint := fun _ _ h => Subtype.ext (congrArg (fun x : body => x.val) h)
  have hj : Function.Injective intoLeft := fun _ _ h =>
    e.symm.injective (Subtype.ext (congrArg (fun x : larger => x.val) h))
  let allowed (x : larger) (y : body) := ∃ g ∈ insert (1 : G) left.witness, y.val = g • x.val
  obtain ⟨f, hf, hmove⟩ := Function.Embedding.schroeder_bernstein_of_rel hi hj allowed
    (fun x => ⟨1, Finset.mem_insert_self _ _, (one_smul G x.val).symm⟩) (by
      intro y
      obtain ⟨g, hg, he⟩ := left.isDecompOn _ (e.symm y).property
      have hval : left (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
      exact ⟨g, Finset.mem_insert_of_mem hg, hval.symm.trans he⟩)
  refine ⟨⟨ofFiniteMoves (Equiv.ofBijective f hf) _ hmove, right, ?_, ?_, rfl, hrt⟩⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
  · change (body \ right.source) ∪ right.source = body
    exact Set.sdiff_union_of_subset hr

end GeometricTarget
