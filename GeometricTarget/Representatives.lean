module

public import GeometricTarget.Transport

@[expose] public section

namespace GeometricTarget

variable {G X : Type*} [Group G] [MulAction G X]

/-- A bare representative class, specified by membership alone. No selection
function or invariance of the ambient body is part of the hypothesis. -/
structure RepresentativeClass (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (body reps : Set X) : Prop where
  inside : reps ⊆ body
  covers : ∀ x ∈ body, ∃ r ∈ reps, ∃ g : G, g • r = x
  unique : ∀ r ∈ reps, ∀ s ∈ reps, ∀ g : G, g • r = s → r = s

/-- On an invariant part of a free body, classical choice extracts an orbit
section from the given class. The set of representatives remains specified. -/
noncomputable def RepresentativeClass.restrict {body reps part : Set X}
    (c : RepresentativeClass G body reps) (sub : part ⊆ body)
    (invariant : ∀ g : G, ∀ x ∈ part, g • x ∈ part)
    (free : ∀ r ∈ part, Function.Injective (fun g : G => g • r)) :
    OrbitSection G part (reps ∩ part) where
  inside := fun _ h => h.2
  invariant := invariant
  select x := by
    let h := c.covers x.val (sub x.property)
    refine ⟨h.choose, h.choose_spec.1, ?_⟩
    obtain ⟨g, hg⟩ := h.choose_spec.2
    have e : g⁻¹ • x.val = h.choose := (congrArg (g⁻¹ • ·) hg.symm).trans (inv_smul_smul g _)
    exact e ▸ invariant g⁻¹ x.val x.property
  reaches x := (c.covers x.val (sub x.property)).choose_spec.2
  unique := fun r hr s hs => c.unique r hr.1 s hs.1
  free := fun r hr => free r hr.2

noncomputable def RepresentativeClass.sectionOfInvariant {body reps : Set X}
    (c : RepresentativeClass G body reps) (invariant : ∀ g : G, ∀ x ∈ body, g • x ∈ body)
    (free : ∀ r ∈ body, Function.Injective (fun g : G => g • r)) :
    OrbitSection G body reps :=
  Set.inter_eq_left.mpr c.inside ▸ c.restrict (Set.Subset.rfl (s := body)) invariant free

end GeometricTarget
