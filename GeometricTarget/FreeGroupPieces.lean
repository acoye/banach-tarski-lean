module

public import GeometricTarget.Transport
public import Mathlib.GroupTheory.FreeGroup.Orbit

@[expose] public section

namespace GeometricTarget.FreeGroupPieces

open FreeGroup Set

abbrev F := FreeGroup (Fin 2)
abbrev pos (i : Fin 2) := FreeGroup.startsWith (i, true)
abbrev neg (i : Fin 2) := FreeGroup.startsWith (i, false)
abbrev a : F := FreeGroup.of 0
abbrev b : F := FreeGroup.of 1

/-- The identity belongs to the nonnegative generator ray. -/
def ray : Set F := Set.range (fun n : ℕ => a ^ n)

private theorem mem_pos_of_ray {x : F} (h : x ∈ ray) (hx : x ≠ 1) : x ∈ pos 0 := by
  obtain ⟨n, rfl⟩ := h
  cases n with
  | zero => simp at hx
  | succ n => simp [FreeGroup.startsWith, FreeGroup.toWord_of_pow, List.replicate_succ]

private theorem head_cases (x : F) :
    x = 1 ∨ x ∈ pos 0 ∨ x ∈ neg 0 ∨ x ∈ pos 1 ∨ x ∈ neg 1 := by
  cases h : x.toWord with
  | nil => exact Or.inl (FreeGroup.toWord_eq_nil_iff.mp h)
  | cons hd t =>
    obtain ⟨i, sign⟩ := hd
    fin_cases i <;> cases sign <;> simp [pos, neg, FreeGroup.startsWith, h]

/-- Multiplying words starting with the inverse letter by its generator
produces exactly the complement of the positive first-letter piece. -/
theorem image_neg (i : Fin 2) : (FreeGroup.of i * ·) '' neg i = (pos i)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, hword⟩ : ∃ t, x.toWord = (i, false) :: t := by
      cases h : x.toWord with
      | nil => simp [neg, FreeGroup.startsWith, h] at hx
      | cons hd t =>
        have he : hd = (i, false) := by simpa [neg, FreeGroup.startsWith, h] using hx
        exact ⟨t, he ▸ rfl⟩
    have prodWord : (FreeGroup.of i * x).toWord = t := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append, FreeGroup.reduce.cons,
        FreeGroup.reduce_toWord, hword]
      simp
    intro hp
    cases ht : t with
    | nil => simp [pos, FreeGroup.startsWith, prodWord, ht] at hp
    | cons hd rest =>
      have he : hd = (i, true) := by simpa [pos, FreeGroup.startsWith, prodWord, ht] using hp
      have hr := FreeGroup.isReduced_toWord (x := x)
      rw [hword, ht, he] at hr
      exact Bool.noConfusion ((FreeGroup.isReduced_cons_cons.mp hr).1 rfl)
  · intro hy
    let m : F := FreeGroup.mk [(i, false)]
    have hm : m = (FreeGroup.of i)⁻¹ := rfl
    exact ⟨m * y, FreeGroup.startsWith_mk_mul (w := (i, false)) y hy, by simp [hm]⟩

private theorem ray_image : (a * ·) '' ray = ray ∩ pos 0 := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    change a * a ^ n ∈ ray ∩ pos 0
    rw [← pow_succ']
    exact ⟨⟨n+1, rfl⟩, by simp [pos, FreeGroup.startsWith, FreeGroup.toWord_of_pow, List.replicate_succ]⟩
  · rintro ⟨⟨n, rfl⟩, hp⟩
    cases n with
    | zero => simp [pos, FreeGroup.startsWith] at hp
    | succ n => exact ⟨a ^ n, ⟨n, rfl⟩, (pow_succ' a n).symm⟩

inductive LeftPiece | ray | otherPositive | inverse deriving DecidableEq
inductive RightPiece | positive | inverse deriving DecidableEq

instance : Fintype LeftPiece :=
  ⟨{.ray, .otherPositive, .inverse}, by intro i; cases i <;> decide⟩
instance : Fintype RightPiece :=
  ⟨{.positive, .inverse}, by intro i; cases i <;> decide⟩

def left : LeftPiece → Set F
  | .ray => ray
  | .otherPositive => pos 0 \ ray
  | .inverse => neg 0

def right : RightPiece → Set F
  | .positive => pos 1
  | .inverse => neg 1

def leftMove : LeftPiece → F
  | .ray | .inverse => a
  | .otherPositive => 1

def rightMove : RightPiece → F
  | .positive => 1
  | .inverse => b

private theorem ray_disjoint {w : Fin 2 × Bool} (h : (0, true) ≠ w) :
    Disjoint ray (startsWith w) := by
  apply Set.disjoint_left.mpr
  intro x hr hx
  exact Set.disjoint_left.mp (startsWith.disjoint_iff_ne.mpr h)
    (mem_pos_of_ray hr (startsWith.ne_one x hx)) hx

private theorem left_image (i : LeftPiece) : (leftMove i • ·) '' left i =
    match i with
    | .ray => ray ∩ pos 0
    | .otherPositive => pos 0 \ ray
    | .inverse => (pos 0)ᶜ := by
  cases i
  · exact ray_image
  · simp [left, leftMove]
  · exact image_neg 0

private theorem right_image (i : RightPiece) : (rightMove i • ·) '' right i =
    match i with
    | .positive => pos 1
    | .inverse => (pos 1)ᶜ := by
  cases i
  · simp [right, rightMove]
  · exact image_neg 1

/-- The five pieces from the Rocq construction with both source and output
disjointness. The identity is absorbed along the nonnegative powers of A. -/
def fivePieces : Positioned F LeftPiece RightPiece (Set.univ : Set F) where
  left := left
  right := right
  left_disjoint := by
    intro i j hij
    cases i <;> cases j <;> first
      | exact (hij rfl).elim
      | exact Set.disjoint_left.mpr fun _ hr hp => hp.2 hr
      | exact Set.disjoint_left.mpr fun _ hp hr => hp.2 hr
      | exact ray_disjoint (by decide)
      | exact (ray_disjoint (by decide)).symm
      | exact Disjoint.mono_left Set.sdiff_subset (startsWith.disjoint_iff_ne.mpr (by decide))
      | exact (Disjoint.mono_left Set.sdiff_subset (startsWith.disjoint_iff_ne.mpr (by decide))).symm
  right_disjoint := by
    intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | exact startsWith.disjoint_iff_ne.mpr (by decide)
  across := by
    intro i j
    cases i <;> cases j <;> first
      | exact ray_disjoint (by decide)
      | exact Disjoint.mono_left Set.sdiff_subset (startsWith.disjoint_iff_ne.mpr (by decide))
      | exact startsWith.disjoint_iff_ne.mpr (by decide)
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    rcases head_cases x with rfl | ha | hai | hb | hbi
    · exact Or.inl (Set.mem_iUnion.mpr ⟨.ray, 0, pow_zero a⟩)
    · by_cases hr : x ∈ ray
      · exact Or.inl (Set.mem_iUnion.mpr ⟨.ray, hr⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨.otherPositive, ha, hr⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨.inverse, hai⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨.positive, hb⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨.inverse, hbi⟩)
  left_copy := {
    move := leftMove
    disjoint := by
      intro i j hij
      change Disjoint ((leftMove i • ·) '' left i) ((leftMove j • ·) '' left j)
      rw [left_image, left_image]
      cases i <;> cases j <;> simp_all [Set.disjoint_left]
    cover := by
      simp_rw [left_image]
      apply Set.eq_univ_of_forall
      intro x
      apply Set.mem_iUnion.mpr
      by_cases hp : x ∈ pos 0
      · by_cases hr : x ∈ ray
        · exact ⟨.ray, hr, hp⟩
        · exact ⟨.otherPositive, hp, hr⟩
      · exact ⟨.inverse, hp⟩ }
  right_copy := {
    move := rightMove
    disjoint := by
      intro i j hij
      change Disjoint ((rightMove i • ·) '' right i) ((rightMove j • ·) '' right j)
      rw [right_image, right_image]
      cases i <;> cases j <;> simp_all [Set.disjoint_left]
    cover := by
      simp_rw [right_image]
      apply Set.eq_univ_of_forall
      intro x
      apply Set.mem_iUnion.mpr
      by_cases hp : x ∈ pos 1
      · exact ⟨.positive, hp⟩
      · exact ⟨.inverse, hp⟩ }

end GeometricTarget.FreeGroupPieces
