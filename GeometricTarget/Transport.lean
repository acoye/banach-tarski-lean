module

public import GeometricTarget.Indexed

@[expose] public section

namespace GeometricTarget

open Set

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every point of the body lies on the orbit of its specified representative.
The uniqueness and freeness fields are needed independently for exact transport. -/
structure OrbitSection (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (body reps : Set X) where
  inside : reps ⊆ body
  invariant : ∀ g : G, ∀ x ∈ body, g • x ∈ body
  select : body → reps
  reaches : ∀ x, ∃ g : G, g • (select x).val = x.val
  unique : ∀ r ∈ reps, ∀ s ∈ reps, ∀ g : G, g • r = s → r = s
  free : ∀ r ∈ reps, Function.Injective (fun g : G => g • r)

/-- Lift a named set of moves to the same set of positions on each orbit. -/
def liftPiece (reps : Set X) (p : Set G) : Set X :=
  {x | ∃ g ∈ p, ∃ r ∈ reps, g • r = x}

variable {body reps : Set X}

theorem liftPiece_univ (s : OrbitSection G body reps) : liftPiece reps (Set.univ : Set G) = body := by
  ext x
  constructor
  · rintro ⟨g, _, r, hr, rfl⟩
    exact s.invariant g r (s.inside hr)
  · intro hx
    obtain ⟨g, hg⟩ := s.reaches ⟨x, hx⟩
    exact ⟨g, Set.mem_univ _, _, (s.select ⟨x, hx⟩).property, hg⟩

theorem liftPiece_disjoint (s : OrbitSection G body reps) {p q : Set G} (h : Disjoint p q) :
    Disjoint (liftPiece reps p) (liftPiece reps q) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨g, hg, r, hr, rfl⟩ ⟨k, hk, t, ht, he⟩
  have hrt : t = r := s.unique t ht r hr (g⁻¹ * k) (by simp [mul_smul, he])
  subst t
  exact Set.disjoint_left.mp h hg (s.free r hr he ▸ hk)

theorem liftPiece_iUnion {ι : Type*} (p : ι → Set G) :
    liftPiece reps (⋃ i, p i) = ⋃ i, liftPiece reps (p i) := by
  ext x
  simp only [liftPiece, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨g, ⟨i, hi⟩, h⟩
    exact ⟨i, g, hi, h⟩
  · rintro ⟨i, g, hi, h⟩
    exact ⟨g, ⟨i, hi⟩, h⟩

theorem liftPiece_union (p q : Set G) :
    liftPiece reps (p ∪ q) = liftPiece reps p ∪ liftPiece reps q := by
  ext x
  simp only [liftPiece, Set.mem_ofPred_eq, Set.mem_union]
  aesop

/-- A fixed motion sends a lifted piece to the lift of the moved group piece. -/
theorem image_liftPiece (g : G) (p : Set G) :
    (fun x : X => g • x) '' liftPiece reps p = liftPiece reps ((g * ·) '' p) := by
  ext x
  constructor
  · rintro ⟨_, ⟨h, hh, r, hr, rfl⟩, rfl⟩
    exact ⟨g * h, ⟨h, hh, rfl⟩, r, hr, mul_smul ..⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, r, hr, rfl⟩
    exact ⟨h • r, ⟨h, hh, r, hr, rfl⟩, (mul_smul ..).symm⟩

/-- One finite named reassembly using exactly the translated source pieces. -/
structure Reassembly (G : Type*) {X ι : Type*} [Group G] [MulAction G X]
    (pieces : ι → Set X) (target : Set X) where
  move : ι → G
  disjoint : Pairwise fun i j => Disjoint ((move i • ·) '' pieces i) ((move j • ·) '' pieces j)
  cover : (⋃ i, (move i • ·) '' pieces i) = target

/-- A positioned reassembly on the group transports to the specified body. -/
def Reassembly.lift {ι : Type*} {p : ι → Set G} (s : OrbitSection G body reps)
    (w : Reassembly G p Set.univ) : Reassembly G (fun i => liftPiece reps (p i)) body where
  move := w.move
  disjoint := fun {i j} hij => by
    change Disjoint ((w.move i • ·) '' liftPiece reps (p i)) ((w.move j • ·) '' liftPiece reps (p j))
    rw [image_liftPiece, image_liftPiece]
    exact liftPiece_disjoint s (w.disjoint hij)
  cover := by
    simp_rw [image_liftPiece]
    rw [← liftPiece_iUnion]
    exact (congrArg (liftPiece reps) w.cover).trans (liftPiece_univ s)

/-- Two named finite families share one source partition and reassemble
separately. Keeping the positions visible allows measurability hypotheses on
individual pieces to survive transport. -/
structure Positioned (G : Type*) {X : Type*} (ι κ : Type*) [Group G] [MulAction G X]
    (body : Set X) where
  left : ι → Set X
  right : κ → Set X
  left_disjoint : Pairwise fun i j => Disjoint (left i) (left j)
  right_disjoint : Pairwise fun i j => Disjoint (right i) (right j)
  across : ∀ i j, Disjoint (left i) (right j)
  cover : (⋃ i, left i) ∪ (⋃ j, right j) = body
  left_copy : Reassembly G left body
  right_copy : Reassembly G right body

variable {ι κ : Type*}

/-- Carry each named piece, and the same motion at its index, through a
specified section of the orbits. -/
def Positioned.lift (w : Positioned G ι κ (Set.univ : Set G)) (s : OrbitSection G body reps) :
    Positioned G ι κ body where
  left i := liftPiece reps (w.left i)
  right i := liftPiece reps (w.right i)
  left_disjoint := fun _ _ h => liftPiece_disjoint s (w.left_disjoint h)
  right_disjoint := fun _ _ h => liftPiece_disjoint s (w.right_disjoint h)
  across i j := liftPiece_disjoint s (w.across i j)
  cover := by
    rw [← liftPiece_iUnion, ← liftPiece_iUnion, ← liftPiece_union, w.cover, liftPiece_univ s]
  left_copy := w.left_copy.lift s
  right_copy := w.right_copy.lift s

theorem Positioned.decomposition [Fintype ι] [Fintype κ] (w : Positioned G ι κ body) :
    Nonempty (Decomposition G body) := by
  obtain ⟨l, hls, hlt, _⟩ := reassembly_of_partition w.left _ w.left_copy.move
    w.left_disjoint w.left_copy.disjoint (fun _ => rfl)
  obtain ⟨r, hrs, hrt, _⟩ := reassembly_of_partition w.right _ w.right_copy.move
    w.right_disjoint w.right_copy.disjoint (fun _ => rfl)
  refine ⟨⟨l, r, ?_, ?_, hlt.trans w.left_copy.cover, hrt.trans w.right_copy.cover⟩⟩
  · simp only [hls, hrs, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    exact fun j i => w.across i j
  · simpa only [hls, hrs] using w.cover

end GeometricTarget
