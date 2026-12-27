import BanachTarski.Basic
import GeometricTarget.Indexed

namespace GeometricTarget

private theorem fromIndexedWitness {X G : Type*} [Group G] [MulAction G X] {s t : Set X}
    (h : Equidecomposible G s t) : ∃ e : Equidecomp X G, e.source = s ∧ e.target = t := by
  obtain ⟨n, src, dst, hs, ht, hsrc, hdst, move, hm⟩ := h
  obtain ⟨e, he, hf, _⟩ := reassembly_of_partition src dst move
    (fun {i j} => hs i j) (fun {i j} => ht i j) hm
  exact ⟨e, he.trans hsrc, hf.trans hdst⟩

/-- Convert Tilley's paradox with potentially unused source points into
two disjoint reassemblies that use the entire source. -/
theorem decomposition_of_paradoxical {X G : Type*} [Group G] [MulAction G X] {s : Set X}
    (h : Paradoxical G s) : Nonempty (Decomposition G s) := by
  obtain ⟨_, c, d, hcs, hds, hd, hc, hr⟩ := h
  obtain ⟨left, rfl, hlt⟩ := fromIndexedWitness hc
  obtain ⟨right, rfl, hrt⟩ := fromIndexedWitness hr
  exact cover_of_disjoint_sources left right hlt hrt hcs hds hd

/-- A positive full-source control using the free group on two generators. -/
theorem freeGroup_decomposition : Nonempty (Decomposition FG2 (Set.univ : Set FG2)) :=
  decomposition_of_paradoxical free_group_of_rank_two_is_self_paradoxical

/-- The closed unit ball can be reassembled into two copies by finitely many
ambient isometries, with each source point used exactly once. -/
theorem closedBall_paradox : BanachTarskiParadox :=
  decomposition_of_paradoxical banach_tarski_paradox_B3

end GeometricTarget
