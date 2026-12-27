/- Adapted from aetilley/banach-tarski for Lean 4.36. See UPSTREAM.md and LICENSE. -/
import Mathlib

import BanachTarski.Common
import BanachTarski.Sato
import BanachTarski.FixedPointLemma
import BanachTarski.GeometricUtils
import BanachTarski.Algebra

set_option maxHeartbeats 1000000 in
-- Theorem is slow.
/-- We can find a countable subset of the 2-sphere such that removing it results in
a set that is paradoxical under SO(3). -/
theorem hausdorff_paradox : ∃ D : Set R3, (D ⊆ S2 ∧ Countable D ∧ Paradoxical SO3 (S2 \ D)) := by

  have self_para_embed : SelfParadoxical SATO :=
    self_paradoxical_preserved_by_iso free_group_of_rank_two_is_self_paradoxical sato_fg3_iso

  have subgroup_countable : Countable SATO := Countable.of_equiv FG2 sato_fg3_iso

  let SATO_sub_1 := ((SATO : Set SO3) \ {(1 : SO3)})
  have each_fixed_countable : ∀g ∈ SATO_sub_1, Countable {x ∈ S2 | g • x = x} := by
    intro g g_in_embed
    have gnotone : g≠ 1 := by
      simp [SATO_sub_1] at g_in_embed
      exact g_in_embed.right

    let case := {x | x ∈ S2 ∧ g • x = x}
    have num_fixed : case = ∅ ∨ Nat.card case = 2 := fixed_lemma (g:SO3) gnotone
    rcases num_fixed with eqz | nez
    · simp only [case] at eqz
      rw [eqz]
      simp
    --
    have is_finite: Finite case := by
      exact (Nat.card_ne_zero.mp (by simp [nez])).right
    exact Finite.to_countable

  -- The set of non-trivial fixed points
  let D : Set R3 := ⋃ g ∈ (SATO_sub_1), {x ∈ S2 | g • x = x}
  have dsubS2 : D ⊆ S2 := by simp [D]
  have countable_d: Countable D := by
    apply Set.Countable.biUnion
    · have ub_card_ss1: (Cardinal.mk SATO_sub_1) ≤ Cardinal.mk SATO  := by
        have sso_ss: SATO_sub_1 ⊆ SATO := by
          intro x xinlhs
          simp [SATO_sub_1] at xinlhs
          exact xinlhs.left

        apply Cardinal.mk_le_mk_of_subset sso_ss
      have ub_card_s: (Cardinal.mk SATO) ≤ Cardinal.aleph0  := by
        exact Cardinal.le_aleph0_iff_set_countable.mpr subgroup_countable
      exact Cardinal.le_aleph0_iff_set_countable.mp (le_trans ub_card_ss1 ub_card_s)
    exact each_fixed_countable

  have p_closure : ∀ (g : SATO), (f g) '' (S2 \ D) ⊆ (S2 \ D) := by
    intro g
    rcases (em (g = 1)) with geq1 | gnotone
    · simp [geq1]
      simp [f]
    have ginss1: g.val ∈ SATO_sub_1 := by
      simp [SATO_sub_1]
      exact gnotone
    rintro _ ⟨x, xinS2mD, rfl⟩
    change g • x ∈ S2 ∧ g • x ∉ D
    by_contra bad
    set im := g • x with imdef
    have im_in_s2 : im ∈ S2 :=
      so3_fixes_s2 g.val ⟨x, xinS2mD.1, rfl⟩

    have im_in_D: im ∈ D := by
      by_contra imnotinD
      exact bad ⟨im_in_s2, imnotinD⟩
    have dfining:  ∃h∈SATO_sub_1, h • im = im := by
      simp only [D, Set.mem_iUnion] at im_in_D
      obtain ⟨h, h_in_sub, h_fixes⟩ := im_in_D
      use h, h_in_sub
      exact h_fixes.right

    --have imdeffull := im = g • x
    obtain ⟨h, ph⟩ := dfining
    let h_sato: SATO := ⟨h, ph.left.left⟩
    have phr : h_sato • (g • x) = g • x := by
      simp [h_sato]
      simp [im] at ph
      exact ph.right
    rw [imdef] at ph
    let h' := g⁻¹ * h_sato * g
    have hpno: h' ≠ 1 := by
      by_contra conjeqone
      simp [h'] at conjeqone
      have bad: _:= calc h_sato
        _ = (g * g⁻¹) * h_sato * (g * g⁻¹) := by simp
        _ = g * (g⁻¹ * h_sato * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [conjeqone]
        _ = 1 := by simp
      have butnot:  h_sato ≠ 1 := by
        simp [SATO_sub_1] at ph
        simp [h_sato]
        exact ph.left.right
      exact butnot bad

    have also : h' • x = x := calc h' • x
      _ = ((g⁻¹ * h_sato) * g) • x := by simp [h']
      _ = (g⁻¹ * h_sato) • (g • x) := by exact mul_smul (g⁻¹ * h_sato) g x
      _ = (g⁻¹  • (h_sato  • (g • x) )):= by exact mul_smul g⁻¹ h_sato im
      _ = (g⁻¹) • (g • x) := by rw [phr]
      _ = (g⁻¹ * g) • x := by exact (mul_smul g⁻¹ g x).symm
      _ = 1 • x := by simp
      _ = x := by simp

    have bad2 : x ∈ D := by
      simp [D]
      constructor
      · exact xinS2mD.left
      use h'
      constructor
      · use h'.val.prop
        simp
        simp [SATO_sub_1]
        exact hpno
      exact also

    exact xinS2mD.right bad2

  have ub_card_D: (Cardinal.mk D) ≤ Cardinal.aleph0  := by
    exact Cardinal.le_aleph0_iff_set_countable.mpr countable_d

  have nonempty_s2md: Set.Nonempty (S2 \ D) := by
    apply Cardinal.sdiff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt ub_card_D lb_card_s2

  have nofixed: (¬∃ fp, fp ∈ (FixedPoints SATO (S2 \ D))) := by
    rintro ⟨fp, pfp ⟩
    rw [FixedPoints, Set.mem_iUnion] at pfp
    obtain ⟨g, gp⟩ := pfp
    rw [Set.mem_iUnion] at gp
    simp at gp
    have gnotone: g≠1 := gp.right.left
    let g_prop: _ := g.property
    have fp_in_D: fp ∈ D:= by
      simp [D]
      constructor
      · exact gp.left.left
      · use g
        constructor
        · have :_:=g.val.prop
          use this
          simp
          constructor
          · exact g_prop
          simp [gnotone]
        exact gp.right.right

    exact gp.left.right fp_in_D

  -- Paradoxical on the subtype
  have para_subtype : Paradoxical SATO (S2 \ D) :=
    paradoxical_of_action_of_self_paradoxical
    SATO
    (S2 \ D)
    p_closure
    self_para_embed
    nofixed
    nonempty_s2md

  have para: Paradoxical SO3 (S2 \ D) :=
    paradoxical_of_supergroup_of_paradoxical SO3 SATO (S2 \ D) para_subtype

  exact ⟨D, dsubS2, countable_d, para⟩

/-- A series of lemmas showing that when considering the paradoxicality of a set E
 certain subsets S ⊆ E can be "absorbed" into E, specifically
 that E is equidcomposible with E \ S. -/
lemma absorption_lemma_1 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ D : Set X, (D ⊆ E) ∧ (S ⊆ D) ∧ ∃ ρ : G, (f ρ) '' D = D \ S) →
    Equidecomposible G E (E \ S) := by

    rintro ⟨D, DsubE, SsubD, ρ, rho_d⟩

    let As := ![(E \ D), D]
    let Bs := ![(E \ D), D \ S]
    have pdA : ∀i j : Fin 2, (i ≠ j) → Disjoint (As i) (As j) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [As]
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [As]
        · simp [i1, j1] at ineqj

    have pdB : ∀i j : Fin 2, (i ≠ j) → Disjoint (Bs i) (Bs j) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [Bs]
          ext x
          constructor
          · intro lhs
            simp
            absurd lhs.left.right lhs.right.left
            trivial
          · simp
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [Bs]
          ext x
          constructor
          · intro lhs
            simp
            absurd (lhs.left.left)
            exact lhs.right.right
          · simp
        · simp [i1, j1] at ineqj

    have coverA: ⋃ i, As i = E := by
      simp [As]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        rcases pi.left with left | right
        · rw [left] at pi
          exact DsubE pi.right
        · rw [right] at pi
          exact pi.right.left
      · intro inE
        rcases (em (x∈D)) with left | right
        · simp
          exact Or.inr left
        · simp
          exact Or.inl ⟨inE, right⟩

    have coverB: ⋃ i, Bs i = (E \ S) := by
      simp [Bs]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        rcases pi.left with left | right
        · rw [left] at pi
          have lem : x ∈ E := DsubE pi.right.left
          have lem2 :_ := pi.right.right
          simp [lem]
          exact lem2
        · rw [right] at pi
          have notlem : x ∉ S := by
            intro xinS
            exact pi.right.right (SsubD xinS)
          exact ⟨pi.right.left, notlem⟩
      · intro xinEmS
        rcases (em (x∈D)) with inD | notinD
        · simp
          exact Or.inr ⟨inD, xinEmS.right⟩
        · simp
          exact Or.inl ⟨xinEmS.left, notinD⟩

    let g := ![(1 : G), ρ]

    have pmap : ∀ i : Fin 2, (fun x ↦ (g i) • x) '' (As i) = (Bs i) := by
      intro i
      have lem: i = 0 ∨ i = 1 := split2 i
      rcases lem with zero | one
      · simp [As, Bs]
        simp [g]
        simp [zero]
      · simp [one]
        simp [g]
        simp [As, Bs]
        exact rho_d

    exact ⟨2, As, Bs, pdA, pdB, coverA, coverB, g, pmap⟩

lemma absorption_lemma_2 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ ρ : G, (∀ i : ℕ, (f ρ)^[i] '' S ⊆ E) ∧ (∀ i : ℕ, Disjoint S ((f ρ)^[i+1] '' S))) →
    Equidecomposible G E (E \ S) := by
    rintro ⟨ρ, sube, disj⟩
    let D := ⋃ k, (f ρ)^[k] '' S
    have pD: (∃ D : Set X, (D ⊆ E) ∧ (S ⊆ D) ∧ ∃ρ : G, (f ρ) '' D = D \ S ) := by
      use D
      constructor
      · --  D ⊆ E
        simp [D]
        intro i
        apply Set.image_subset_iff.mp
        exact sube i
      · constructor
        · simp [D]
          intro d dinS
          simp
          use 0
          simp
          exact dinS
        · use ρ
          ext y
          constructor
          · intro yinimg
            simp [D] at yinimg
            obtain ⟨i, pi⟩ := yinimg
            obtain ⟨x, px⟩ := pi
            have lem2: y = (f ρ) (f ρ)^[i] x := px.right.symm
            have yinD: y ∈ D := by
              simp [D]
              use i + 1
              use x
              constructor
              · exact px.left
              · rw [Function.iterate_succ_apply' (f ρ) i x]
                exact lem2.symm
            have ynotinS : y ∉ S := by
              intro yinS
              have dlem:_ := (disj i)
              simp at dlem
              let s:= ((fun a ↦ (f ρ)^[i] (f ρ a)) '' S)
              have slem: y ∈ s := by
                simp [s]
                use x
                constructor
                · exact px.left
                · have l1: (f ρ)^[i.succ] x = y := by
                    let r := px.right
                    rw [←Function.iterate_succ_apply' (f ρ) i x] at r
                    exact r
                  rw [Function.iterate_succ_apply (f ρ) i x] at l1
                  exact l1

              simp [Set.disjoint_iff] at dlem
              have bad: y ∈ S ∩ s := by
                exact ⟨yinS, slem⟩
              have badbad: y ∈ (∅: Set X) := by
                rw [←dlem]
                exact bad
              simp at badbad

            exact ⟨yinD, ynotinS⟩
          · intro yindms
            simp [D] at yindms
            obtain ⟨i, x, pi⟩ := yindms.left
            have ipos: i ≠ 0 := by
              intro iiszero
              rw [iiszero] at pi
              simp at pi
              rw [pi.right] at pi
              exact yindms.right pi.left
            have othersucc : ∃ j : ℕ, (i = j + 1) := by exact Nat.exists_eq_succ_of_ne_zero ipos
            obtain ⟨j, pj⟩  := othersucc
            rw [pj] at pi
            simp [D]
            use j
            use x
            constructor
            · exact pi.left
            · rw [Function.iterate_succ_apply' (f ρ) j] at pi
              exact pi.right

    exact absorption_lemma_1 G E S pD

lemma absorption_lemma_3 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ F : ℝ → G, Countable (Bad F S) ∧ (∀ r : ℝ, orbit (F r) S ⊆ E)) →
    Equidecomposible G E (E \ S) := by

  rintro ⟨F, countable_bad, containment⟩

  have s_sub_e : S⊆E := by
    intro s s_in_S
    let g := F 0
    have lem: orbit g S ⊆ E := containment 0
    simp [orbit] at lem
    exact (lem 0) s_in_S


  have lem_angle : Set.Nonempty ((Set.univ : Set ℝ) \ Bad F S) := by

    have bad_ub : Cardinal.mk (Bad F S) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr countable_bad

    have uncountable_reals : Uncountable ↑(Set.univ : Set ℝ) := by
      rw [← not_countable_iff]
      intro h
      have : Set.Countable (Set.univ : Set ℝ) := Set.countable_coe_iff.mpr h
      exact Cardinal.not_countable_real this

    have card_reals : Cardinal.aleph0 < Cardinal.mk (Set.univ : Set ℝ) :=
      Cardinal.aleph0_lt_mk_iff.mpr uncountable_reals

    apply Cardinal.sdiff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt bad_ub card_reals

  let ρ_angle := Classical.choose lem_angle
  let ρ_spec := Classical.choose_spec lem_angle
  have not_bad: ρ_angle ∉ Bad F S := by
    simp [ρ_angle]
    exact ρ_spec.right

  let ρ := F ρ_angle

  have cond1 : (∀ i : ℕ, (f ρ)^[i] '' S ⊆ E) := by
    have lem0:_ := containment ρ_angle
    simp [orbit] at lem0
    intro i
    have lem1:_:= lem0 i
    simp [ρ]
    exact lem1

  have cond2 : (∀ i : ℕ , Disjoint S  ((f ρ)^[i+1] '' S)) := by
    intro i
    simp
    apply Set.disjoint_iff.mpr
    intro bad ⟨bad_in_left, bad_in_right⟩
    simp
    have trouble: ρ_angle ∈ Bad F S:= by
      simp [Bad]
      use i + 1
      constructor
      · norm_num
      simp at bad_in_right
      obtain ⟨x, px⟩ := bad_in_right
      use x
      constructor
      · exact px.left
      · rw [←Function.iterate_succ_apply (f ρ) i x] at px
        rw [←px.right] at bad_in_left
        simp only [ρ] at bad_in_left
        exact bad_in_left

    exact not_bad trouble

  exact absorption_lemma_2 G E S ⟨ρ, cond1, cond2⟩

/-- Our first application of absorption:
  We can absorb any countable subset of the 2-sphere. -/
lemma S2_equidecomposible_of_S2_minus_countable :
∀ S : Set R3, (S ⊆ S2 ∧ Countable S → Equidecomposible SO3 (S2 \ S) S2) := by

  intro S
  rintro ⟨subset_of_s2, countable_S⟩

  let mS := {-x | x ∈ S}

  have countable_mS: Countable mS := by
    simp [mS]
    apply Set.Countable.image countable_S

  let S2plus := S ∪ mS
  have ub_card_plus : (Cardinal.mk S2plus) ≤ Cardinal.aleph0 := by
    simp [S2plus]
    apply Set.countable_union.mpr
    constructor
    · exact countable_S
    · exact countable_mS

  have lem: Set.Nonempty (S2 \ S2plus) := by
    apply Cardinal.sdiff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt ub_card_plus lb_card_s2

  let spec := Classical.choose_spec lem

  let axis: S2 := ⟨Classical.choose lem, (spec).left⟩
  have polelem1: axis.val ∉ S := by
    by_contra bad
    have so: axis.val ∈ S2plus := Or.inl bad
    simp [axis] at so
    exact spec.right so

  have polelem2: -axis.val ∉ S := by
    by_contra bad
    have inv_bad: axis.val ∈ mS := by
      simp [mS]
      use -axis
      constructor
      · exact bad
      · simp

    have so: axis.val ∈ S2plus := Or.inr inv_bad
    simp [axis] at so
    exact spec.right so

  let axis_spec := (Classical.choose_spec lem).left
  let F:= (fun θ ↦ rot axis θ)
  have countbad: Countable (Bad F S) :=
    countable_bad_rots S axis ⟨subset_of_s2, countable_S, polelem1, polelem2⟩

  exact equidecomposibility_symm
    (absorption_lemma_3 SO3 S2 S
      ⟨(fun θ ↦ rot axis θ), countbad, (rot_containment_general axis subset_of_s2)⟩)

/-- First we prove a simpler version of the main theorem on just the 2-sphere. -/
theorem banach_tarski_paradox_s2 : Paradoxical SO3 S2 := by
  obtain ⟨D, hausD_sub, hausD_countable, hausD_para⟩ := hausdorff_paradox
  have equi: Equidecomposible SO3 (S2 \ D) S2 :=
    S2_equidecomposible_of_S2_minus_countable D ⟨hausD_sub, hausD_countable⟩
  exact paradoxical_of_equidecomposible_of_paradoxical SO3 (S2 \ D) S2 hausD_para equi

/-- Next we extend the claim to the solid ball minus the origin. -/
theorem banach_tarski_paradox_B3_minus_origin : Paradoxical SO3 B3min := by

  obtain ⟨_, E, F, esubs2, fsubs2, disjef, equiES2, equiFS2⟩ := banach_tarski_paradox_s2

  -- Get the equidecomposibility decompositions
  obtain ⟨m, As, Bs, pdAs, pdBs, coverAs, coverBs, gAB, ABmap⟩ := equiES2
  obtain ⟨n, Cs, Ds, pdCs, pdDs, coverCs, coverDs, gCD, CDmap⟩ := equiFS2

  let As_as_S2 : Fin m → S2_sub := fun k ↦ ⟨As k, (by
        have lem:_ := Set.subset_iUnion As k
        rw [coverAs] at lem

        exact subset_trans lem esubs2
      )⟩
  let Bs_as_S2 : Fin m → S2_sub := fun k ↦ ⟨Bs k, (by
        have lem:_ := Set.subset_iUnion Bs k
        rwa [coverBs] at lem
      )⟩
  let Cs_as_S2 : Fin n → S2_sub := fun k ↦ ⟨Cs k, (by
        have lem:_ := Set.subset_iUnion Cs k
        rw [coverCs] at lem

        exact subset_trans lem fsubs2
      )⟩
  let Ds_as_S2 : Fin n → S2_sub := fun k ↦ ⟨Ds k, (by
        have lem:_ := Set.subset_iUnion Ds k
        rwa [coverDs] at lem
      )⟩

  let As' := fun (k : Fin m) ↦ trunc_cone (As_as_S2 k)
  let Bs' := fun (k : Fin m) ↦ trunc_cone (Bs_as_S2 k)

  let Cs' := fun (k : Fin n) ↦ trunc_cone (Cs_as_S2 k)
  let Ds' := fun (k : Fin n) ↦ trunc_cone (Ds_as_S2 k)

  let E' := trunc_cone ⟨E, esubs2⟩
  let F' := trunc_cone ⟨F, fsubs2⟩
  let S2' := trunc_cone ⟨S2, by simp⟩

  have pdAs': ∀ (i j : Fin m), (i≠j → Disjoint (As' i) (As' j)) := by
    exact disj_lemma m As_as_S2 pdAs

  have pdBs': ∀ (i j : Fin m), (i≠j → Disjoint (Bs' i) (Bs' j)) := by
    exact disj_lemma m Bs_as_S2 pdBs

  have pdCs': ∀ (i j : Fin n), (i≠j → Disjoint (Cs' i) (Cs' j)) := by
    exact disj_lemma n Cs_as_S2 pdCs

  have pdDs': ∀ (i j : Fin n), (i≠j → Disjoint (Ds' i) (Ds' j)) := by
    exact disj_lemma n Ds_as_S2 pdDs

  have coverAs' : ⋃ i, As' i = E' := cover_lemma m As_as_S2 ⟨E, esubs2⟩ coverAs
  have coverBs'' : ⋃ i, Bs' i = S2' := cover_lemma m Bs_as_S2 ⟨S2, by simp⟩ coverBs
  have coverBs' : ⋃ i, Bs' i = B3min := by
    simp [S2'] at coverBs''
    rwa [←b3min_is_trunc_cone_s2] at coverBs''
  have coverCs' : ⋃ i, Cs' i = F' := cover_lemma n Cs_as_S2 ⟨F, fsubs2⟩ coverCs
  have coverDs'' : ⋃ i, Ds' i = S2' := cover_lemma n Ds_as_S2 ⟨S2, by simp⟩ coverDs
  have coverDs' : ⋃ i, Ds' i = B3min := by
    simp [S2'] at coverDs''
    rwa [←b3min_is_trunc_cone_s2] at coverDs''

  -- Our original maps still work
  let gAB_lambdas := fun k : Fin m ↦ fun x : R3 ↦ (gAB k) • x
  let gCD_lambdas := fun k : Fin n ↦ fun x : R3 ↦ (gCD k) • x
  let AB'map : ∀ (i : Fin m), (fun (x : R3) ↦ (gAB i) • x) '' As' i = Bs' i :=
    map_lemma m gAB As_as_S2 Bs_as_S2 ABmap
  let CD'map : ∀ (i : Fin n), (fun (x : R3) ↦ (gCD i) • x) '' Cs' i = Ds' i :=
    map_lemma n gCD Cs_as_S2 Ds_as_S2 CDmap

  let equiE'S2': Equidecomposible SO3 E' B3min :=
    ⟨m, As', Bs', pdAs', pdBs', coverAs', coverBs', gAB, AB'map⟩
  let equiF'S2': Equidecomposible SO3 F' B3min :=
    ⟨n, Cs', Ds', pdCs', pdDs', coverCs', coverDs', gCD, CD'map⟩

  have b3min_nonempty: Set.Nonempty B3min := by
    let hp: R3 := !₂[0, 0, 1]
    have has_mem : hp ∈ B3min  := by
      have nomem: hp ∉ ({origin}: Set R3) := by
        have lem: hp ≠ origin := by
          apply ne_of_apply_ne (fun v : R3 => v 2)
          simp [hp, origin]
        simp [lem]
      have mem: hp ∈ B3 := by
        apply Metric.mem_closedBall.mpr
        simp [hp, dist_eq_norm]
        rw [EuclideanSpace.norm_eq]
        rw [Fin.sum_univ_three]
        simp
      exact ⟨mem, nomem⟩
    use hp

  have e'sub_b3min: E' ⊆ B3min := by
    simp [E']
    exact trunc_cone_sub_ball ⟨E, esubs2⟩

  have f'sub_b3min: F' ⊆ B3min := by
    simp [F']
    exact trunc_cone_sub_ball ⟨F, fsubs2⟩

  have disE'F': Disjoint E' F' := by
    apply Set.disjoint_iff.mpr
    intro x ⟨xini, xinj⟩
    simp
    have badi: normed x ∈ E := by
      exact (trunc_cone_lemma ⟨E, esubs2⟩ x) xini
    have badj: normed x ∈ F := by
      exact (trunc_cone_lemma  ⟨F, fsubs2⟩ x) xinj
    exact (Set.disjoint_iff.mp disjef ) ⟨badi, badj⟩

  exact ⟨b3min_nonempty, E', F', e'sub_b3min, f'sub_b3min, disE'F', equiE'S2', equiF'S2'⟩

/-- Finally we show that we can absorb the origin. -/
theorem banach_tarski_paradox_B3 : Paradoxical G3 B3 := by

  have pso3b3m : Paradoxical SO3_in_G3 B3min := by
    have that : _ :=
      paradoxical_preserved_by_iso B3min SO3_embed_G3 (Equiv.refl R3) SO3_G3_action_equiv
        banach_tarski_paradox_B3_minus_origin
    simp at that
    exact that

  have pg3b3m : Paradoxical G3 B3min :=
    paradoxical_of_supergroup_of_paradoxical G3 SO3_in_G3 B3min pso3b3m

  have countbad: Countable (Bad skew_rot {origin})  := countable_bad_skew_rot

  have orbit_containment: (∀r:ℝ, (orbit (skew_rot r) {origin} ⊆ B3 )) := srot_containment

  have equi : Equidecomposible G3 B3 B3min := by
    exact absorption_lemma_3 G3 B3 {origin} ⟨skew_rot, countbad, orbit_containment⟩

  exact paradoxical_of_equidecomposible_of_paradoxical G3 B3min B3 pg3b3m
    (equidecomposibility_symm equi)
