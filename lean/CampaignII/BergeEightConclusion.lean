import CampaignII.BergeEightBlocks

/-! Finish the defect-eight obstruction by counting the exterior of the
unique possible regular nine-block. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem split_defect_sum (E : Hypergraph V) (A B : Finset V)
    (h : B ⊆ A) :
    (∑ v ∈ A \ B, (10-degree E v)) + (∑ v ∈ B, (10-degree E v)) =
      ∑ v ∈ A, (10-degree E v) := by
  have hd : Disjoint (A \ B) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 hx'
  rw [← Finset.sum_union hd,Finset.sdiff_union_of_subset h]

private theorem wide_of_four_high_and_low_edge (E : Hypergraph V)
    (hu : ThreeUniform E) (v : V) (A : Finset V)
    (hA4 : A.card = 4) (hA : A ⊆ shadowNeighbors E v)
    (hhigh : ∀ x ∈ A, 8 ≤ degree E x)
    (e : Finset V) (he : e ∈ E) (hv : v ∈ e)
    (hlow : ∀ x ∈ e, degree E x ≤ 7) :
    6 ≤ (shadowNeighbors E v).card := by
  have hcard : (e.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv,hu e he]
  have hd : Disjoint A (e.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h8 := hhigh x hx
    have h7 := hlow x (Finset.mem_erase.mp hx').2
    omega
  have hsub : A ∪ e.erase v ⊆ shadowNeighbors E v := by
    apply Finset.union_subset hA
    intro x hx
    obtain ⟨hne,hxe⟩ := Finset.mem_erase.mp hx
    exact shadow_of_edge E e he v x hv hxe hne
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hA4,hcard] at hc
  exact hc

theorem regular_nine_block_impossible_defect24 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E = 24) (hi : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (hsum : (∑ v ∈ Z, (10-degree E v)) = 24)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (hsub : C ∪ P ⊆ Z) : False := by
  classical
  let R := C ∪ P
  let U := Z \ R
  have hR : R.card = 6 := h.block_card_six E C P
  have hU : U.card = 6 := by
    have hh := Finset.card_sdiff_add_card_eq_card hsub
    change U.card + R.card = Z.card at hh
    omega
  have hU8 : ∀ x ∈ U, degree E x ≤ 8 :=
    regular_block_no_outside_nine E hs Z hz hD hi hZ hsum C P h hsub
  have hUsum : (∑ x ∈ U, (10-degree E x)) + (∑ x ∈ R, (10-degree E x)) = 24 :=
    (split_defect_sum E Z R hsub).trans hsum
  obtain ⟨a,haP,ha7⟩ := h.some_wide
  have hc : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem haP,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
  have hbm : b ∈ P.erase a := by rw [hb]; simp
  obtain ⟨hba,hbP⟩ := Finset.mem_erase.mp hbm
  have hab := Ne.symm hba
  have hP : P = {a,b} := by rw [← Finset.insert_erase haP,hb]
  have haC : a ∉ C := fun hh => (Finset.disjoint_left.mp h.disjoint) hh haP
  have hbC : b ∉ C := fun hh => (Finset.disjoint_left.mp h.disjoint) hh hbP
  have haR : a ∈ R := Finset.mem_union_right _ haP
  have hbR : b ∈ R := Finset.mem_union_right _ hbP
  have haZ : a ∈ Z := hsub haR
  have hbZ : b ∈ Z := hsub hbR
  have hCsum : (∑ x ∈ C, (10-degree E x)) = 4 := by
    calc
      _ = ∑ _x ∈ C, (1:ℕ) := Finset.sum_congr rfl (fun x hx => by rw [h.core_nine x hx])
      _ = 4 := by simp [h.core_card]
  have hRsum : (∑ x ∈ R, (10-degree E x)) = 7 + (10-degree E b) := by
    dsimp [R]
    rw [Finset.sum_union h.disjoint,hCsum,hP,Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton,ha7]
    omega
  let L := U.filter (fun x => degree E x ≤ 7)
  let A := U \ L
  have hLsub : L ⊆ U := Finset.filter_subset _ _
  have hAcard : A.card + L.card = 6 := by
    have hh := Finset.card_sdiff_add_card_eq_card hLsub
    change A.card + L.card = U.card at hh
    omega
  have hA8 : ∀ x ∈ A, degree E x = 8 := by
    intro x hx
    obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx
    have hle := hU8 x hxU
    have hgt : ¬degree E x ≤ 7 := fun hh => hxL (Finset.mem_filter.mpr ⟨hxU,hh⟩)
    omega
  have hL7 : ∀ x ∈ L, degree E x ≤ 7 := fun x hx => (Finset.mem_filter.mp hx).2
  have hAsum : (∑ x ∈ A, (10-degree E x)) = 2*A.card := by
    calc
      _ = ∑ _x ∈ A, (2:ℕ) := Finset.sum_congr rfl (fun x hx => by rw [hA8 x hx])
      _ = _ := by simp [Nat.mul_comm]
  have hLsum : 3*L.card ≤ ∑ x ∈ L, (10-degree E x) := by
    calc
      _ = ∑ _x ∈ L, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by have hh := hL7 x hx; omega)
  have hsum2 := split_defect_sum E U L hLsub
  change (∑ x ∈ A, (10-degree E x)) + (∑ x ∈ L, (10-degree E x)) =
    ∑ x ∈ U, (10-degree E x) at hsum2
  rw [hAsum] at hsum2
  -- The wide port has one additional pair of low vertices outside its core.
  obtain ⟨p,hp,hCp,hNa,hlink⟩ : ∃ p : Finset V, p.card = 2 ∧ Disjoint C p ∧
      shadowNeighbors E a = C ∪ p ∧
      ((incident E a).image fun e => e.erase a) = C.powersetCard 2 ∪ {p} := by
    rcases h.regular_port a haP with h6 | h7
    · omega
    · exact h7.2
  have hpN : p ⊆ shadowNeighbors E a := by rw [hNa]; exact Finset.subset_union_right
  have hpZ : p ⊆ Z := hpN.trans (shadow_subset_of_incident_closed E Z hi a haZ)
  have hpLow : ∀ x ∈ p, degree E x ≤ 7 := by
    intro x hx
    have h1 := wide_link_pair_codegree_one E a C p _ hCp hNa subset_rfl hlink x hx
    exact codegree_one_neighbor_low E hs.1 hs.2.1 a x (hpN hx) h1
  have hap : a ∉ p := fun hh => not_mem_own_shadow E a (hpN hh)
  have hpNotC : ∀ x ∈ p, x ∉ C := fun x hx hh => (Finset.disjoint_left.mp hCp) hh hx
  have hpnR : ¬ p ⊆ R := by
    intro hpR
    have hsub' : p ⊆ {b} := by
      intro x hx
      have hxP := (Finset.mem_union.mp (hpR hx)).resolve_left (hpNotC x hx)
      rw [hP] at hxP
      exact (Finset.mem_insert.mp hxP).resolve_left
        (fun hh => hap (hh ▸ hx))
    have hh := Finset.card_le_card hsub'
    simp [hp] at hh
  obtain ⟨w,hwp,hwR⟩ := Finset.not_subset.mp hpnR
  have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨hpZ hwp,hwR⟩
  have hwL : w ∈ L := Finset.mem_filter.mpr ⟨hwU,hpLow w hwp⟩
  have hLpos : 0 < L.card := Finset.card_pos.mpr ⟨w,hwL⟩
  have hb7 : degree E b = 7 := by
    rcases (h.regular_port b hbP).degree_cases E C b with hb6 | hb7
    · have hbN : shadowNeighbors E b = C := by
        rcases h.regular_port b hbP with hh | hh
        · exact hh.2.1
        · omega
      have hbnp : b ∉ p := by
        intro hh
        have haN := (shadow_symmetric E a b).mp (hpN hh)
        rw [hbN] at haN
        exact haC haN
      have hpL : p ⊆ L := by
        intro x hx
        have hxR : x ∉ R := by
          intro hh
          have hxP := (Finset.mem_union.mp hh).resolve_left (hpNotC x hx)
          rw [hP] at hxP
          rcases Finset.mem_insert.mp hxP with he | he
          · exact hap (he ▸ hx)
          · exact hbnp ((Finset.mem_singleton.mp he) ▸ hx)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpZ hx,hxR⟩,hpLow x hx⟩
      have h2 := Finset.card_le_card hpL
      rw [hp] at h2
      omega
    · exact hb7
  have hU14 : (∑ x ∈ U, (10-degree E x)) = 14 := by omega
  have hLle : L.card ≤ 2 := by omega
  have haNw : a ∈ shadowNeighbors E w := (shadow_symmetric E a w).mp (hpN hwp)
  have hAadj (x : V) (hx : x ∈ L) : A ⊆ shadowNeighbors E x := by
    intro y hy
    have hyU := (Finset.mem_sdiff.mp hy).1
    have hy8 := hA8 y hy
    have hxU := hLsub hx
    have hne : x ≠ y := fun he => (Finset.mem_sdiff.mp hy).2 (he ▸ hx)
    have hN := h.outside_eight_shadow E hs Z hi C P U rfl hU y hyU hy8
    exact (shadow_symmetric E y x).mp (hN.symm ▸ Finset.mem_erase.mpr ⟨hne,hxU⟩)
  rcases (show L.card = 1 ∨ L.card = 2 by omega) with hL1 | hL2
  · have hLeq : L = {w} := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hwL) (by simpa [hL1])
        |>.symm
    have hw6 : degree E w = 6 := by
      have hw7 := hL7 w hwL
      rw [hLeq,Finset.sum_singleton] at hsum2
      omega
    have haA : a ∉ A := by
      intro hm
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2 haR
    have hsubN : insert a A ⊆ shadowNeighbors E w :=
      Finset.insert_subset haNw (hAadj w hwL)
    have hcard := Finset.card_le_card hsubN
    rw [Finset.card_insert_of_not_mem haA] at hcard
    have hh := wide_high_subset_core E hs.1 hs.2.1 w (by omega) (by omega) A
      (hAadj w hwL) (fun x hx => by rw [hA8 x hx])
    omega
  · have htcard : (L.erase w).card = 1 := by rw [Finset.card_erase_of_mem hwL,hL2]
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp htcard
    have htm : t ∈ L.erase w := by rw [ht]; simp
    obtain ⟨htw,htL⟩ := Finset.mem_erase.mp htm
    have hwt := Ne.symm htw
    have hLeq : L = {w,t} := by rw [← Finset.insert_erase hwL,ht]
    have hw7 : degree E w = 7 := by
      have hwle := hL7 w hwL
      have htle := hL7 t htL
      rw [hLeq,Finset.sum_insert (by simp [hwt]),Finset.sum_singleton] at hsum2
      omega
    have ht7 : degree E t = 7 := by
      have htle := hL7 t htL
      rw [hLeq,Finset.sum_insert (by simp [hwt]),Finset.sum_singleton] at hsum2
      omega
    have hA4 : A.card = 4 := by omega
    have hep : insert a p ∈ E :=
      link_pair_lifts E a p (by rw [hlink]; simp)
    have hwWide : 6 ≤ (shadowNeighbors E w).card :=
      wide_of_four_high_and_low_edge E hs.1 w A hA4 (hAadj w hwL)
        (fun x hx => by rw [hA8 x hx]) _ hep (Finset.mem_insert_of_mem hwp)
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with hh | hh
          · rw [hh,ha7]
          · exact hpLow x hh)
    have hwReg : RegularCorePort E A w :=
      wide_seven_regular_from_four_high E hs.1 hs.2.1 w hw7 hwWide A hA4
        (hAadj w hwL) (fun x hx => by rw [hA8 x hx])
    -- The remaining low vertex sees four high vertices and must have
    -- a fifth neighbor, since seven hyperedges cannot fit on four leaves.
    have htN5 : 5 ≤ (shadowNeighbors E t).card := by
      have hh := shadow_pair_bound E hs.1 t
      apply Nat.le_of_not_gt
      intro hlt
      have hh4 : (shadowNeighbors E t).card ≤ 4 := by omega
      have hle := Nat.choose_le_choose 2 hh4
      have h42 : Nat.choose 4 2 = 6 := by decide
      rw [h42] at hle
      rw [ht7] at hh
      omega
    have htU : t ∈ U := hLsub htL
    have htZ : t ∈ Z := (Finset.mem_sdiff.mp htU).1
    have htR : t ∉ R := (Finset.mem_sdiff.mp htU).2
    have htNotA : t ∉ A := fun hh => (Finset.mem_sdiff.mp hh).2 htL
    have hwNotA : w ∉ A := fun hh => (Finset.mem_sdiff.mp hh).2 hwL
    have htNotC : t ∉ C := fun hh => htR (Finset.mem_union_left _ hh)
    have hNnot : ¬ shadowNeighbors E t ⊆ A := by
      intro hh
      have hcard := Finset.card_le_card hh
      omega
    obtain ⟨x,hxN,hxA⟩ := Finset.not_subset.mp hNnot
    obtain ⟨e,he,hte,hxe,hxt⟩ := (mem_shadowNeighbors E t x).mp hxN
    have hxZ := shadow_subset_of_incident_closed E Z hi t htZ hxN
    have hxC : x ∉ C := by
      intro hh
      have htxN := (shadow_symmetric E t x).mp hxN
      apply htR
      change t ∈ C ∪ P
      rw [← h.core_closed x hh]
      exact Finset.mem_insert_of_mem htxN
    have hxPortOrW : x ∈ P ∨ x = w := by
      by_cases hxR : x ∈ R
      · exact Or.inl ((Finset.mem_union.mp hxR).resolve_left hxC)
      · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxZ,hxR⟩
        have hxL : x ∈ L := by
          by_cases hh : x ∈ L
          · exact hh
          · exact False.elim (hxA (Finset.mem_sdiff.mpr ⟨hxU,hh⟩))
        rw [hLeq] at hxL
        exact Or.inr ((Finset.mem_insert.mp hxL).resolve_right
          (fun hh => hxt (Finset.mem_singleton.mp hh)))
    have heNoA : ∀ y ∈ e, y ∉ A := by
      intro y hye hyA
      have hyU := (Finset.mem_sdiff.mp hyA).1
      have hyR := (Finset.mem_sdiff.mp hyU).2
      have hy8 := hA8 y hyA
      have hyt : y ≠ t := fun hh => htNotA (hh ▸ hyA)
      have hyx : y ≠ x := fun hh => hxA (hh ▸ hyA)
      rcases hxPortOrW with hxP | hxw
      · exact h.outside_high_not_adjacent E hs.1 hs.2.1 C P y hyR
          (by omega) x (Finset.mem_union_right _ hxP)
          (shadow_of_edge E e he y x hye hxe (Ne.symm hyx))
      · subst x
        exact hwReg.no_mixed_pair E A w e he hxe y t hyA htNotA
          hyx htw hye hte
    have heLow : ∀ y ∈ e, degree E y ≤ 7 := by
      intro y hy
      have hyZ := hi t htZ e (Finset.mem_filter.mpr ⟨he,hte⟩) hy
      by_cases hyR : y ∈ R
      · rcases Finset.mem_union.mp hyR with hyC | hyP
        · have hne : t ≠ y := fun hh => htNotC (hh.symm ▸ hyC)
          have htNy := shadow_of_edge E e he y t hy hte hne
          exfalso
          apply htR
          change t ∈ C ∪ P
          rw [← h.core_closed y hyC]
          exact Finset.mem_insert_of_mem htNy
        · exact h.port_low E C P y hyP
      · have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨hyZ,hyR⟩
        have hyL : y ∈ L := by
          by_cases hh : y ∈ L
          · exact hh
          · exact False.elim (heNoA y hy (Finset.mem_sdiff.mpr ⟨hyU,hh⟩))
        exact hL7 y hyL
    have htWide : 6 ≤ (shadowNeighbors E t).card :=
      wide_of_four_high_and_low_edge E hs.1 t A hA4 (hAadj t htL)
        (fun x hx => by rw [hA8 x hx]) e he hte heLow
    have htReg : RegularCorePort E A t :=
      wide_seven_regular_from_four_high E hs.1 hs.2.1 t ht7 htWide A hA4
        (hAadj t htL) (fun x hx => by rw [hA8 x hx])
    have hAcomplete : A.powersetCard 3 ⊆ E := by
      intro f hf
      obtain ⟨hfA,hf3⟩ := Finset.mem_powersetCard.mp hf
      apply narrow_triangle_mem E hs f hf3
      · intro y hy
        rw [high_degree_shadow_five E hs.1 hs.2.1 y (by rw [hA8 y (hfA hy)])]
      · intro y hy z hz' hne
        have hyU := (Finset.mem_sdiff.mp (hfA hy)).1
        have hzU := (Finset.mem_sdiff.mp (hfA hz')).1
        rw [h.outside_eight_shadow E hs Z hi C P U rfl hU y hyU (hA8 y (hfA hy))]
        exact Finset.mem_erase.mpr ⟨hne,hzU⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have h9 := complete_four_core_two_ports_degree_ge_nine E hs.1 A hA4 w t hwt
      hwNotA htNotA hAcomplete (fun s hs' =>
        by
          rcases Finset.mem_insert.mp hs' with hh | hh
          · subst s
            exact hwReg.complete E A w
          · have hh' := Finset.mem_singleton.mp hh
            subst s
            exact htReg.complete E A t) y hy
    have hy8 := hA8 y hy
    omega

theorem no_defect_twenty_four (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E = 24) : False := by
  classical
  let H := highVertices E
  let Z := Finset.univ \ H
  obtain ⟨hz,hi⟩ := deficit_eight_residual_twelve E hs q hn hD
  change Z.card = 12 at hz
  change IsolatedSet E Z at hi
  have hZ : ∀ x ∈ Z, degree E x ≤ 9 := by
    intro x hx
    have hle := degree_le_ten E hs.1 hs.2.1 x
    have hne : degree E x ≠ 10 := fun hh => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    omega
  have hHsum : (∑ x ∈ H, (10-degree E x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  have hsum : (∑ x ∈ Z, (10-degree E x)) = 24 := by
    have hh := split_defect_sum E (Finset.univ : Finset V) H (Finset.subset_univ _)
    change (∑ x ∈ Z, (10-degree E x)) + (∑ x ∈ H, (10-degree E x)) =
      totalDefect E at hh
    omega
  by_cases h9 : ∃ x ∈ Z, degree E x = 9
  · obtain ⟨x,hx,hx9⟩ := h9
    obtain ⟨C,P,_,hsub,hblock⟩ :=
      degree_nine_regular_block E hs Z hz (by omega) hi hZ x hx hx9
    exact regular_nine_block_impossible_defect24 E hs Z hz hD hi hZ hsum C P hblock hsub
  · have hZ8 : ∀ x ∈ Z, degree E x ≤ 8 := by
      intro x hx
      have hle := hZ x hx
      have hne : degree E x ≠ 9 := fun hh => h9 ⟨x,hx,hh⟩
      omega
    have hAll8 : ∀ x ∈ Z, degree E x = 8 := by
      intro x hx
      have hle := hZ8 x hx
      by_cases hne : degree E x = 8
      · exact hne
      exfalso
      have h3 : 3 ≤ 10-degree E x := by omega
      have hcard : (Z.erase x).card = 11 := by rw [Finset.card_erase_of_mem hx,hz]
      have hrest : 22 ≤ ∑ y ∈ Z.erase x, (10-degree E y) := by
        calc
          _ = ∑ _y ∈ Z.erase x, (2:ℕ) := by simp [hcard]
          _ ≤ _ := Finset.sum_le_sum (fun y hy => by
            have hh := hZ8 y (Finset.mem_erase.mp hy).2
            omega)
      have hsplit := Finset.sum_erase_add (s:=Z) (f:=fun y => 10-degree E y) hx
      change (∑ y ∈ Z.erase x, (10-degree E y)) + (10-degree E x) =
        ∑ y ∈ Z, (10-degree E y) at hsplit
      omega
    exact no_isolated_all_eight E hs Z hi
      (Finset.card_pos.mp (by omega)) hAll8

/-- The positive deficit eight is impossible at every order divisible
by six. The additive formulation also handles order zero. -/
theorem deficit_eight_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) : E.card + 8 ≠ 20*q := by
  intro hm
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  exact no_defect_twenty_four E hs q hn (by omega)

#print axioms regular_nine_block_impossible_defect24
#print axioms no_defect_twenty_four
#print axioms deficit_eight_impossible

end CampaignII.Berge
