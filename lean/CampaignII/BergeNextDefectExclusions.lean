import CampaignII.BergeLowDefectBand

/-! Extend the frozen regular-block argument from order twelve and defect
24 to an arbitrary isolated residual with at most twelve extra units
above the degree-nine baseline. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem five_low_with_degree_five_extra12 (E : Hypergraph V) (Z : Finset V)
    (hD : totalDefect E ≤ Z.card+12)
    (hnine : ∀ v ∈ Z, degree E v ≤ 9)
    (ha : ∃ a ∈ Z, degree E a ≤ 5)
    (hlow : 5 ≤ (Z.filter (fun v => degree E v ≤ 7)).card) :
    (Z.filter (fun v => degree E v ≤ 7)).card = 5 ∧
    ∀ v ∈ Z, degree E v ≤ 8 → degree E v ≤ 7 := by
  let W := Z.filter (fun v => degree E v ≤ 8)
  let L := Z.filter (fun v => degree E v ≤ 7)
  let K := Z.filter (fun v => degree E v ≤ 6)
  let J := Z.filter (fun v => degree E v ≤ 5)
  have hb := residual_degree_budget_five E Z hnine
  change Z.card+W.card+L.card+K.card+J.card ≤ totalDefect E at hb
  have hLW : L ⊆ W := by
    intro v hv
    obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
  have hcard := Finset.card_le_card hLW
  obtain ⟨a,haZ,ha5⟩ := ha
  have hK : 0 < K.card := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨haZ,by omega⟩⟩
  have hJ : 0 < J.card := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨haZ,ha5⟩⟩
  change 5 ≤ L.card at hlow
  have heq : L = W := Finset.eq_of_subset_of_card_le hLW (by omega)
  change L.card = 5 ∧ _
  refine ⟨by omega,?_⟩
  intro v hv hv8
  have hmem : v ∈ W := Finset.mem_filter.mpr ⟨hv,hv8⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.mp hmem).2

theorem degree_nine_four_neighbor_narrow_extra12 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) 
    (hD : totalDefect E ≤ Z.card+12) (hiso : IsolatedSet E Z)
    (hZ : ∀ b ∈ Z, degree E b ≤ 9)
    (v a : V) (hvZ : v ∈ Z) (h9 : degree E v = 9)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4) :
    (shadowNeighbors E a).card ≤ 5 := by
  classical
  by_contra hw
  let P := closedNeighbors E v
  let K := (shadowNeighbors E v).erase a
  let L := Z.filter (fun b => degree E b ≤ 7)
  have hN : (shadowNeighbors E v).card = 5 :=
    high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have haP : a ∈ P := Finset.mem_insert.mpr (Or.inr ha)
  have haZ := shadow_subset_of_incident_closed E Z hiso v hvZ ha
  have haN : a ≠ v := fun h => not_mem_own_shadow E v (h ▸ ha)
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem ha,hN]
  have hKP : K ⊆ P := fun b hb => Finset.mem_insert.mpr
    (Or.inr (Finset.mem_erase.mp hb).2)
  have hKZ : K ⊆ Z := fun b hb =>
    shadow_subset_of_incident_closed E Z hiso v hvZ (Finset.mem_erase.mp hb).2
  have houtside : ∃ u ∈ shadowNeighbors E a, u ∉ P := by
    by_contra hn
    push_neg at hn
    have hsub : shadowNeighbors E a ⊆ P.erase a := by
      intro u hu
      exact Finset.mem_erase.mpr
        ⟨fun h => not_mem_own_shadow E a (h ▸ hu),hn u hu⟩
    have hcount := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP,hP] at hcount
    omega
  obtain ⟨u,hu,hout⟩ := houtside
  obtain ⟨e,he,hae,hue,hua⟩ := (mem_shadowNeighbors E a u).mp hu
  have huZ := hiso a haZ e (Finset.mem_filter.mpr ⟨he,hae⟩) hue
  obtain ⟨ha5,hex⟩ := codegree_four_crossing_incident E hs.1 hs.2.1 v a h9 ha h4
    e he hae u hue hout
  have hu1 := codegree_four_crossing_exterior_one E v a u e he hae hue hout hex
  have hu7 := codegree_one_neighbor_low E hs.1 hs.2.1 a u hu hu1
  have hbase (b : V) (hb : b ∈ K) :
      b ∈ shadowNeighbors E a ∧ codegree E a b ≤ 1 + (if b ∈ e then 1 else 0) := by
    have hbv : b ≠ v := fun h => not_mem_own_shadow E v (h ▸ (Finset.mem_erase.mp hb).2)
    have hba := (Finset.mem_erase.mp hb).1
    have hsp := codegree_four_all_spokes E hs.1 v a hN ha h4 b hb
    exact ⟨shadow_of_edge E _ hsp a b (by simp) (by simp) hba,
      codegree_four_crossing_leaf_bound E hs.1 v a b haN hbv hba e hex⟩
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨haZ,by omega⟩
  have huL : u ∈ L := Finset.mem_filter.mpr ⟨huZ,hu7⟩
  have heI : (K ∩ e).card ≤ 1 := by
    have hsub : K ∩ e ⊆ (e.erase a).erase u := by
      intro b hb
      obtain ⟨hbK,hbe⟩ := Finset.mem_inter.mp hb
      have hba := (Finset.mem_erase.mp hbK).1
      have hbu : b ≠ u := fun h => hout (h ▸ hKP hbK)
      exact Finset.mem_erase.mpr ⟨hbu,Finset.mem_erase.mpr ⟨hba,hbe⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hua,hue⟩),
      Finset.card_erase_of_mem hae,hs.1 e he] at hc
    exact hc
  have hKe : 3 ≤ (K \ e).card := by
    have heq : K \ (K ∩ e) = K \ e := by
      ext b
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : K ∩ e ⊆ K)
    rw [heq] at hc
    omega
  have hKeL : K \ e ⊆ L := by
    intro b hb
    obtain ⟨hbK,hbe⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbN,hcode⟩ := hbase b hbK
    have hcode' : codegree E a b ≤ 1 := by simpa [hbe] using hcode
    have hb7 : degree E b ≤ 7 := by
      by_contra hn
      have hc := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 b a (by omega)
        ((shadow_symmetric E a b).mp hbN)
      rw [codegree_symm E b a] at hc
      omega
    exact Finset.mem_filter.mpr ⟨hKZ hbK,hb7⟩
  have haKe : a ∉ K \ e := fun h => (Finset.not_mem_erase a _) (Finset.mem_sdiff.mp h).1
  have huKe : u ∉ insert a (K \ e) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hua h
    · exact hout (hKP (Finset.mem_sdiff.mp h).1)
  have hlow : 5 ≤ L.card := by
    have hc := Finset.card_le_card
      (Finset.insert_subset huL (Finset.insert_subset haL hKeL))
    rw [Finset.card_insert_of_not_mem huKe,Finset.card_insert_of_not_mem haKe] at hc
    omega
  obtain ⟨hLc,hno8⟩ := five_low_with_degree_five_extra12 E Z hD hZ
    ⟨a,haZ,by omega⟩ hlow
  have hKL : K ⊆ L := by
    intro b hb
    obtain ⟨hbN,hcode⟩ := hbase b hb
    have hcode' : codegree E a b ≤ 2 := by
      by_cases h : b ∈ e <;> simp [h] at hcode <;> omega
    have hbZ := hKZ hb
    have hb8 : degree E b ≤ 8 := by
      by_contra hn
      have hb9 : degree E b = 9 := by have hh := hZ b hbZ; omega
      have hc := degree_nine_codegree_ge_three E hs.1 hs.2.1 b a hb9
        ((shadow_symmetric E a b).mp hbN)
      rw [codegree_symm E b a] at hc
      omega
    exact Finset.mem_filter.mpr ⟨hbZ,hno8 b hbZ hb8⟩
  have huK : u ∉ insert a K := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hua h
    · exact hout (hKP h)
  have hc := Finset.card_le_card
    (Finset.insert_subset huL (Finset.insert_subset haL hKL))
  rw [Finset.card_insert_of_not_mem huK,Finset.card_insert_of_not_mem
    (Finset.not_mem_erase a _),hK] at hc
  change L.card = 5 at hLc
  omega

theorem degree_nine_locked_core_extra12 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) 
    (hD : totalDefect E ≤ Z.card+12) (hiso : IsolatedSet E Z)
    (hZ : ∀ b ∈ Z, degree E b ≤ 9)
    (v : V) (hvZ : v ∈ Z) (h9 : degree E v = 9) :
    ∃ C p : Finset V, LockedNineCore E v C p := by
  classical
  let N := shadowNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  obtain ⟨p,hp2,hpN,hprof⟩ := degree_nine_codegree_profile E hs.1 hs.2.1 v h9
  let C := insert v (N \ p)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hC4 : C.card = 4 := by
    dsimp [C]
    rw [Finset.card_insert_of_not_mem (fun hm => hvN (Finset.mem_sdiff.mp hm).1),
      Finset.card_sdiff hpN,hN,hp2]
  have hd : Disjoint C p := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact hvN (hpN hp)
    · exact (Finset.mem_sdiff.mp h).2 hp
  have hP : closedNeighbors E v = C ∪ p := by
    ext a
    change a ∈ insert v N ↔ a ∈ insert v (N \ p) ∪ p
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hp' : a ∈ p
        · exact Or.inr hp'
        · exact Or.inl (Or.inr ⟨h,hp'⟩)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr h.1
      · exact Or.inr (hpN h)
  have hCeq : ∀ a ∈ C, closedNeighbors E a = C ∪ p := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | haN
    · subst a
      exact hP
    · obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp haN
      have h4 : codegree E v a = 4 := by rw [hprof a hm,if_neg hnot]
      have hn := degree_nine_four_neighbor_narrow_extra12 E hs Z hD hiso hZ
        v a hvZ h9 hm h4
      exact (narrow_codegree_four_closed_eq E hs.1 v a hN hm h4 hn).trans hP
  have hPc : (C ∪ p).card = 6 := by
    rw [Finset.card_union_of_disjoint hd,hC4,hp2]
  have hnarrow (a : V) (ha : a ∈ C) : (shadowNeighbors E a).card = 5 := by
    rw [← closedNeighbors_erase_self E a,hCeq a ha,
      Finset.card_erase_of_mem (Finset.mem_union_left _ ha),hPc]
  have hcore : C.powersetCard 3 ⊆ E := by
    intro e he
    obtain ⟨heC,he3⟩ := Finset.mem_powersetCard.mp he
    apply narrow_triangle_mem E hs e he3
    · intro a ha
      rw [hnarrow a (heC ha)]
    · intro a ha b hb hne
      rw [← closedNeighbors_erase_self E a,hCeq a (heC ha)]
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ (heC hb)⟩
  have hport : ∀ a ∈ p, codegree E v a = 3 := by
    intro a ha
    rw [hprof a (hpN ha),if_pos ha]
  have hspokes : ∀ a ∈ p, ∀ c ∈ C.erase v, ({v,a,c}:Finset V) ∈ E := by
    intro a ha c hc
    obtain ⟨hcv,hcC⟩ := Finset.mem_erase.mp hc
    have hcN : c ∈ N \ p := (Finset.mem_insert.mp hcC).resolve_left hcv
    have h4 : codegree E v c = 4 := by
      rw [hprof c (Finset.mem_sdiff.mp hcN).1,if_neg (Finset.mem_sdiff.mp hcN).2]
    have hne : a ≠ c := fun h => (Finset.mem_sdiff.mp hcN).2 (h ▸ ha)
    have he := codegree_four_all_spokes E hs.1 v c hN (Finset.mem_sdiff.mp hcN).1 h4 a
      (Finset.mem_erase.mpr ⟨hne,hpN ha⟩)
    have heq : ({v,c,a}:Finset V) = {v,a,c} := by ext b; simp [or_comm,or_left_comm]
    rwa [heq] at he
  have hwide : ∃ a ∈ p, 6 ≤ (shadowNeighbors E a).card := by
    obtain ⟨a,ha,hw⟩ := degree_nine_has_wide_neighbor E hs v h9
    refine ⟨a,?_ ,hw⟩
    by_contra hn
    have haC : a ∈ C := Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,hn⟩))
    have hc := hnarrow a haC
    omega
  exact ⟨C,p,⟨hC4,hp2,hd,Finset.mem_insert_self _ _,hCeq,hcore,hport,hspokes,hwide⟩⟩

theorem LockedNineCore.weak_wide_port_impossible_extra12 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) 
    (hD : totalDefect E ≤ Z.card+12) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (C : Finset V) (a b : V) (hab : a ≠ b)
    (h : LockedNineCore E v C {a,b})
    (hw : 6 ≤ (shadowNeighbors E a).card) (h5 : degree E a ≤ 5) : False := by
  classical
  let P := C ∪ ({a,b}:Finset V)
  let Low := Z.filter (fun x => degree E x ≤ 7)
  have ha : a ∈ ({a,b}:Finset V) := by simp
  have hb : b ∈ ({a,b}:Finset V) := by simp
  have haC := h.port_ne_core E v C {a,b} a ha
  have hbC := h.port_ne_core E v C {a,b} b hb
  have hPZ : P ⊆ Z := h.block_subset_residual E Z hiso v C {a,b} hvZ
  have haP : a ∈ P := Finset.mem_union_right _ ha
  have hbP : b ∈ P := Finset.mem_union_right _ hb
  have haZ := hPZ haP
  have hbZ := hPZ hbP
  obtain ⟨T,hT,hTsub,hTnon,hex⟩ := h.weak_port_spoke_or_extra E hs v C {a,b} a ha h5
  have hPcard : P.card = 6 := h.block_card E v C {a,b}
  have hexterior : ∃ u ∈ shadowNeighbors E a, u ∉ P := by
    by_contra hn
    push_neg at hn
    have hsub : shadowNeighbors E a ⊆ P.erase a := by
      intro u hu
      have hne : u ≠ a := fun he => not_mem_own_shadow E a (he ▸ hu)
      exact Finset.mem_erase.mpr ⟨hne,hn u hu⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP,hPcard] at hc
    omega
  obtain ⟨u,huN,huout⟩ := hexterior
  obtain ⟨e,heE,hea,heu,_⟩ := (mem_shadowNeighbors E a u).mp huN
  have heI : e ∈ incident E a := Finset.mem_filter.mpr ⟨heE,hea⟩
  have heT : e ∈ T := by
    rw [hex] at heI
    rcases Finset.mem_union.mp heI with heS | heT
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp heS
      simp only [Finset.mem_insert,Finset.mem_singleton] at heu
      rcases heu with rfl | rfl | rfl
      · exact False.elim (huout (Finset.mem_union_left _ h.center_mem))
      · exact False.elim (huout haP)
      · exact False.elim (huout (Finset.mem_union_left _ (Finset.mem_erase.mp hc).2))
    · exact heT
  obtain ⟨x,hxN,hxout,hx7⟩ := h.weak_port_exterior_low E hs v C a b hab
    T hT hTsub hex e heT u heu huout
  have hxZ := shadow_subset_of_incident_closed E Z hiso a haZ hxN
  let I := T.filter (fun g => g ⊆ P)
  have hI : I.card ≤ 1 := by
    have hsub : I ⊆ T.erase e := by
      intro f hf
      obtain ⟨hfT,hfP⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨fun hh => huout (hfP (hh.symm ▸ heu)),hfT⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem heT] at hc
    omega
  have hb_in_extra (g : Finset V) (hg : g ∈ I) : b ∈ g := by
    obtain ⟨hgT,hgP⟩ := Finset.mem_filter.mp hg
    have hn := hTnon g hgT
    by_contra hbn
    apply hn
    intro c hc
    obtain ⟨hca,hcg⟩ := Finset.mem_erase.mp hc
    rcases Finset.mem_union.mp (hgP hcg) with hcC | hp
    · exact hcC
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact False.elim (hca rfl)
      · exact False.elim (hbn hcg)
  let B := I.biUnion (fun g => C ∩ g)
  have hB : B.card ≤ 1 := by
    have hsmall : ∀ g ∈ I, (C ∩ g).card ≤ 1 := by
      intro g hg
      have hgT := (Finset.mem_filter.mp hg).1
      obtain ⟨hgE,hga⟩ := Finset.mem_filter.mp (hTsub hgT)
      have hgb := hb_in_extra g hg
      have hsub : C ∩ g ⊆ (g.erase a).erase b := by
        intro y hy
        obtain ⟨hyC,hyg⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨fun hh => hbC (hh ▸ hyC),
          Finset.mem_erase.mpr ⟨fun hh => haC (hh ▸ hyC),hyg⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hab,hgb⟩),
        Finset.card_erase_of_mem hga,hs.1 g hgE] at hc
      exact hc
    calc
      B.card ≤ ∑ g ∈ I, (C ∩ g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ I, (1:ℕ) := Finset.sum_le_sum hsmall
      _ = I.card := by simp
      _ ≤ 1 := hI
  have hleaf_code (c : V) (hc : c ∈ C.erase v) :
      codegree E a c ≤ 1 + (if c ∈ B then 1 else 0) := by
    let J := I.filter (fun g => c ∈ g)
    have hsub : ((incident E a).filter (fun g => c ∈ g)) ⊆
        insert ({v,a,c}:Finset V) J := by
      intro g hg
      obtain ⟨hgI,hcg⟩ := Finset.mem_filter.mp hg
      rw [hex] at hgI
      rcases Finset.mem_union.mp hgI with hgS | hgT
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hgS
        have hcv := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := fun hh => haC (hh ▸ (Finset.mem_erase.mp hc).2)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hcg
        have hcd := (hcg.resolve_left hcv).resolve_left hca
        subst d
        exact Finset.mem_insert_self _ _
      · have hgP : g ⊆ P := by
          have hs' := edge_subset_closed E c g (Finset.mem_filter.mp (hTsub hgT)).1 hcg
          rw [h.closed_eq c (Finset.mem_erase.mp hc).2] at hs'
          exact hs'
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hgT,hgP⟩,hcg⟩))
    have hJ : J.card ≤ 1 := (Finset.card_filter_le _ _).trans hI
    have hcJ : J.card ≤ if c ∈ B then 1 else 0 := by
      by_cases hm : c ∈ B
      · simpa [hm] using hJ
      · have hzero : J = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro g hg
          obtain ⟨hgI,hcg⟩ := Finset.mem_filter.mp hg
          exact hm (Finset.mem_biUnion.mpr ⟨g,hgI,
            Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hc).2,hcg⟩⟩)
        simp [hzero,hm]
    calc
      codegree E a c ≤ (insert ({v,a,c}:Finset V) J).card := Finset.card_le_card hsub
      _ ≤ J.card+1 := Finset.card_insert_le _ _
      _ ≤ _ := by omega
  have hb7 : degree E b ≤ 7 := by
    by_contra hn
    have hN5 := high_degree_shadow_five E hs.1 hs.2.1 b (by omega)
    have hNP := h.narrow_port_inside E hs v C {a,b} b hb (by omega)
    have haN : a ∈ shadowNeighbors E b := by
      by_contra hnot
      have hsub : shadowNeighbors E b ⊆ C := by
        intro y hy
        rcases Finset.mem_union.mp (hNP hy) with hyC | hyP
        · exact hyC
        · simp only [Finset.mem_insert,Finset.mem_singleton] at hyP
          rcases hyP with hya | hyb
          · exact False.elim (hnot (hya ▸ hy))
          · exact False.elim (not_mem_own_shadow E b (hyb ▸ hy))
      have hc := Finset.card_le_card hsub
      rw [hN5,h.core_card] at hc
      omega
    have hsub : ((incident E a).filter (fun g => b ∈ g)) ⊆ I := by
      intro g hg
      obtain ⟨hgI,hbg⟩ := Finset.mem_filter.mp hg
      rw [hex] at hgI
      rcases Finset.mem_union.mp hgI with hgS | hgT
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hgS
        simp only [Finset.mem_insert,Finset.mem_singleton] at hbg
        rcases hbg with h' | h' | h'
        · exact False.elim (hbC (h'.symm ▸ h.center_mem))
        · exact False.elim (hab h'.symm)
        · exact False.elim (hbC (h'.symm ▸ (Finset.mem_erase.mp hc).2))
      · have hgP : g ⊆ P := by
          intro y hy
          by_cases hh : y = b
          · exact hh.symm ▸ hbP
          · exact hNP (shadow_of_edge E g (Finset.mem_filter.mp (hTsub hgT)).1 b y hbg hy hh)
        exact Finset.mem_filter.mpr ⟨hgT,hgP⟩
    have hc := (Finset.card_le_card hsub).trans hI
    change codegree E a b ≤ 1 at hc
    have h2 := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 b a (by omega) haN
    rw [codegree_symm E b a] at h2
    omega
  let K := C.erase v \ B
  have hK : 2 ≤ K.card := by
    have hsub : C.erase v ⊆ K ∪ B := by
      intro c hc
      by_cases hh : c ∈ B
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,hh⟩)
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le K B)
    rw [Finset.card_erase_of_mem h.center_mem,h.core_card] at hcount
    omega
  have hKL : K ⊆ Low := by
    intro c hc
    obtain ⟨hcK,hcB⟩ := Finset.mem_sdiff.mp hc
    have hcC := (Finset.mem_erase.mp hcK).2
    have hcZ := hPZ (Finset.mem_union_left _ hcC)
    have hcode := hleaf_code c hcK
    simp only [if_neg hcB,add_zero] at hcode
    have hcN := h.core_adjacent E v C {a,b} c a hcC haP
      (fun hh => haC (hh ▸ hcC))
    have hc7 : degree E c ≤ 7 := by
      by_cases h8 : 8 ≤ degree E c
      · have h2 := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 c a h8 hcN
        rw [codegree_symm E c a] at h2
        omega
      · omega
    exact Finset.mem_filter.mpr ⟨hcZ,hc7⟩
  have haL : a ∈ Low := Finset.mem_filter.mpr ⟨haZ,by omega⟩
  have hbL : b ∈ Low := Finset.mem_filter.mpr ⟨hbZ,hb7⟩
  have hxL : x ∈ Low := Finset.mem_filter.mpr ⟨hxZ,hx7⟩
  have hcount (A : Finset V) (hAC : A ⊆ C) (hAL : A ⊆ Low) :
      A.card+3 ≤ Low.card := by
    have han : a ∉ A := fun hm => haC (hAC hm)
    have hbn : b ∉ insert a A := by
      simp only [Finset.mem_insert]
      exact fun hm => hm.elim (Ne.symm hab) (fun h' => hbC (hAC h'))
    have hxn : x ∉ insert b (insert a A) := by
      simp only [Finset.mem_insert]
      intro hm
      rcases hm with rfl | rfl | hm
      · exact hxout hbP
      · exact hxout haP
      · exact hxout (Finset.mem_union_left _ (hAC hm))
    have hcard := Finset.card_le_card
      (Finset.insert_subset hxL (Finset.insert_subset hbL (Finset.insert_subset haL hAL)))
    rw [Finset.card_insert_of_not_mem hxn,Finset.card_insert_of_not_mem hbn,
      Finset.card_insert_of_not_mem han] at hcard
    omega
  have hlow : 5 ≤ Low.card := by
    have hc := hcount K (fun y hy => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2) hKL
    omega
  obtain ⟨hLow,hno8⟩ := five_low_with_degree_five_extra12 E Z hD hZ ⟨a,haZ,h5⟩ hlow
  have hAll : C.erase v ⊆ Low := by
    intro c hc
    have hcC := (Finset.mem_erase.mp hc).2
    have hcZ := hPZ (Finset.mem_union_left _ hcC)
    have hcN := h.core_adjacent E v C {a,b} c a hcC haP
      (fun hh => haC (hh ▸ hcC))
    have hcode : codegree E a c ≤ 2 := by
      have hh := hleaf_code c hc
      split at hh <;> omega
    have hc8 : degree E c ≤ 8 := by
      by_cases h9 : degree E c = 9
      · have h3 := degree_nine_codegree_ge_three E hs.1 hs.2.1 c a h9 hcN
        rw [codegree_symm E c a] at h3
        omega
      · have hh := hZ c hcZ
        omega
    exact Finset.mem_filter.mpr ⟨hcZ,hno8 c hcZ hc8⟩
  have hc := hcount (C.erase v) (Finset.erase_subset _ _) hAll
  rw [Finset.card_erase_of_mem h.center_mem,h.core_card] at hc
  change Low.card = 5 at hLow
  omega

theorem LockedNineCore.regularize_extra12 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) 
    (hD : totalDefect E ≤ Z.card+12) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (C : Finset V) (a b : V) (hab : a ≠ b)
    (h : LockedNineCore E v C {a,b})
    (hwide : 6 ≤ (shadowNeighbors E a).card) :
    RegularNineBlock E C {a,b} := by
  classical
  have ha : a ∈ ({a,b}:Finset V) := by simp
  have hb : b ∈ ({a,b}:Finset V) := by simp
  have haC := h.port_ne_core E v C {a,b} a ha
  have hbC := h.port_ne_core E v C {a,b} b hb
  have ha6 : 6 ≤ degree E a := by
    by_cases hh : degree E a ≤ 5
    · exact False.elim (h.weak_wide_port_impossible_extra12 E hs Z hD hiso hZ
        v hvZ C a b hab hwide hh)
    · omega
  have haR : RegularCorePort E C a := Or.inr
    (h.strong_wide_port E hs v C {a,b} a ha hwide ha6)
  have hbR : RegularCorePort E C b := by
    by_cases hw : 6 ≤ (shadowNeighbors E b).card
    · have hb6 : 6 ≤ degree E b := by
        by_cases hh : degree E b ≤ 5
        · have hswap : ({a,b}:Finset V) = {b,a} := by ext x; simp [or_comm]
          have h' : LockedNineCore E v C {b,a} := hswap ▸ h
          exact False.elim (h'.weak_wide_port_impossible_extra12 E hs Z hD hiso hZ
            v hvZ C b a (Ne.symm hab) hw hh)
        · omega
      exact Or.inr (h.strong_wide_port E hs v C {a,b} b hb hw hb6)
    · have hn : (shadowNeighbors E b).card ≤ 5 := by omega
      have hNsub := h.narrow_port_inside E hs v C {a,b} b hb hn
      have haN : a ∉ shadowNeighbors E b := by
        intro hm
        obtain ⟨e,he,hbe,hae,_⟩ := (mem_shadowNeighbors E b a).mp hm
        have hS : ((e.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab,hbe⟩),
            Finset.card_erase_of_mem hae,hs.1 e he]
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((e.erase a).erase b).card by omega)
        obtain ⟨hxb,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxa,hxe⟩ := Finset.mem_erase.mp hx'
        have hxN := shadow_of_edge E e he b x hbe hxe hxb
        have hxC : x ∈ C := by
          rcases Finset.mem_union.mp (hNsub hxN) with hc | hp
          · exact hc
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
            exact False.elim (hp.elim hxa hxb)
        exact haR.no_mixed_pair E C a e he hae x b hxC hbC hxa
          (Ne.symm hab) hxe hbe
      have hN : shadowNeighbors E b = C := by
        apply Finset.Subset.antisymm _ (h.core_subset_port_shadow E v C {a,b} b hb)
        intro x hx
        rcases Finset.mem_union.mp (hNsub hx) with hc | hp
        · exact hc
        · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with hea | heb
          · exact False.elim (haN (hea ▸ hx))
          · exact False.elim (not_mem_own_shadow E b (heb ▸ hx))
      have hl : ((incident E b).image fun e => e.erase b) = C.powersetCard 2 := by
        apply Finset.Subset.antisymm
        · apply link_image_subset E b hs.1 _ subset_rfl
          intro e he x hx
          rw [← hN]
          exact Finset.mem_biUnion.mpr ⟨e,he,hx⟩
        · intro r hr
          have hbr : b ∉ r := fun hh => hbC ((Finset.mem_powersetCard.mp hr).1 hh)
          have he := h.narrow_port_complete E hs v C {a,b} b hb hn r hr
          have hm := edge_erased_mem_link E b _ he (Finset.mem_insert_self _ _)
          rw [Finset.erase_insert hbr] at hm
          exact hm
      have hd : degree E b = 6 := by
        have hcard := link_image_card E b (incident E b) subset_rfl
        rw [hl,Finset.card_powersetCard,h.core_card] at hcard
        exact hcard.symm
      exact Or.inl ⟨hd,hN,hl⟩
  have hR : ∀ p ∈ ({a,b}:Finset V), RegularCorePort E C p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hea | heb
    · exact hea.symm ▸ haR
    · exact heb.symm ▸ hbR
  have hPZ := h.block_subset_residual E Z hiso v C {a,b} hvZ
  have h9 : ∀ x ∈ C, degree E x = 9 := by
    intro x hx
    have hge := complete_four_core_two_ports_degree_ge_nine E hs.1 C h.core_card
      a b hab haC hbC h.core_edges (fun p hp => (hR p hp).complete E C p) x hx
    have hle := hZ x (hPZ (Finset.mem_union_left _ hx))
    omega
  refine ⟨h.core_card,h.ports_card,h.disjoint,h.closed_eq,h9,h.core_edges,hR,?_⟩
  exact ⟨a,ha,(h.strong_wide_port E hs v C {a,b} a ha hwide ha6).1⟩

theorem degree_nine_regular_block_extra12 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) 
    (hD : totalDefect E ≤ Z.card+12) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (h9 : degree E v = 9) :
    ∃ C ports : Finset V, v ∈ C ∧ C ∪ ports ⊆ Z ∧ RegularNineBlock E C ports := by
  obtain ⟨C,ports,h⟩ := degree_nine_locked_core_extra12 E hs Z hD hiso hZ v hvZ h9
  obtain ⟨a,ha,hw⟩ := h.wide_port
  have h1 : (ports.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h1
  have hbmem : b ∈ ports.erase a := by rw [hb]; simp
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hbmem).1
  have heq : ports = {a,b} := by
    rw [← Finset.insert_erase ha,hb]
  have h' : LockedNineCore E v C {a,b} := heq ▸ h
  exact ⟨C,ports,h.center_mem,h.block_subset_residual E Z hiso v C ports hvZ,
    heq.symm ▸ h'.regularize_extra12 E hs Z hD hiso hZ v hvZ C a b hab hw⟩


omit [Fintype V] in
/-- In a regular block, there is at most one incident edge at a port
whose other vertices are not both in the core. -/
theorem regular_port_crossing_card_le (E : Hypergraph V) (C : Finset V)
    (a : V) (h : RegularCorePort E C a) :
    ((incident E a).filter (fun e => ¬ e.erase a ⊆ C)).card ≤ 1 := by
  classical
  let F := (incident E a).filter (fun e => ¬ e.erase a ⊆ C)
  have hcard := link_image_card E a F (Finset.filter_subset _ _)
  rcases h with ⟨_,_,hl⟩ | ⟨_,p,_,_,_,hl⟩
  · have he : F = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp he
      have hm : e.erase a ∈ (incident E a).image (fun e => e.erase a) :=
        Finset.mem_image.mpr ⟨e,hi,rfl⟩
      rw [hl] at hm
      exact hn (Finset.mem_powersetCard.mp hm).1
    change F.card ≤ 1
    simp [he]
  · have hsub : F.image (fun e => e.erase a) ⊆ {p} := by
      intro r hr
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp he
      have hm : e.erase a ∈ (incident E a).image (fun e => e.erase a) :=
        Finset.mem_image.mpr ⟨e,hi,rfl⟩
      rw [hl] at hm
      exact (Finset.mem_union.mp hm).resolve_left (fun h => hn (Finset.mem_powersetCard.mp h).1)
    have hc := Finset.card_le_card hsub
    rw [hcard,Finset.card_singleton] at hc
    exact hc

/-- An exterior vertex has at most two port-touching incident edges,
and otherwise uses a pair in the exterior. -/
theorem regular_block_exterior_degree_bound (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (C P : Finset V) (h : RegularNineBlock E C P)
    (x : V) (hx : x ∉ C ∪ P) :
    degree E x ≤ (Fintype.card V-7).choose 2+2 := by
  classical
  let R := univ \ (C ∪ P)
  let T := (incident E x).filter (fun e => e ⊆ R)
  let F (a : V) := (incident E a).filter (fun e => ¬ e.erase a ⊆ C)
  have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,h.block_card_six E C P]
  have hTsub : T.image (fun e => e.erase x) ⊆ (R.erase x).powersetCard 2 := by
    apply link_image_subset E x hs.1 T (Finset.filter_subset _ _)
    intro e he y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
      (Finset.mem_filter.mp he).2 (Finset.mem_erase.mp hy).2⟩
  have hT := Finset.card_le_card hTsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_powersetCard,
    Finset.card_erase_of_mem hxR,hR] at hT
  have hT' : T.card ≤ (Fintype.card V-7).choose 2 := by
    simpa only [Nat.sub_sub,show 6+1=7 by decide] using hT
  have hcover : incident E x ⊆ T ∪ P.biUnion F := by
    intro e he
    by_cases hsub : e ⊆ R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hsub⟩)
    · have hmeet : ∃ a ∈ e, a ∈ C ∪ P := by
        apply Classical.byContradiction
        intro hn
        exact hsub (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => hn ⟨a,ha,hh⟩⟩)
      obtain ⟨a,ha,haCP⟩ := hmeet
      have haP : a ∈ P := by
        rcases Finset.mem_union.mp haCP with haC | haP
        · have hclosed := edge_subset_closed E a e (Finset.mem_filter.mp he).1 ha
          rw [h.core_closed a haC] at hclosed
          exact False.elim (hx (hclosed (Finset.mem_filter.mp he).2))
        · exact haP
      have hxa : x ≠ a := fun hh => hx (hh.symm ▸ Finset.mem_union_right C haP)
      have hnx : x ∉ C := fun hh => hx (Finset.mem_union_left _ hh)
      have heF : e ∈ F a := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,ha⟩,
          fun hh => hnx (hh (Finset.mem_erase.mpr ⟨hxa,(Finset.mem_filter.mp he).2⟩))⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,haP,heF⟩)
  have hF : (P.biUnion F).card ≤ 2 := by
    calc
      _ ≤ ∑ a ∈ P, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, (1:ℕ) := Finset.sum_le_sum (fun a ha =>
        regular_port_crossing_card_le E C a (h.regular_port a ha))
      _ = _ := by simp [h.ports_card]
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  change degree E x ≤ T.card+(P.biUnion F).card at hc
  omega

/-- All degree-nine vertices are regular whenever the excess defect is
at most twelve. On 9..11 vertices, one such block already costs too
much defect, since all exterior vertices are low and avoid its core. -/
theorem small_extra12_no_nine (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn9 : 9 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11)
    (hmax : ∀ v, degree E v ≤ 9) (hD : totalDefect E ≤ Fintype.card V+12) :
    ∀ v, degree E v ≤ 8 := by
  classical
  intro v
  by_contra hn
  have hv : degree E v = 9 := by have := hmax v; omega
  obtain ⟨C,P,_,_,h⟩ := degree_nine_regular_block_extra12 E hs univ
    (by simpa using hD) (fun _ _ _ _ => Finset.subset_univ _) (fun x _ => hmax x)
    v (Finset.mem_univ _) hv
  let A := C ∪ P
  let R := univ \ A
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R,A]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,h.block_card_six E C P]
  have hAd : 10 ≤ ∑ x ∈ A,(10-degree E x) := (h.defect_bounds E C P).1
  have hsplit : (∑ x ∈ R,(10-degree E x))+(∑ x ∈ A,(10-degree E x))=totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint A (univ \ A)).symm,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rfl
  have hRd : 3*R.card ≤ ∑ x ∈ R,(10-degree E x) := by
    calc
      _ = ∑ _x ∈ R,(3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have := regular_block_small_outside_low E hs hn11 C P h x (Finset.mem_sdiff.mp hx).2
        omega)
  have hn10 : Fintype.card V ≤ 10 := by omega
  have hRd' : 5*R.card ≤ ∑ x ∈ R,(10-degree E x) := by
    calc
      _ = ∑ _x ∈ R,(5:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have hh := regular_block_exterior_degree_bound E hs C P h x (Finset.mem_sdiff.mp hx).2
        have hc := Nat.choose_le_choose 2 (show Fintype.card V-7≤3 by omega)
        rw [show Nat.choose 3 2=3 by decide] at hc
        omega)
  omega

/-- Max degree nine and the target total defect at order ten or eleven
are incompatible. The max-eight endpoint is already excluded by the
previous shadow-cut theorem. -/
theorem ten_eleven_extra12_excluded (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn10 : 10 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11)
    (hmax : ∀ v, degree E v ≤ 9) :
    Fintype.card V+13 ≤ totalDefect E := by
  by_contra hh
  have h8 := small_extra12_no_nine E hs (by omega) hn11 hmax (by omega)
  have h := small_max_eight_defect E hs (by omega) hn11 h8
  by_cases hn : Fintype.card V=10
  · have hl := LowDefect.threshold_budget E hmax
    have he : LowDefect.belowEight E = univ := by ext v; simp [LowDefect.belowEight,h8 v]
    rw [he,Finset.card_univ] at hl
    have hL : (LowDefect.low E).card ≤ 2 := by omega
    have hh' := small_max_eight_few_low_defect E hs (by omega) hn11 h8 hL
    omega
  · omega

#print axioms five_low_with_degree_five_extra12
#print axioms degree_nine_four_neighbor_narrow_extra12
#print axioms degree_nine_locked_core_extra12
#print axioms LockedNineCore.weak_wide_port_impossible_extra12
#print axioms LockedNineCore.regularize_extra12
#print axioms degree_nine_regular_block_extra12
#print axioms regular_port_crossing_card_le
#print axioms regular_block_exterior_degree_bound
#print axioms small_extra12_no_nine
#print axioms ten_eleven_extra12_excluded


omit [Fintype V] in
/-- Every four-vertex core in a wide degree-seven link is a literal
shadow clique, since all six pairs lift to triples. -/
private theorem clique_of_complete_link_pairs (E : Hypergraph V) (v : V)
    (S : Finset V)
    (h : S.powersetCard 2 ⊆ (incident E v).image (fun e => e.erase v))
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x) :
    y ∈ shadowNeighbors E x := by
  have hp : ({x,y}:Finset V) ∈ S.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
      Finset.card_eq_two.mpr ⟨x,y,Ne.symm hne,rfl⟩⟩
  have he := link_pair_lifts E v _ (h hp)
  exact shadow_of_edge E _ he x y (by simp) (by simp) hne

/-- When the only low vertices are three degree-seven vertices, a
wide vertex's link has a complete four-core of high vertices and
its exceptional pair consists of the other two lows. -/
theorem wide_seven_core_three_lows (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hL : (LowDefect.low E).card = 3)
    (v : V) (h7 : degree E v = 7) (hw : 6 ≤ (shadowNeighbors E v).card) :
    ∃ S : Finset V, S.card = 4 ∧ S ⊆ univ \ LowDefect.low E ∧
      shadowNeighbors E v = S ∪ (LowDefect.low E).erase v ∧
      S.powersetCard 2 ⊆ (incident E v).image (fun e => e.erase v) := by
  classical
  obtain ⟨S,p,hS,hp,hd,hN,hlink⟩ := degree_seven_wide_link_structure E hs.1 hs.2.1 v h7 hw
  let L := LowDefect.low E
  have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hpL : p ⊆ L.erase v := by
    intro x hx
    have hxN : x ∈ shadowNeighbors E v := by rw [hN]; exact Finset.mem_union_right _ hx
    have h1 := wide_link_pair_codegree_one E v S p (S.powersetCard 2) hd hN
      Finset.Subset.rfl hlink x hx
    have hx7 := codegree_one_neighbor_low E hs.1 hs.2.1 v x hxN h1
    exact Finset.mem_erase.mpr ⟨fun hh => not_mem_own_shadow E v (hh ▸ hxN),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx7⟩⟩
  have hpEq : p = L.erase v := by
    apply Finset.eq_of_subset_of_card_le hpL
    rw [Finset.card_erase_of_mem hvL,hL,hp]
  have hSH : S ⊆ univ \ L := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hxL
    have hxN : x ∈ shadowNeighbors E v := by rw [hN]; exact Finset.mem_union_left _ hx
    have hxv : x ≠ v := fun hh => not_mem_own_shadow E v (hh ▸ hxN)
    have hxp : x ∈ p := hpEq.symm ▸ Finset.mem_erase.mpr ⟨hxv,hxL⟩
    exact (Finset.disjoint_left.mp hd) hx hxp
  refine ⟨S,hS,hSH,?_,?_⟩
  · rwa [hpEq] at hN
  · rw [hlink]
    exact Finset.subset_union_left

omit [Fintype V] in
/-- With at most six high vertices, two wide degree-seven centers
must have identical four-cores when there are exactly three lows.
A common core vertex cannot see the union of two different cores
and both low centers, as it has only five shadow neighbors. -/
theorem wide_seven_cores_equal (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (H : Finset V) (hH : H.card ≤ 6) (hhigh : ∀ x ∈ H, 8 ≤ degree E x)
    (p q : V) (hp : p ∉ H) (hq : q ∉ H) (hpq : p ≠ q)
    (S T : Finset V) (hS4 : S.card = 4) (hT4 : T.card = 4)
    (hS : S ⊆ H) (hT : T ⊆ H)
    (hSp : S ⊆ shadowNeighbors E p) (hTq : T ⊆ shadowNeighbors E q)
    (hSl : S.powersetCard 2 ⊆ (incident E p).image (fun e => e.erase p))
    (hTl : T.powersetCard 2 ⊆ (incident E q).image (fun e => e.erase q)) :
    S=T := by
  classical
  by_contra hne
  have hST : S ∪ T ⊆ H := Finset.union_subset hS hT
  have hc := Finset.card_le_card hST
  have hsum := Finset.card_union_add_card_inter S T
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S∩T).card by omega)
  obtain ⟨hxS,hxT⟩ := Finset.mem_inter.mp hx
  have hU : 5 ≤ (S ∪ T).card := by
    by_contra hh
    have heS := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : S ⊆ S ∪ T) (by omega)
    have heT := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : T ⊆ S ∪ T) (by omega)
    exact hne (heS.trans heT.symm)
  have hUsub : (S∪T).erase x ⊆ shadowNeighbors E x := by
    intro y hy
    obtain ⟨hny,hyU⟩ := Finset.mem_erase.mp hy
    rcases Finset.mem_union.mp hyU with hyS | hyT
    · exact clique_of_complete_link_pairs E p S hSl x y hxS hyS hny
    · exact clique_of_complete_link_pairs E q T hTl x y hxT hyT hny
  have hpN := (shadow_symmetric E p x).mp (hSp hxS)
  have hqN := (shadow_symmetric E q x).mp (hTq hxT)
  have hpU : p ∉ (S∪T).erase x := fun h => hp (hST (Finset.mem_erase.mp h).2)
  have hqU : q ∉ insert p ((S∪T).erase x) := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · exact hpq he.symm
    · exact hq (hST (Finset.mem_erase.mp he).2)
  have hsub := Finset.insert_subset hqN (Finset.insert_subset hpN hUsub)
  have hn := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hqU,Finset.card_insert_of_not_mem hpU,
    Finset.card_erase_of_mem (Finset.mem_union_left T hxS),
    high_degree_shadow_five E hs.1 hs.2.1 x (hhigh x (hS hxS))] at hn
  omega

/-- New shadow-cut shortcut for the three-low endpoint of the
nine-vertex maximum-eight case. All wide cores coincide; a high
vertex outside their common core therefore has only narrow
neighbors. This avoids any complement-graph or parity case split. -/
theorem nine_max_eight_three_low_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=9)
    (hmin : ∀ v, 7 ≤ degree E v) (hmax : ∀ v, degree E v ≤ 8)
    (hL : (LowDefect.low E).card = 3) : False := by
  classical
  let L := LowDefect.low E
  let H := univ \ L
  have hH : H.card=6 := by
    dsimp [H,L]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,hL]
  have hhigh (v : V) (hv : v ∈ H) : degree E v=8 := by
    have hn7 : ¬ degree E v ≤ 7 := fun hh => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have := hmax v
    omega
  have hlow (v : V) (hv : v ∈ L) : degree E v=7 := by
    have h7 := (Finset.mem_filter.mp hv).2
    have := hmin v
    omega
  have hshadow (v : V) : 5 ≤ (shadowNeighbors E v).card := by
    by_contra hh
    have h := shadow_pair_bound E hs.1 v
    have hc := Nat.choose_le_choose 2 (show (shadowNeighbors E v).card ≤ 4 by omega)
    rw [show Nat.choose 4 2=6 by decide] at hc
    have := hmin v
    omega
  by_cases hwide : ∃ p : V, 6 ≤ (shadowNeighbors E p).card
  · obtain ⟨p,hp⟩ := hwide
    have hp7 : degree E p=7 := by
      have hh := hmin p
      have hh' := hmax p
      by_contra hne
      have h := high_degree_shadow_five E hs.1 hs.2.1 p (by omega)
      omega
    have hpL : p ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hpH : p ∉ H := fun hh => (Finset.mem_sdiff.mp hh).2 hpL
    obtain ⟨S,hS4,hS,hSN,hSl⟩ := wide_seven_core_three_lows E hs hL p hp7 hp
    change S ⊆ H at hS
    have hSshadow : S ⊆ shadowNeighbors E p := by rw [hSN]; exact Finset.subset_union_left
    have hother (q : V) (hq : 6 ≤ (shadowNeighbors E q).card) :
        shadowNeighbors E q ⊆ S ∪ L := by
      by_cases hpq : p=q
      · subst q
        rw [hSN]
        exact Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (Finset.erase_subset _ _) Finset.subset_union_right)
      · have hq7 : degree E q=7 := by
          have hh := hmin q
          have hh' := hmax q
          by_contra hne
          have h := high_degree_shadow_five E hs.1 hs.2.1 q (by omega)
          omega
        have hqL : q ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
        have hqH : q ∉ H := fun hh => (Finset.mem_sdiff.mp hh).2 hqL
        obtain ⟨T,hT4,hT,hTN,hTl⟩ := wide_seven_core_three_lows E hs hL q hq7 hq
        change T ⊆ H at hT
        have hTshadow : T ⊆ shadowNeighbors E q := by rw [hTN]; exact Finset.subset_union_left
        have heq := wide_seven_cores_equal E hs H (by omega)
          (fun x hx => by rw [hhigh x hx]) p q hpH hqH hpq S T hS4 hT4 hS hT hSshadow hTshadow hSl hTl
        rw [hTN,← heq]
        exact Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (Finset.erase_subset _ _) Finset.subset_union_right)
    have hdiff : (H\S).card=2 := by rw [Finset.card_sdiff hS,hH,hS4]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (H\S).card by omega)
    obtain ⟨hvH,hvS⟩ := Finset.mem_sdiff.mp hv
    have hvL := (Finset.mem_sdiff.mp hvH).2
    apply small_degree_eight_cut_impossible E hs (by omega) (by omega) v (hhigh v hvH)
    · intro x hx
      by_contra hh
      have hvN := (shadow_symmetric E v x).mp hx
      have hm := hother x (by omega) hvN
      exact (Finset.mem_union.mp hm).elim hvS hvL
    · intro y _
      exact hshadow y
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    apply small_degree_eight_cut_impossible E hs (by omega) (by omega) v (hhigh v hv)
    · intro x hx
      by_contra hh
      exact hwide ⟨x,by omega⟩
    · intro y _
      exact hshadow y

/-- The last local order-nine exclusion, now independent of any
finite enumeration: max degree nine and D≤21 are impossible. -/
theorem nine_extra12_excluded (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=9)
    (hmax : ∀ v, degree E v ≤ 9) :
    22 ≤ totalDefect E := by
  classical
  by_contra hh
  have h8 := small_extra12_no_nine E hs (by omega) (by omega) hmax (by omega)
  have hbudget := LowDefect.threshold_budget E hmax
  have he : LowDefect.belowEight E = univ := by ext v; simp [LowDefect.belowEight,h8 v]
  rw [he,Finset.card_univ,hn] at hbudget
  have hL : (LowDefect.low E).card=3 := by
    by_contra hne
    have hle : (LowDefect.low E).card ≤ 2 := by omega
    have h := small_max_eight_few_low_defect E hs (by omega) (by omega) h8 hle
    omega
  have hK : (LowDefect.six E).card=0 := by omega
  have hmin (v : V) : 7 ≤ degree E v := by
    by_contra hne
    have hv : v ∈ LowDefect.six E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have := Finset.card_pos.mpr ⟨v,hv⟩
    omega
  exact nine_max_eight_three_low_impossible E hs hn hmin h8 hL

#print axioms wide_seven_core_three_lows
#print axioms wide_seven_cores_equal
#print axioms nine_max_eight_three_low_impossible
#print axioms nine_extra12_excluded
#check nine_extra12_excluded
#check ten_eleven_extra12_excluded

end CampaignII.Berge

