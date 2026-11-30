import CampaignII.BergeLowDefectBand
/-! Localize the strong-wide regular-block argument to the actual closed
neighborhood of a degree-nine center. No constraints outside that neighborhood
are imposed. Adapted from the verified BergeLowDefectBand proof. -/
namespace CampaignII.Berge
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem degree_nine_locked_core_local_strong (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (h9 : degree E v = 9)
    (hmin : ∀ a ∈ closedNeighbors E v, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a) :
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
      have hn : (shadowNeighbors E a).card ≤ 5 := by
        by_contra hh
        have h6 := hmin a (Finset.mem_insert_of_mem hm) (by omega)
        have hnar := nine_four_neighbor_narrow_of_six E hs v a h9 hm h4 h6
        omega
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

theorem locked_core_regular_local_strong (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (v : V) (C P : Finset V) (h : LockedNineCore E v C P)
    (hmin : ∀ a ∈ closedNeighbors E v, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a)
    (hmax : ∀ a ∈ closedNeighbors E v, degree E a ≤ 9) :
    RegularNineBlock E C P := by
  classical
  have hclosed := h.closed_eq v h.center_mem
  have port_mem (a : V) (ha : a ∈ P) : a ∈ closedNeighbors E v := by
    rw [hclosed]
    exact Finset.mem_union_right _ ha
  obtain ⟨a,ha,hw⟩ := h.wide_port
  have hp1 : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hp1
  have hbm : b ∈ P.erase a := by rw [hb]; simp
  have hbP := (Finset.mem_erase.mp hbm).2
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hbm).1
  have hP : P = {a,b} := by rw [← Finset.insert_erase ha,hb]
  have haC := h.port_ne_core E v C P a ha
  have hbC := h.port_ne_core E v C P b hbP
  have haR : RegularCorePort E C a := Or.inr (h.strong_wide_port E hs v C P a ha hw (hmin a (port_mem a ha) hw))
  have hbR : RegularCorePort E C b := by
    by_cases hwide : 6 ≤ (shadowNeighbors E b).card
    · exact Or.inr (h.strong_wide_port E hs v C P b hbP hwide (hmin b (port_mem b hbP) hwide))
    have hn : (shadowNeighbors E b).card ≤ 5 := by omega
    have hNsub := h.narrow_port_inside E hs v C P b hbP hn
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
        · rw [hP] at hp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          exact False.elim (hp.elim hxa hxb)
      exact haR.no_mixed_pair E C a e he hae x b hxC hbC hxa
        (Ne.symm hab) hxe hbe
    have hN : shadowNeighbors E b = C := by
      apply Finset.Subset.antisymm _ (h.core_subset_port_shadow E v C P b hbP)
      intro x hx
      rcases Finset.mem_union.mp (hNsub hx) with hc | hp
      · exact hc
      · rw [hP] at hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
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
        have he := h.narrow_port_complete E hs v C P b hbP hn r hr
        have hm := edge_erased_mem_link E b _ he (Finset.mem_insert_self _ _)
        rw [Finset.erase_insert hbr] at hm
        exact hm
    have hd : degree E b = 6 := by
      have hcard := link_image_card E b (incident E b) subset_rfl
      rw [hl,Finset.card_powersetCard,h.core_card] at hcard
      exact hcard.symm
    exact Or.inl ⟨hd,hN,hl⟩
  have hR : ∀ p ∈ P, RegularCorePort E C p := by
    intro p hp
    rw [hP] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hea | heb
    · exact hea.symm ▸ haR
    · exact heb.symm ▸ hbR
  have h9 : ∀ x ∈ C, degree E x = 9 := by
    intro x hx
    have hge := complete_four_core_two_ports_degree_ge_nine E hs.1 C h.core_card
      a b hab haC hbC h.core_edges (fun p hp => (hR p (hP.symm ▸ hp)).complete E C p) x hx
    have hxP : x ∈ closedNeighbors E v := by
      rw [hclosed]
      exact Finset.mem_union_left _ hx
    have := hmax x hxP
    omega
  exact ⟨h.core_card,h.ports_card,h.disjoint,h.closed_eq,h9,h.core_edges,hR,
    ⟨a,ha,(h.strong_wide_port E hs v C P a ha hw (hmin a (port_mem a ha) hw)).1⟩⟩

theorem degree_nine_regular_block_local_strong (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (v : V) (h9 : degree E v = 9)
    (hmin : ∀ a ∈ closedNeighbors E v, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a)
    (hmax : ∀ a ∈ closedNeighbors E v, degree E a ≤ 9) :
    ∃ C P : Finset V, v ∈ C ∧ RegularNineBlock E C P := by
  obtain ⟨C,P,h⟩ := degree_nine_locked_core_local_strong E hs v h9 hmin
  exact ⟨C,P,h.center_mem,locked_core_regular_local_strong E hs v C P h hmin hmax⟩


end CampaignII.Berge
#print axioms CampaignII.Berge.degree_nine_locked_core_local_strong
#print axioms CampaignII.Berge.locked_core_regular_local_strong
#print axioms CampaignII.Berge.degree_nine_regular_block_local_strong
