import CampaignII.BergeIsolation18

/-! Codegree counts and the degree-nine / wide degree-seven link structures. -/
namespace CampaignII.Berge

open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem codegree_symm (E : Hypergraph V) (v u : V) :
    codegree E v u = codegree E u v := by
  unfold codegree
  congr 1
  ext e
  simp only [incident, Finset.mem_filter]
  tauto

/-- For distinct vertices, codegree equals the number of link pairs
containing the second vertex. -/
theorem codegree_eq_link_filter (E : Hypergraph V) (v u : V) (hne : u ≠ v) :
    codegree E v u =
      (((incident E v).image fun e => e.erase v).filter fun p => u ∈ p).card := by
  let F := (incident E v).filter (fun e => u ∈ e)
  have hi : Set.InjOn (fun e : Finset V => e.erase v) ↑F := by
    intro e he f hf h
    have heq := congrArg (insert v) h
    rw [Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
      Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2] at heq
    exact heq
  have heq : F.image (fun e => e.erase v) =
      ((incident E v).image fun e => e.erase v).filter fun p => u ∈ p := by
    ext p
    constructor
    · rintro hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heI,heu⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,heI,rfl⟩,
        Finset.mem_erase.mpr ⟨hne,heu⟩⟩
    · intro hp
      obtain ⟨hpL,hpu⟩ := Finset.mem_filter.mp hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hpL
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
        ⟨he,(Finset.mem_erase.mp hpu).2⟩,rfl⟩
  change F.card = _
  rw [← heq,Finset.card_image_of_injOn hi]

theorem codegree_sum_shadow (E : Hypergraph V) (hu : ThreeUniform E) (v : V) :
    (∑ u ∈ shadowNeighbors E v, codegree E v u) = 2 * degree E v := by
  classical
  calc
    _ = ∑ u ∈ shadowNeighbors E v, ∑ e ∈ incident E v, if u ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [codegree,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ e ∈ incident E v, ∑ u ∈ shadowNeighbors E v, if u ∈ e then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ _e ∈ incident E v, (2:ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter]
      have h : (shadowNeighbors E v).filter (fun u => u ∈ e) = e.erase v := by
        ext u
        constructor
        · intro hm
          obtain ⟨hs,hue⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_erase.mpr
            ⟨fun hh => not_mem_own_shadow E v (hh ▸ hs),hue⟩
        · intro hm
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e,he,hm⟩,(Finset.mem_erase.mp hm).2⟩
      rw [h,← Finset.card_eq_sum_ones,
        Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
        hu e (Finset.mem_filter.mp he).1]
    _ = _ := by simp [degree,Nat.mul_comm]

/-- All link pairs incident to u in a complete link on S. -/
theorem complete_pairs_filter_card (S : Finset V) (u : V) (hu : u ∈ S) :
    ((S.powersetCard 2).filter fun p => u ∈ p).card = S.card-1 := by
  let f : V → Finset V := fun w => {u,w}
  have heq : (S.erase u).image f = (S.powersetCard 2).filter fun p => u ∈ p := by
    ext p
    constructor
    · intro hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      have hw' := Finset.mem_erase.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hw'.2),
          Finset.card_eq_two.mpr ⟨u,w,Ne.symm hw'.1,rfl⟩⟩,by simp [f]⟩
    · intro hp
      obtain ⟨hp2,hpu⟩ := Finset.mem_filter.mp hp
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hp2
      have h1 : (p.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hpu,hcard]
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp h1
      have hwm : w ∈ p.erase u := by rw [hw]; simp
      have hwe := Finset.mem_erase.mp hwm
      refine Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hwe.1,hsub hwe.2⟩,?_⟩
      have h := Finset.insert_erase hpu
      rw [hw] at h
      exact h
  have hi : Set.InjOn f ↑(S.erase u) := by
    intro a ha b hb h
    have hm : a ∈ f b := by rw [← h]; simp [f]
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (Finset.mem_erase.mp ha).1
  rw [← heq,Finset.card_image_of_injOn hi,Finset.card_erase_of_mem hu]

theorem link_image_card (E : Hypergraph V) (v : V) (L : Hypergraph V)
    (hL : L ⊆ incident E v) :
    (L.image fun e => e.erase v).card = L.card := by
  apply Finset.card_image_of_injOn
  intro e he f hf h
  have hh := congrArg (insert v) h
  rw [Finset.insert_erase (Finset.mem_filter.mp (hL he)).2,
    Finset.insert_erase (Finset.mem_filter.mp (hL hf)).2] at hh
  exact hh

theorem link_image_subset (E : Hypergraph V) (v : V) (hu : ThreeUniform E)
    (L : Hypergraph V) (hL : L ⊆ incident E v) (S : Finset V)
    (hS : ∀ e ∈ L, e.erase v ⊆ S) :
    (L.image fun e => e.erase v) ⊆ S.powersetCard 2 := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_powersetCard.mpr ⟨hS e he,by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hL he)).2,
      hu e (Finset.mem_filter.mp (hL he)).1]⟩

/-- A degree-nine link is a complete five-vertex link minus exactly one pair. -/
theorem degree_nine_link_structure (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h9 : degree E v = 9) :
    ∃ p : Finset V, p.card = 2 ∧ p ⊆ shadowNeighbors E v ∧
      ((incident E v).image fun e => e.erase v) =
        (shadowNeighbors E v).powersetCard 2 \ {p} := by
  let N := shadowNeighbors E v
  let L := (incident E v).image fun e => e.erase v
  let P := N.powersetCard 2
  have hsub : L ⊆ P := link_image_subset E v hu _ subset_rfl N
    (fun e he u h => Finset.mem_biUnion.mpr ⟨e,he,h⟩)
  have hL : L.card = 9 := (link_image_card E v _ subset_rfl).trans h9
  have hP : P.card = 10 := by
    dsimp [P,N]
    rw [Finset.card_powersetCard,high_degree_shadow_five E hu hf v (by omega)]
    decide
  have hM : (P \ L).card = 1 := by rw [Finset.card_sdiff hsub,hP,hL]
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hM
  have hpP : p ∈ P := (Finset.mem_sdiff.mp
    (show p ∈ P \ L by rw [hp]; simp)).1
  obtain ⟨hpN,hp2⟩ := Finset.mem_powersetCard.mp hpP
  refine ⟨p,hp2,hpN,?_⟩
  change L = P \ {p}
  rw [← hp]
  exact (Finset.sdiff_sdiff_eq_self hsub).symm

/-- Codegree profile of the link at a degree-nine vertex. -/
theorem degree_nine_codegree_profile (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h9 : degree E v = 9) :
    ∃ p : Finset V, p.card = 2 ∧ p ⊆ shadowNeighbors E v ∧
      ∀ u ∈ shadowNeighbors E v,
        codegree E v u = if u ∈ p then 3 else 4 := by
  obtain ⟨p,hp2,hpN,hL⟩ := degree_nine_link_structure E hu hf v h9
  refine ⟨p,hp2,hpN,?_⟩
  intro u huN
  have hne : u ≠ v := fun h => not_mem_own_shadow E v (h ▸ huN)
  have hpP : p ∈ (shadowNeighbors E v).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨hpN,hp2⟩
  have hcard := complete_pairs_filter_card (shadowNeighbors E v) u huN
  rw [high_degree_shadow_five E hu hf v (by omega : 8 ≤ degree E v)] at hcard
  rw [codegree_eq_link_filter E v u hne,hL]
  by_cases hm : u ∈ p
  · have hEq :
        (((shadowNeighbors E v).powersetCard 2 \ {p}).filter fun q => u ∈ q) =
          (((shadowNeighbors E v).powersetCard 2).filter fun q => u ∈ q).erase p := by
      ext q; simp [and_assoc,and_left_comm,and_comm]
    rw [if_pos hm,hEq,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpP,hm⟩),hcard]
  · have hEq :
        (((shadowNeighbors E v).powersetCard 2 \ {p}).filter fun q => u ∈ q) =
          ((shadowNeighbors E v).powersetCard 2).filter fun q => u ∈ q := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1,_⟩,h2⟩; exact ⟨h1,h2⟩
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h1,fun h => hm (h ▸ h2)⟩,h2⟩
    rw [if_neg hm,hEq,hcard]

theorem degree_nine_codegree_ge_three (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v u : V) (h9 : degree E v = 9)
    (hm : u ∈ shadowNeighbors E v) : 3 ≤ codegree E v u := by
  obtain ⟨p,_,_,hp⟩ := degree_nine_codegree_profile E hu hf v h9
  rw [hp u hm]
  split <;> omega

theorem degree_nine_codegree_four_card (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h9 : degree E v = 9) :
    ((shadowNeighbors E v).filter fun u => codegree E v u = 4).card = 3 := by
  obtain ⟨p,hp2,hpN,hp⟩ := degree_nine_codegree_profile E hu hf v h9
  have heq : ((shadowNeighbors E v).filter fun u => codegree E v u = 4) =
      shadowNeighbors E v \ p := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    by_cases huN : u ∈ shadowNeighbors E v
    · rw [hp u huN]
      by_cases h : u ∈ p <;> simp [h,huN]
    · simp [huN]
  rw [heq,Finset.card_sdiff hpN,hp2,
    high_degree_shadow_five E hu hf v (by omega)]

/-- A degree-nine vertex must have a neighbor with at least six shadow neighbors. -/
theorem degree_nine_has_wide_neighbor (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (h9 : degree E v = 9) :
    ∃ u ∈ shadowNeighbors E v, 6 ≤ (shadowNeighbors E u).card := by
  classical
  by_contra hn
  let P := closedNeighbors E v
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),
      high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
  have hshadow (a : V) (ha : a ∈ P) : (shadowNeighbors E a).card ≤ 5 := by
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      rw [high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
    · by_contra hh
      exact hn ⟨a,h,by omega⟩
  obtain ⟨p,hp2,hpP,huniq⟩ := degree_nine_missing_pair E hs.1 hs.2.1 v h9
  have hmissing (a : V) (ha : a ∈ P) (u : V)
      (hu : u ∈ shadowNeighbors E a) (huP : u ∉ P) :
      ∃ b ∈ P.erase a, b ∉ shadowNeighbors E a := by
    by_contra hnone
    push_neg at hnone
    have hsub : P.erase a ⊆ shadowNeighbors E a := hnone
    have hun : u ∉ P.erase a := fun h => huP (Finset.mem_erase.mp h).2
    have h := Finset.card_le_card (Finset.insert_subset hu hsub)
    rw [Finset.card_insert_of_not_mem hun,Finset.card_erase_of_mem ha,hP] at h
    have hle := hshadow a ha
    omega
  have hiso : IsolatedSet E P := by
    intro a ha e he u hue
    by_contra huP
    have haE := (Finset.mem_filter.mp he).2
    have heE := (Finset.mem_filter.mp he).1
    have hua : u ≠ a := fun h => huP (h ▸ ha)
    have hu := shadow_of_edge E e heE a u haE hue hua
    obtain ⟨b,hb,hbn⟩ := hmissing a ha u hu huP
    have hbP := (Finset.mem_erase.mp hb).2
    have hab := Ne.symm (Finset.mem_erase.mp hb).1
    have hpab := huniq a ha b hbP hab hbn
    let K := (P.erase a).erase b
    have hK : K.card = 4 := by
      dsimp [K]
      rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha,hP]
    have hsub : K ⊆ shadowNeighbors E a := by
      intro c hc
      have hcP := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcb := (Finset.mem_erase.mp hc).1
      by_contra hcn
      have hpc := huniq a ha c hcP (Ne.symm hca) hcn
      have hc' : c ∈ ({a,b}:Finset V) := by rw [hpab,← hpc]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc'
      exact hc'.elim hca hcb
    have huK : u ∉ K := fun h =>
      huP (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have hshadowEq : insert u K = shadowNeighbors E a := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hu hsub)
      rw [Finset.card_insert_of_not_mem huK,hK]
      exact hshadow a ha
    let F := (e.erase a).erase u
    have huE : u ∈ e.erase a := Finset.mem_erase.mpr ⟨hua,hue⟩
    have hF : F.card = 1 := by
      dsimp [F]
      rw [Finset.card_erase_of_mem huE,Finset.card_erase_of_mem haE,hs.1 e heE]
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    have hcu := (Finset.mem_erase.mp hc).1
    have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hce := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hcs := shadow_of_edge E e heE a c haE hce hca
    rw [← hshadowEq] at hcs
    have hcK : c ∈ K := (Finset.mem_insert.mp hcs).resolve_left hcu
    have hcP := (Finset.mem_erase.mp (Finset.mem_erase.mp hcK).2).2
    have hcb := (Finset.mem_erase.mp hcK).1
    have huC := shadow_of_edge E e heE c u hce hue (Ne.symm hcu)
    obtain ⟨d,hd,hdn⟩ := hmissing c hcP u huC huP
    have hpd := huniq c hcP d (Finset.mem_erase.mp hd).2
      (Ne.symm (Finset.mem_erase.mp hd).1) hdn
    have hc' : c ∈ ({a,b}:Finset V) := by rw [hpab,← hpd]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc'
    exact hc'.elim hca hcb
  have hc := isolated_six_complete E hs P (by omega) hiso
  have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 P hP hc v
    (Finset.mem_insert_self _ _)
  omega


#print axioms codegree_sum_shadow
#print axioms degree_nine_codegree_profile
#print axioms degree_nine_codegree_four_card
#print axioms degree_nine_has_wide_neighbor

/-- A degree-seven center with at least six shadow neighbors has a
complete link on four vertices and one disjoint pair. -/
theorem degree_seven_wide_link_structure (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h7 : degree E v = 7)
    (hw : 6 ≤ (shadowNeighbors E v).card) :
    ∃ S p : Finset V, S.card = 4 ∧ p.card = 2 ∧ Disjoint S p ∧
      shadowNeighbors E v = S ∪ p ∧
      ((incident E v).image fun e => e.erase v) =
        S.powersetCard 2 ∪ {p} := by
  classical
  obtain ⟨S,T,hc⟩ := incidence_cover_exists E v hf
  have hd := degree_le_cover_bound E v hu S T hc
  have hcost := hc.2.2.1
  have hs4 : 4 ≤ S.card := by
    by_contra h
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at hd hcost <;>
      norm_num [Nat.choose] at hd <;> omega
  have hTne : T ≠ ∅ := by
    intro hz
    have hsub : shadowNeighbors E v ⊆ S := by
      intro u hu'
      obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hu'
      exact hc.2.2.2 e he (by simp [hz]) hm
    have h := Finset.card_le_card hsub
    omega
  have htpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
  have hs : S.card = 4 := by omega
  have ht : T.card = 1 := by omega
  obtain ⟨e,heq⟩ := Finset.card_eq_one.mp ht
  let p := e.erase v
  have he : e ∈ incident E v := hc.2.1 (by rw [heq]; simp)
  have hp2 : p.card = 2 := by
    dsimp [p]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
      hu e (Finset.mem_filter.mp he).1]
  have hsub : shadowNeighbors E v ⊆ S ∪ p := by
    intro u hu'
    obtain ⟨f,hf',hm⟩ := Finset.mem_biUnion.mp hu'
    by_cases hfe : f = e
    · subst f
      exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (hc.2.2.2 f hf' (by simp [heq,hfe]) hm)
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_add_card_inter S p
  rw [hs,hp2] at hunion
  have hi : (S ∩ p).card = 0 := by omega
  have hdisj : Disjoint S p := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp hi)
  have hN : shadowNeighbors E v = S ∪ p :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  let L := incident E v \ T
  have hLsub : L ⊆ incident E v := Finset.sdiff_subset
  have hLcard : L.card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card hc.2.1
    change L.card + T.card = degree E v at h
    omega
  have hP : (S.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard,hs]; decide
  have hcomplete : (L.image fun e => e.erase v) = S.powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le
    · exact link_image_subset E v hu L hLsub S
        (fun f hf' => hc.2.2.2 f (Finset.mem_sdiff.mp hf').1 (Finset.mem_sdiff.mp hf').2)
    · rw [link_image_card E v L hLsub,hLcard,hP]
  refine ⟨S,p,hs,hp2,hdisj,hN,?_⟩
  have heI : L ∪ T = incident E v := Finset.sdiff_union_of_subset hc.2.1
  rw [← heI,Finset.image_union,hcomplete,heq,Finset.image_singleton]

/-- Exact codegree profile at a wide degree-seven center: four neighbors
of codegree three, and two of codegree one. -/
theorem degree_seven_wide_codegree_profile (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h7 : degree E v = 7)
    (hw : 6 ≤ (shadowNeighbors E v).card) :
    ∃ p : Finset V, p.card = 2 ∧ p ⊆ shadowNeighbors E v ∧
      (shadowNeighbors E v).card = 6 ∧
      ∀ u ∈ shadowNeighbors E v,
        codegree E v u = if u ∈ p then 1 else 3 := by
  obtain ⟨S,p,hS,hp,hd,hN,hL⟩ := degree_seven_wide_link_structure E hu hf v h7 hw
  refine ⟨p,hp,by rw [hN]; exact Finset.subset_union_right,?_,?_⟩
  · rw [hN,Finset.card_union_of_disjoint hd,hS,hp]
  · intro u huN
    have hne : u ≠ v := fun h => not_mem_own_shadow E v (h ▸ huN)
    rw [codegree_eq_link_filter E v u hne,hL,Finset.filter_union]
    by_cases hm : u ∈ p
    · have hn : u ∉ S := fun h => (Finset.disjoint_left.mp hd) h hm
      have he : (S.powersetCard 2).filter (fun q => u ∈ q) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro q hq
        exact hn ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).1
          (Finset.mem_filter.mp hq).2)
      have hs : ({p} : Finset (Finset V)).filter (fun q => u ∈ q) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · intro h; subst q; exact ⟨rfl,hm⟩
      rw [he,hs,Finset.empty_union,Finset.card_singleton,if_pos hm]
    · have huS : u ∈ S := (Finset.mem_union.mp (hN ▸ huN)).resolve_right hm
      have h := complete_pairs_filter_card S u huS
      rw [hS] at h
      have hs : ({p} : Finset (Finset V)).filter (fun q => u ∈ q) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro q hq
        obtain ⟨he,hmem⟩ := Finset.mem_filter.mp hq
        have heq := Finset.mem_singleton.mp he
        exact hm (heq ▸ hmem)
      rw [hs,Finset.union_empty,if_neg hm,h]

theorem degree_seven_wide_codegree_one_card (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h7 : degree E v = 7)
    (hw : 6 ≤ (shadowNeighbors E v).card) :
    ((shadowNeighbors E v).filter fun u => codegree E v u = 1).card = 2 := by
  obtain ⟨p,hp,hsub,_,hprof⟩ := degree_seven_wide_codegree_profile E hu hf v h7 hw
  have heq : ((shadowNeighbors E v).filter fun u => codegree E v u = 1) = p := by
    ext u
    by_cases hm : u ∈ p
    · have hN := hsub hm
      simp [hm,hN,hprof u hN]
    · by_cases hN : u ∈ shadowNeighbors E v
      · simp [hm,hN,hprof u hN]
      · simp [hm,hN]
  rw [heq,hp]

theorem degree_seven_wide_no_codegree_four (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v u : V) (h7 : degree E v = 7)
    (hw : 6 ≤ (shadowNeighbors E v).card) (hm : u ∈ shadowNeighbors E v) :
    codegree E v u ≠ 4 := by
  obtain ⟨p,_,_,_,hprof⟩ := degree_seven_wide_codegree_profile E hu hf v h7 hw
  rw [hprof u hm]
  split <;> omega

theorem degree_seven_wide_two_codegree_one (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h7 : degree E v = 7)
    (hw : 6 ≤ (shadowNeighbors E v).card) :
    ∃ u w : V, u ≠ w ∧ u ∈ shadowNeighbors E v ∧ w ∈ shadowNeighbors E v ∧
      codegree E v u = 1 ∧ codegree E v w = 1 := by
  obtain ⟨p,hp,hsub,_,hprof⟩ := degree_seven_wide_codegree_profile E hu hf v h7 hw
  obtain ⟨u,w,hne,heq⟩ := Finset.card_eq_two.mp hp
  have hu : u ∈ p := by rw [heq]; simp
  have hw' : w ∈ p := by rw [heq]; simp
  exact ⟨u,w,hne,hsub hu,hsub hw',by rw [hprof u (hsub hu),if_pos hu],
    by rw [hprof w (hsub hw'),if_pos hw']⟩

#print axioms degree_seven_wide_link_structure
#print axioms degree_seven_wide_codegree_profile
#print axioms degree_seven_wide_codegree_one_card
#print axioms degree_seven_wide_no_codegree_four
#print axioms degree_seven_wide_two_codegree_one

end CampaignII.Berge
