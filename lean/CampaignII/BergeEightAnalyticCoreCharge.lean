import CampaignII.BergeEightAnalyticCore

/-! The local charge for a strong wide four-core. -/
namespace CampaignII.Berge.EightAnalytic
open Finset TenAnalytic
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem strong_singleCore_bound (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (w : V) (S p : Finset V) (L : Hypergraph V)
    (hd : Disjoint S p) (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p})
    (hwS : w∉S) (x : V) (hx : x∈S) (hxw : x≠w)
    (hx6 : 6≤degree E x) (hxwide : 6≤sdeg E x)
    (hwx : w∈shadowNeighbors E x) (hc : 2≤codegree E w x) :
    singleCoreCount E w S x≤1 := by
  classical
  obtain ⟨C,q,K,hC,hq,hCq,hshadow,hKsub,hKc,hK⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 x hx6 hxwide
  have hwC : w∈C := by
    rcases Finset.mem_union.mp (hshadow ▸ hwx) with h|h
    · exact h
    · have h1 := wide_link_pair_codegree_one E x C q K hCq hshadow hKsub hK w h
      rw [codegree_symm] at h1
      omega
  let T := C∩S
  have hwT : w∉T := fun h => hwS (Finset.mem_inter.mp h).2
  have htc : codegree E x w≤T.card := by
    apply codegree_le_third_set E x w (Ne.symm hxw) T hwT hs.1
    intro e he hxe hwe y hy
    by_cases hyw : y=w
    · exact Finset.mem_insert.mpr (Or.inl hyw)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨core_spoke_inside E x C q K hCq hKsub hK w hwC (Ne.symm hxw) e he hxe hwe hy,
        core_spoke_inside E w S p L hd hLsub hlink x hx hxw e he hwe hxe
          (Finset.mem_erase.mpr ⟨hyw,(Finset.mem_erase.mp hy).2⟩)⟩)
  let Q := univ \ insert w S
  let U := C∩Q
  have hdis : Disjoint (insert w T) U := by
    apply Finset.disjoint_left.mpr
    intro y hy hyU
    have hyQ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyU).2).2
    rcases Finset.mem_insert.mp hy with h|h
    · exact hyQ (Finset.mem_insert.mpr (Or.inl h))
    · exact hyQ (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).2)
  have hsub : insert w T∪U⊆C :=
    Finset.union_subset (Finset.insert_subset hwC Finset.inter_subset_left) Finset.inter_subset_left
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,Finset.card_insert_of_not_mem hwT,hC] at hsize
  rw [codegree_symm] at htc
  have hU : U.card≤1 := by omega
  have hsub' : (singleCoreEdges E w S x).image (fun e => e.erase x)⊆{q} := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    have hi := (Finset.mem_filter.mp he).1
    have h := edge_erased_mem_link E x e (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    rw [hK] at h
    rcases Finset.mem_union.mp h with h|h
    · exfalso
      have hCsub := (Finset.mem_powersetCard.mp (hKsub h)).1
      have hQsub := singleCore_edge_outside E w S x hx e he
      have hc := Finset.card_le_card (show e.erase x⊆U from
        fun y hy => Finset.mem_inter.mpr ⟨hCsub hy,hQsub hy⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2,hs.1 e (Finset.mem_filter.mp hi).1] at hc
      omega
    · exact h
  have hc' := Finset.card_le_card hsub'
  rw [link_image_card E x (singleCoreEdges E w S x) (Finset.filter_subset _ _),Finset.card_singleton] at hc'
  exact hc'

/-- Without an internal S-triple, a narrow core vertex carrying a
two-exterior edge cannot have degree eight. -/
theorem narrow_singleCore_no_inside (E : Hypergraph V) (hu : ThreeUniform E)
    (w : V) (S : Finset V) (hwS : w∉S) (x : V) (hx : x∈S)
    (hwx : w∈shadowNeighbors E x) (hnar : sdeg E x≤5)
    (hc : 2≤codegree E w x) (hC : codegree E w x≤(shadowNeighbors E x∩S).card)
    (hnone : ∀ e∈E, ¬ e⊆S) (hbpos : 0<singleCoreCount E w S x) :
    degree E x≤7 := by
  classical
  let U := shadowNeighbors E x∩S
  let Q := univ\insert w S
  let T := shadowNeighbors E x∩Q
  have hdis : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy').2).2
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2)
  have hnot : w∉U∪T := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hwS (Finset.mem_inter.mp h).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_self _ _)
  have hsub : insert w (U∪T)⊆shadowNeighbors E x :=
    Finset.insert_subset hwx (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hnot,Finset.card_union_of_disjoint hdis] at hcard
  change U.card+T.card+1≤sdeg E x at hcard
  change codegree E w x≤U.card at hC
  have hb := singleCore_pair_bound E hu w S x hx
  change singleCoreCount E w S x≤T.card.choose 2 at hb
  have hT2 : 2≤T.card := by
    by_contra h
    have ht : T.card=0 ∨ T.card=1 := by omega
    rcases ht with he|he <;> rw [he] at hb <;> norm_num [Nat.choose] at hb <;> omega
  have hUc : U.card=2 := by omega
  have hTc : T.card=2 := by omega
  have hcd : codegree E w x=2 := by omega
  let B := (incident E x).filter (fun e => w∉e)
  have hB : B.image (fun e => e.erase x)⊆
      (U∪T).powersetCard 2 \ U.powersetCard 2 := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heI,hew⟩ := Finset.mem_filter.mp he
    obtain ⟨heE,hex⟩ := Finset.mem_filter.mp heI
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro y hy
      have hyN : y∈shadowNeighbors E x := Finset.mem_biUnion.mpr ⟨e,heI,hy⟩
      by_cases hyS : y∈S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyN,hyS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyN,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
            (Finset.mem_insert.mp h).elim (fun h => hew (h ▸ (Finset.mem_erase.mp hy).2)) hyS⟩⟩)
    · rw [Finset.card_erase_of_mem hex,hu e heE]
    · intro h
      apply hnone e heE
      intro y hy
      by_cases hyx : y=x
      · exact hyx.symm ▸ hx
      · exact (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp h).1
          (Finset.mem_erase.mpr ⟨hyx,hy⟩))).2
  have hsubset : U.powersetCard 2⊆(U∪T).powersetCard 2 :=
    Finset.powersetCard_mono (Finset.subset_union_left)
  have hBc := Finset.card_le_card hB
  rw [link_image_card E x B (Finset.filter_subset _ _),Finset.card_sdiff hsubset,
    Finset.card_powersetCard,Finset.card_powersetCard,Finset.card_union_of_disjoint hdis,hUc,hTc] at hBc
  norm_num [Nat.choose] at hBc
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := incident E x) (fun e => w∈e)
  change codegree E x w+B.card=degree E x at hpart
  rw [codegree_symm,hcd] at hpart
  omega

end CampaignII.Berge.EightAnalytic
#print axioms CampaignII.Berge.EightAnalytic.strong_singleCore_bound
#print axioms CampaignII.Berge.EightAnalytic.narrow_singleCore_no_inside
