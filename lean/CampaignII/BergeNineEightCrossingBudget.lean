import CampaignII.BergeNineAnalyticHigh
import CampaignII.BergeRootTransport

/-! Exact local crossing charges for a degree-eight root, without
enumerating hypergraphs. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
namespace NineEight
open NineAnalytic
variable {V : Type*} [DecidableEq V] [Fintype V]

def oneCount (E : Hypergraph V) (Q : Finset V) (x : V) : ℕ :=
  ((incident E x).filter (fun e => e.erase x ⊆ Q)).card

def innerShadow (E : Hypergraph V) (v x : V) : Finset V :=
  shadowNeighbors (incident E v) x

theorem innerShadow_subset (E : Hypergraph V) (v x : V) :
    innerShadow E v x ⊆ shadowNeighbors E x ∩ closedNeighbors E v := by
  intro z hz
  obtain ⟨e,he,hxe,hze,hne⟩ := (mem_shadowNeighbors _ _ _).mp hz
  have h := Finset.mem_filter.mp he
  exact Finset.mem_inter.mpr ⟨shadow_of_edge E e h.1 x z hxe hze hne,
    edge_subset_closed E v e h.1 h.2 hze⟩

/-- With codegree at least two, all spokes through the root force
their other vertices into the strong wide four-core. -/
theorem strong_wide_inner_subset (E : Hypergraph V) (v x : V)
    (hxv : x ≠ v) (hcd : 2 ≤ codegree E v x)
    (S p : Finset V) (L : Finset (Finset V))
    (hd : Disjoint S p) (hN : shadowNeighbors E x=S∪p)
    (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E x).image fun e => e.erase x)=L∪{p})
    (hv : v∈shadowNeighbors E x) :
    innerShadow E v x⊆S := by
  have hvS : v∈S := by
    rcases Finset.mem_union.mp (hN ▸ hv) with h|h
    · exact h
    · have h1 := wide_link_pair_codegree_one E x S p L hd hN hLsub hlink v h
      rw [codegree_symm] at h1
      omega
  intro z hz
  by_cases heq : z=v
  · exact heq.symm ▸ hvS
  obtain ⟨e,he,hxe,hze,hne⟩ := (mem_shadowNeighbors _ _ _).mp hz
  obtain ⟨heE,hve⟩ := Finset.mem_filter.mp he
  have hmv : v∈e.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxv,hve⟩
  have hmz : z∈e.erase x := Finset.mem_erase.mpr ⟨hne,hze⟩
  have hm := edge_erased_mem_link E x e heE hxe
  rw [hlink] at hm
  rcases Finset.mem_union.mp hm with ha|ha
  · exact (Finset.mem_powersetCard.mp (hLsub ha)).1 hmz
  · exact False.elim ((Finset.disjoint_left.mp hd) hvS ((Finset.mem_singleton.mp ha) ▸ hmv))


theorem oneCount_le_crossing (E : Hypergraph V) (hu : ThreeUniform E)
    (P Q : Finset V) (hd : Disjoint P Q) (x : V) :
    oneCount E Q x≤crossingCount E P x := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨heI,heQ⟩ := Finset.mem_filter.mp he
  apply Finset.mem_filter.mpr
  refine ⟨heI,?_⟩
  intro heP
  have he2 : (e.erase x).card=2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp heI).2,
      hu e (Finset.mem_filter.mp heI).1]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(e.erase x).card by omega)
  exact (Finset.disjoint_left.mp hd) (heP (Finset.mem_erase.mp hz).2) (heQ hz)

theorem oneCount_shadow_bound (E : Hypergraph V) (hu : ThreeUniform E)
    (Q : Finset V) (x : V) (h : (shadowNeighbors E x∩Q).card≤2) :
    oneCount E Q x≤1 := by
  classical
  let T := (incident E x).filter (fun e => e.erase x⊆Q)
  have hsub : T.image (fun e => e.erase x)⊆(shadowNeighbors E x∩Q).powersetCard 2 := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heI,heQ⟩ := Finset.mem_filter.mp he
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro z hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,heI,hz⟩,heQ hz⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.mp heI).2,
        hu e (Finset.mem_filter.mp heI).1]
  have hc := Finset.card_le_card hsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_powersetCard] at hc
  exact hc.trans (by
    have he : (shadowNeighbors E x∩Q).card = 0 ∨ (shadowNeighbors E x∩Q).card=1 ∨
        (shadowNeighbors E x∩Q).card=2 := by omega
    rcases he with he|he|he <;> rw [he] <;> decide)

theorem oneCount_wide_bound (E : Hypergraph V) (Q : Finset V) (x : V)
    (S p : Finset V) (L : Finset (Finset V))
    (hS : (S∩Q).card≤1) (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E x).image fun e => e.erase x)=L∪{p}) :
    oneCount E Q x≤1 := by
  classical
  let T := (incident E x).filter (fun e => e.erase x⊆Q)
  have hsub : T.image (fun e => e.erase x)⊆{p} := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heI,heQ⟩ := Finset.mem_filter.mp he
    have hm := edge_erased_mem_link E x e (Finset.mem_filter.mp heI).1 (Finset.mem_filter.mp heI).2
    rw [hlink] at hm
    rcases Finset.mem_union.mp hm with ha|ha
    · obtain ⟨heS,he2⟩ := Finset.mem_powersetCard.mp (hLsub ha)
      have hc := Finset.card_le_card (Finset.subset_inter heS heQ)
      omega
    · exact ha
  have hc := Finset.card_le_card hsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_singleton] at hc
  exact hc

/-- A crossing edge with two endpoints in P can be identified by its
P-pair if every permitted P endpoint has at most one exterior neighbor. -/
theorem paired_crossings_bound (E : Hypergraph V) (hu : ThreeUniform E)
    (P Q L : Finset V) (hQ : Q=univ\P)
    (hL : ∀ x∈L,(shadowNeighbors E x∩Q).card≤1) :
    (E.filter (fun e => (e∩P).card=2 ∧ e∩P⊆L)).card≤L.card.choose 2 := by
  classical
  let X := E.filter (fun e => (e∩P).card=2 ∧ e∩P⊆L)
  have hsub : X.image (fun e => e∩P)⊆L.powersetCard 2 := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heE,hec,hes⟩ := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨hes,hec⟩
  have hinj : Set.InjOn (fun e : Finset V => e∩P) ↑X := by
    intro e he f hf hef
    change e∩P=f∩P at hef
    obtain ⟨heE,hec,hes⟩ := Finset.mem_filter.mp he
    obtain ⟨hfE,hfc,hfs⟩ := Finset.mem_filter.mp hf
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(e∩P).card by omega)
    have hxL := hes hx
    have hxe := (Finset.mem_inter.mp hx).1
    have hxP := (Finset.mem_inter.mp hx).2
    have hxf : x∈f := (Finset.mem_inter.mp (hef ▸ hx)).1
    have hse : e\P⊆shadowNeighbors E x∩Q := by
      intro z hz
      obtain ⟨hze,hzP⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_inter.mpr ⟨shadow_of_edge E e heE x z hxe hze
        (fun he => hzP (he.symm ▸ hxP)),?_⟩
      rw [hQ]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hzP⟩
    have hsf : f\P⊆shadowNeighbors E x∩Q := by
      intro z hz
      obtain ⟨hzf,hzP⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_inter.mpr ⟨shadow_of_edge E f hfE x z hxf hzf
        (fun he => hzP (he.symm ▸ hxP)),?_⟩
      rw [hQ]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hzP⟩
    have hce : (e\P).card=1 := by
      have h := Finset.card_sdiff_add_card_inter e P
      rw [hu e heE] at h
      omega
    have hcf : (f\P).card=1 := by
      have h := Finset.card_sdiff_add_card_inter f P
      rw [hu f hfE] at h
      omega
    have heq : e\P=shadowNeighbors E x∩Q := Finset.eq_of_subset_of_card_le hse (by rw [hce]; exact hL x hxL)
    have hfq : f\P=shadowNeighbors E x∩Q := Finset.eq_of_subset_of_card_le hsf (by rw [hcf]; exact hL x hxL)
    have h' : e\P=f\P := heq.trans hfq.symm
    ext z
    by_cases hz : z∈P
    · have hz' : z∈e∩P ↔ z∈f∩P := by rw [hef]
      simpa [hz] using hz'
    · have hz' : z∈e\P ↔ z∈f\P := by rw [h']
      simpa [hz] using hz'
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_powersetCard] at hc
  exact hc

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.strong_wide_inner_subset
#print axioms CampaignII.Berge.NineEight.oneCount_shadow_bound
#print axioms CampaignII.Berge.NineEight.oneCount_wide_bound
#print axioms CampaignII.Berge.NineEight.paired_crossings_bound
