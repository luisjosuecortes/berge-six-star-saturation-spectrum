import CampaignII.BergeNineEightExteriorBudget

namespace CampaignII.Berge
open Finset
open scoped BigOperators
namespace NineEight
open NineAnalytic
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A strong wide neighbor whose inner shadow has at least four vertices
has its whole four-core in the root's closed neighborhood. -/
theorem strong_wide_root_core (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v x : V) (hx : x∈shadowNeighbors E v) (hcd : 3≤codegree E v x)
    (hinner : (innerShadow E v x).card=codegree E v x+1)
    (h6 : 6≤degree E x) (hw : 6≤(shadowNeighbors E x).card) :
    crossingCount E (closedNeighbors E v) x≤1 ∧ codegree E v x≤3 ∧ degree E x≤7 := by
  classical
  obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,hLc,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 x h6 hw
  have hsub := strong_wide_inner_subset E v x
    (fun h => not_mem_own_shadow E v (h ▸ hx)) (by omega) S p L hd hN hLsub hlink
    ((shadow_symmetric E v x).mp hx)
  have hc := Finset.card_le_card hsub
  rw [hinner,hS] at hc
  have heq : innerShadow E v x=S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hSP : S⊆closedNeighbors E v := by
    rw [← heq]
    exact (innerShadow_subset E v x).trans Finset.inter_subset_right
  have h7 : degree E x≤7 := by
    by_contra hh
    have he := high_degree_shadow_five E hs.1 hs.2.1 x (by omega)
    omega
  exact ⟨strong_wide_crossing_bound E (closedNeighbors E v) x (Finset.mem_insert_of_mem hx)
    S p L hSP hLsub hlink,by omega,h7⟩

/-- Full crossing charges cost at most one additional unit for a
codegree-three neighbor and zero for a codegree-four neighbor. -/
theorem charge_full_bound (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v x : V) (hx : x∈shadowNeighbors E v) (hcd : 3≤codegree E v x)
    (hinner : (innerShadow E v x).card=codegree E v x+1)
    (ha : degree E x≤5 ∨ 6≤(shadowNeighbors E x).card) :
    degree E x+2*crossingCount E (closedNeighbors E v) x
      ≤ 8+(if codegree E v x=3 then 1 else 0) := by
  by_cases h5 : degree E x≤5
  · have h := cross_add_codegree E v x
    split <;> omega
  · have hw : 6≤(shadowNeighbors E x).card := ha.resolve_left h5
    obtain ⟨hc,h3,h7⟩ := strong_wide_root_core E hs v x hx hcd hinner (by omega) hw
    rw [if_pos (by omega : codegree E v x=3)]
    omega

/-- A codegree-two neighbor has at least three internal shadow
neighbors. Only crossings with two exterior vertices are charged to it. -/
theorem charge_special_bound (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v x : V) (hx : x∈shadowNeighbors E v) (hcd : codegree E v x=2)
    (hinner : (innerShadow E v x).card=codegree E v x+1)
    (hmax : degree E x≤8) :
    degree E x+2*oneCount E (univ \ closedNeighbors E v) x≤11 := by
  classical
  let P := closedNeighbors E v
  let Q := univ \ P
  have hPQ : Disjoint P Q := Finset.disjoint_sdiff
  have hinner3 : (innerShadow E v x).card=3 := by omega
  have hIP : innerShadow E v x⊆P := (innerShadow_subset E v x).trans Finset.inter_subset_right
  by_cases h5 : degree E x≤5
  · have h := cross_add_codegree E v x
    have ho := oneCount_le_crossing E hs.1 P Q hPQ x
    change crossingCount E P x+codegree E v x≤degree E x at h
    change degree E x+2*oneCount E Q x≤11
    omega
  · by_cases hw : 6≤(shadowNeighbors E x).card
    · obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,hLc,hlink⟩ :=
        wide_link_six_seven E hs.1 hs.2.1 x (by omega) hw
      have hsub := strong_wide_inner_subset E v x
        (fun h => not_mem_own_shadow E v (h ▸ hx)) (by omega) S p L hd hN hLsub hlink
        ((shadow_symmetric E v x).mp hx)
      have hdis : Disjoint (innerShadow E v x) (S∩Q) :=
        hPQ.mono hIP Finset.inter_subset_right
      have hc := Finset.card_le_card (Finset.union_subset hsub Finset.inter_subset_left :
        innerShadow E v x∪(S∩Q)⊆S)
      rw [Finset.card_union_of_disjoint hdis,hinner3,hS] at hc
      have ho := oneCount_wide_bound E Q x S p L (by omega) hLsub hlink
      change degree E x+2*oneCount E Q x≤11
      omega
    · have hsub : innerShadow E v x⊆shadowNeighbors E x :=
        (innerShadow_subset E v x).trans Finset.inter_subset_left
      have hdis : Disjoint (innerShadow E v x) (shadowNeighbors E x∩Q) :=
        hPQ.mono hIP Finset.inter_subset_right
      have hc := Finset.card_le_card (Finset.union_subset hsub Finset.inter_subset_left :
        innerShadow E v x∪(shadowNeighbors E x∩Q)⊆shadowNeighbors E x)
      rw [Finset.card_union_of_disjoint hdis,hinner3] at hc
      have ho := oneCount_shadow_bound E hs.1 Q x (by omega)
      change degree E x+2*oneCount E Q x≤11
      omega

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.strong_wide_root_core
#print axioms CampaignII.Berge.NineEight.charge_full_bound
#print axioms CampaignII.Berge.NineEight.charge_special_bound
