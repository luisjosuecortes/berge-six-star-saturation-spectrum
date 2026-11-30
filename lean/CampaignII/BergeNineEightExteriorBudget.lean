import CampaignII.BergeNineEightCrossingBudget

namespace CampaignII.Berge
open Finset
open scoped BigOperators
namespace NineEight
open NineAnalytic
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Charge crossings to full crossing counts, exceptional one-P
crossings, or pairs of narrow ports. The latter are injectively
identified by the two internal endpoints. -/
theorem exterior_budget (E : Hypergraph V) (hu : ThreeUniform E)
    (P Q A B L : Finset V) (hQ : Q=univ \ P) (hq : Q.card=3)
    (hL : ∀ x∈L,(shadowNeighbors E x∩Q).card≤1)
    (hcover : ∀ e∈E, ¬e⊆P → ¬e⊆Q →
      (∃ x∈A,x∈e) ∨ (∃ x∈B,x∈e ∧ e.erase x⊆Q) ∨
        ((e∩P).card=2 ∧ e∩P⊆L)) :
    (∑ x∈Q,degree E x)≤3+2*(∑ x∈A,crossingCount E P x)+
      2*(∑ x∈B,oneCount E Q x)+L.card.choose 2 := by
  classical
  let F := E.filter (fun e => e⊆Q)
  let X := A.biUnion (fun x => (incident E x).filter (fun e => ¬e⊆P))
  let Y := B.biUnion (fun x => (incident E x).filter (fun e => e.erase x⊆Q))
  let Z := E.filter (fun e => (e∩P).card=2 ∧ e∩P⊆L)
  have hFc : F.card≤1 := by
    have hsub : F⊆Q.powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,hu e (Finset.mem_filter.mp he).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,hq] at hc
    exact hc
  have hXc : X.card≤∑ x∈A,crossingCount E P x := Finset.card_biUnion_le
  have hYc : Y.card≤∑ x∈B,oneCount E Q x := Finset.card_biUnion_le
  have hZc : Z.card≤L.card.choose 2 := paired_crossings_bound E hu P Q L hQ hL
  have hterm (e : Finset V) (he : e∈E) :
      (e∩Q).card≤(if e∈F then 3 else 0)+(if e∈X then 2 else 0)+
        (if e∈Y then 2 else 0)+(if e∈Z then 1 else 0) := by
    by_cases heQ : e⊆Q
    · have heF : e∈F := Finset.mem_filter.mpr ⟨he,heQ⟩
      rw [if_pos heF]
      have hc := Finset.card_le_card (Finset.inter_subset_left : e∩Q⊆e)
      rw [hu e he] at hc
      omega
    · by_cases heP : e⊆P
      · have hz : e∩Q=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨hxe,hxQ⟩ := Finset.mem_inter.mp hx
          rw [hQ] at hxQ
          exact (Finset.mem_sdiff.mp hxQ).2 (heP hxe)
        simp [hz]
      · have hc : (e∩Q).card<e.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left,fun hh => heQ (hh ▸ Finset.inter_subset_right)⟩)
        rw [hu e he] at hc
        rcases hcover e he heP heQ with ⟨x,hx,hxe⟩|⟨x,hx,hxe,her⟩|⟨h2,hsub⟩
        · have heX : e∈X := Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨he,hxe⟩,heP⟩⟩
          rw [if_pos heX]
          omega
        · have heY : e∈Y := Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨he,hxe⟩,her⟩⟩
          rw [if_pos heY]
          omega
        · have heZ : e∈Z := Finset.mem_filter.mpr ⟨he,h2,hsub⟩
          rw [if_pos heZ]
          have hsplit : e∩Q=e \ P := by
            rw [hQ]
            ext z
            simp
          have h := Finset.card_sdiff_add_card_inter e P
          rw [hu e he,h2] at h
          rw [hsplit]
          omega
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter] at h
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
  have hx' : (E.filter fun e => e∈X)⊆X := fun e he => (Finset.mem_filter.mp he).2
  have hy' : (E.filter fun e => e∈Y)⊆Y := fun e he => (Finset.mem_filter.mp he).2
  have hz' : (E.filter fun e => e∈Z)⊆Z := fun e he => (Finset.mem_filter.mp he).2
  have hf' : (E.filter fun e => e∈F)⊆F := fun e he => (Finset.mem_filter.mp he).2
  have h1 := Finset.card_le_card hf'
  have h2 := Finset.card_le_card hx'
  have h3 := Finset.card_le_card hy'
  have h4 := Finset.card_le_card hz'
  rw [regional_degree_sum]
  omega

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.exterior_budget
