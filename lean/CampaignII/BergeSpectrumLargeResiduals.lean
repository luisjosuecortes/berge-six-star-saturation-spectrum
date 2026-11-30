import CampaignII.BergeNextDefectExclusions

namespace CampaignII.Berge
open Finset
set_option maxHeartbeats 400000
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Under the near-dense budget a large collection of degree-nine vertices
forces three disjoint regular six-blocks. -/
theorem three_regular_blocks_of_many_nines (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hmax : ∀ v, degree E v≤9)
    (hbudget : totalDefect E≤Fintype.card V+9)
    (hy : 8 < (LowDefect.nine E).card) :
    18≤Fintype.card V ∧ 6≤(LowDefect.low E).card := by
  classical
  have get9 (S : Finset V) (hc : S.card≤8) : ∃ v, degree E v=9 ∧ v∉S := by
    by_contra h
    have hsub : LowDefect.nine E ⊆ S := by
      intro v hv
      by_contra hvS
      exact h ⟨v,(Finset.mem_filter.mp hv).2,hvS⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v,hv,_⟩ := get9 ∅ (by simp)
  have hmin := near_dense_wide_strong E hs hmax hbudget v hv
  obtain ⟨C,P,hvC,hA⟩ := degree_nine_regular_block_strong_wide E hs hmin hmax v hv
  obtain ⟨w,hw,hwC⟩ := get9 C (by rw [hA.core_card]; decide)
  obtain ⟨D,Q,hwD,hB⟩ := degree_nine_regular_block_strong_wide E hs hmin hmax w hw
  have hwA : w∉C∪P := by
    intro h
    rcases Finset.mem_union.mp h with hc|hp
    · exact hwC hc
    · have := hA.port_low E C P w hp
      omega
  have hAB : Disjoint (C∪P) (D∪Q) := by
    rcases hA.disjoint_or_eq E C P D Q hB with h|h
    · exact h
    · exact False.elim (hwA (h ▸ (Finset.mem_union_left Q hwD)))
  have hCD : (C∪D).card≤8 := by
    have h := Finset.card_union_le C D
    rw [hA.core_card,hB.core_card] at h
    omega
  obtain ⟨z,hz,hzCD⟩ := get9 (C∪D) hCD
  obtain ⟨F,R,hzF,hG⟩ := degree_nine_regular_block_strong_wide E hs hmin hmax z hz
  have hzA : z∉C∪P := by
    intro h
    rcases Finset.mem_union.mp h with hc|hp
    · exact hzCD (Finset.mem_union_left D hc)
    · have := hA.port_low E C P z hp
      omega
  have hzB : z∉D∪Q := by
    intro h
    rcases Finset.mem_union.mp h with hc|hp
    · exact hzCD (Finset.mem_union_right C hc)
    · have := hB.port_low E D Q z hp
      omega
  have hAG : Disjoint (C∪P) (F∪R) := by
    rcases hA.disjoint_or_eq E C P F R hG with h|h
    · exact h
    · exact False.elim (hzA (h ▸ (Finset.mem_union_left R hzF)))
  have hBG : Disjoint (D∪Q) (F∪R) := by
    rcases hB.disjoint_or_eq E D Q F R hG with h|h
    · exact h
    · exact False.elim (hzB (h ▸ (Finset.mem_union_left R hzF)))
  have hAll := Finset.card_le_univ ((C∪P)∪(D∪Q)∪(F∪R))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAG,hBG⟩),
    Finset.card_union_of_disjoint hAB,hA.block_card_six E C P,hB.block_card_six E D Q,hG.block_card_six E F R] at hAll
  have hpq : Disjoint P Q := hAB.mono (Finset.subset_union_right) (Finset.subset_union_right)
  have hpr : Disjoint P R := hAG.mono (Finset.subset_union_right) (Finset.subset_union_right)
  have hqr : Disjoint Q R := hBG.mono (Finset.subset_union_right) (Finset.subset_union_right)
  have hsub : P∪Q∪R ⊆ LowDefect.low E := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with hpq|hr
    · rcases Finset.mem_union.mp hpq with hp|hq
      · exact hA.port_low E C P x hp
      · exact hB.port_low E D Q x hq
    · exact hG.port_low E F R x hr
  have hL := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpr,hqr⟩),
    Finset.card_union_of_disjoint hpq,hA.ports_card,hB.ports_card,hG.ports_card] at hL
  exact ⟨by omega,by omega⟩

/-- The two large, near-dense stripped residuals are impossible. -/
theorem sixteen_twentyone_near_dense_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hmax : ∀ v, degree E v≤9)
    (hn : Fintype.card V=16 ∨ Fintype.card V=21)
    (hD : totalDefect E≤Fintype.card V+9) : False := by
  have h1 := LowDefect.nine_belowEight_sum E hmax
  have h2 := LowDefect.threshold_budget E hmax
  have h3 := LowDefect.weighted_nine_low E hs
  have h4 := Finset.card_le_card (LowDefect.low_subset_belowEight E)
  have hy : 8 < (LowDefect.nine E).card := by omega
  have h := three_regular_blocks_of_many_nines E hs hmax hD hy
  omega

end CampaignII.Berge
#print axioms CampaignII.Berge.three_regular_blocks_of_many_nines
#print axioms CampaignII.Berge.sixteen_twentyone_near_dense_impossible
