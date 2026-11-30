import CampaignII.BergeArbitraryOrderReduction

/-! The first arbitrary-order defect band. The degree-nine/low-degree
budget improves the residual bound sufficiently to classify D ≤ 10
without any finite hypergraph search. -/
namespace CampaignII.Berge
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem arbitrary_small_defect_residual_card (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hd : totalDefect E ≤ 10) :
    (boundedDefectResidual E).card ≤ 6 := by
  classical
  let Z := boundedDefectResidual E
  let W := Z.filter (fun v => degree E v ≤ 8)
  let L := Z.filter (fun v => degree E v ≤ 7)
  let Y := Z.filter (fun v => degree E v = 9)
  have hbound := arbitrary_residual_defect_bound E hs
  have hzero : (crossingHighVertices E).card = 0 := by omega
  have hnine : ∀ v ∈ Z, degree E v ≤ 9 := by
    intro v hv
    have hle := degree_le_ten E hs.1 hs.2.1 v
    by_contra h
    have h10 : degree E v = 10 := by omega
    have hmem : v ∈ crossingHighVertices E := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h10⟩,(Finset.mem_sdiff.mp hv).2⟩
    rw [Finset.card_eq_zero.mp hzero] at hmem
    exact Finset.not_mem_empty _ hmem
  have hYeq : Y = Z \ W := by
    ext v
    by_cases hv : v ∈ Z
    · have hh := hnine v hv
      simp only [Y,W,Finset.mem_filter,Finset.mem_sdiff,hv,true_and]
      omega
    · simp [Y,W,hv]
  have hysum : Y.card + W.card = Z.card := by
    rw [hYeq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hLW : L.card ≤ W.card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
  have hbudget := residual_degree_budget E hs.1 hs.2.1 Z hnine
  change Z.card+W.card+L.card+_ ≤ totalDefect E at hbudget
  have hy : Y.card ≤ 4*L.card := residual_nine_le_four_low E hs Z
    (arbitrary_residual_isolated E hs)
  change Z.card ≤ 6
  omega

theorem arbitrary_small_defect_zero_or_ten (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hd : totalDefect E ≤ 10) :
    totalDefect E = 0 ∨ totalDefect E = 10 := by
  classical
  let Z := boundedDefectResidual E
  let G := isolatedRestriction E Z
  have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
  have hz : Z.card ≤ 6 := arbitrary_small_defect_residual_card E hs hd
  have hGc : (Finset.univ : Finset ↥Z).card ≤ 6 := by
    simpa only [Finset.card_univ,Fintype.card_coe] using hz
  have hsub := isolated_six_complete G hg (Finset.univ : Finset ↥Z) hGc
    (fun _ _ _ _ => Finset.subset_univ _)
  have heq : G = (Finset.univ : Finset ↥Z).powersetCard 3 := by
    apply Finset.Subset.antisymm
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hg.1 e he⟩
    · exact hsub
  have hG := totalDefect_add_edges G hg.1 hg.2.1
  have hdeq : totalDefect G = totalDefect E := arbitrary_residual_defect_eq E hs
  rw [hdeq,heq,Finset.card_powersetCard,Finset.card_univ,Fintype.card_coe] at hG
  have hcases : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 ∨
      Z.card = 4 ∨ Z.card = 5 ∨ Z.card = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] at hG <;>
    norm_num [Nat.choose] at hG <;> omega

/-- All attainable sizes with degree defect at most ten are either
complete six-blocks, or complete six-blocks plus a single vertex. -/
theorem arbitrary_first_defect_band (n m D : ℕ) (hD : D+3*m=10*n)
    (hd : D ≤ 10) : ArbitraryRealized n m ↔
      ∃ c : ℕ, (n=6*c ∨ n=6*c+1) ∧ m=20*c := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    have hsum := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin] at hsum
    have he : totalDefect E = D := by omega
    have hband := arbitrary_small_defect_zero_or_ten E hs (he.symm ▸ hd)
    rw [he] at hband
    obtain ⟨c,hc⟩ := arbitrary_isolated_high_multiple_six E hs
    have hr := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (isolatedHighVertices E))
    change (boundedDefectResidual E).card+(isolatedHighVertices E).card=Finset.univ.card at hr
    rw [hc,Finset.card_univ,Fintype.card_fin] at hr
    have hz := arbitrary_small_defect_residual_card E hs (he.symm ▸ hd)
    -- The defect determines the residual count, including the possible
    -- zero-defect complete six-block (which may simply be padded).
    rcases hband with h | h
    ·
      -- Use the stronger literal residual classification rather than
      -- congruence modulo three alone.
      have hsmall := arbitrary_residual_defect_bound E hs
      rw [he,h] at hsmall
      exact ⟨c,Or.inl (by omega),by omega⟩
    · let Z := boundedDefectResidual E
      let G := isolatedRestriction E Z
      have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
      have hGc : (Finset.univ : Finset ↥Z).card ≤ 6 := by
        simpa only [Finset.card_univ,Fintype.card_coe] using hz
      have hsub := isolated_six_complete G hg (Finset.univ : Finset ↥Z) hGc
        (fun _ _ _ _ => Finset.subset_univ _)
      have heq : G = (Finset.univ : Finset ↥Z).powersetCard 3 := by
        apply Finset.Subset.antisymm
        · intro e hx
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hg.1 e hx⟩
        · exact hsub
      have hG := totalDefect_add_edges G hg.1 hg.2.1
      have hdeq : totalDefect G = totalDefect E := arbitrary_residual_defect_eq E hs
      rw [hdeq,he,h,heq,Finset.card_powersetCard,Finset.card_univ,Fintype.card_coe] at hG
      have hc1 : Z.card = 1 := by
        change Z.card ≤ 6 at hz
        have hcases : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 ∨
            Z.card = 4 ∨ Z.card = 5 ∨ Z.card = 6 := by omega
        rcases hcases with hh | hh | hh | hh | hh | hh | hh <;> rw [hh] at hG <;>
          norm_num [Nat.choose] at hG <;> omega
      change Z.card+6*c=n at hr
      exact ⟨c,Or.inr (by omega),by omega⟩
  · rintro ⟨c,hn,hm⟩
    have hbase (r : ℕ) (hr : r ≤ 1) : ArbitraryRealized r 0 := by
      refine ⟨∅,⟨by simp [ThreeUniform],by simp [HasBergeSixStar,StarWitness.Valid],?_⟩,rfl⟩
      intro e he _
      have hc := Finset.card_le_univ e
      rw [he,Fintype.card_fin] at hc
      omega
    rcases hn with hn | hn
    · have hh := arbitrary_realized_pad_six (hbase 0 (by omega)) c
      simpa [hn,hm] using hh
    · have hh := arbitrary_realized_pad_six (hbase 1 (by omega)) c
      simpa [hn,hm,Nat.add_comm] using hh

end CampaignII.Berge

#print axioms CampaignII.Berge.arbitrary_small_defect_residual_card
#print axioms CampaignII.Berge.arbitrary_small_defect_zero_or_ten
#print axioms CampaignII.Berge.arbitrary_first_defect_band
