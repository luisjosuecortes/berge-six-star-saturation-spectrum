import CampaignII.BergeSpectrumFiveObligations
import CampaignII.BergeFifteenIrregularNine
import CampaignII.BergeFifteenCrossingExclusion
import CampaignII.BergeFifteenIrregularReduction

/-! The order-fifteen obstruction descends to order nine. The maximum-degree
nine and crossing degree-ten branches have literal analytic proofs. -/
namespace CampaignII.Berge
open Finset Padding
set_option maxHeartbeats 400000

theorem fifteen_defect_thirty_impossible_maxnine {V : Type*}
    [DecidableEq V] [Fintype V] (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=15)
    (hD : totalDefect E≤30) (hmax : ∀ v, degree E v≤9) : False :=
  fifteen_maxeight_impossible E hs hn hD (fifteen_defect_thirty_no_nine E hs hn hD hmax)

/-- An actual realization of (15,40) must contain an isolated complete
six-block. Removing all such blocks leaves a realization of (9,20).
No numerical-only assertion of nonexistence is used. -/
theorem spectrum_fifteen_forty_descent (h : ArbitraryRealized 15 40) :
    ArbitraryRealized 9 20 := by
  classical
  obtain ⟨E,hs,hm⟩ := h
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [Fintype.card_fin,hm] at hsum
  have hD : totalDefect E=30 := by omega
  by_cases hi : (isolatedHighVertices E).Nonempty
  · let Z := boundedDefectResidual E
    let G := isolatedRestriction E Z
    have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
    obtain ⟨c,hc⟩ := arbitrary_isolated_high_multiple_six E hs
    have hpos := Finset.card_pos.mpr hi
    have hcpos : 0<c := by omega
    have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (isolatedHighVertices E))
    change Z.card+(isolatedHighVertices E).card=Finset.univ.card at hn
    rw [hc,Finset.card_univ,Fintype.card_fin] at hn
    have hG := totalDefect_add_edges G hg.1 hg.2.1
    rw [Fintype.card_coe] at hG
    have hdG := arbitrary_residual_defect_eq E hs
    change totalDefect G=totalDefect E at hdG
    rw [hdG,hD] at hG
    have hbig : 7≤Z.card := by
      by_contra hh
      have hcount := tiny_saturated_edge_count G hg (by rw [Fintype.card_coe]; omega)
      rw [Fintype.card_coe] at hcount
      have hc3 : Z.card=3 := by omega
      rw [hc3] at hcount hG
      norm_num [Nat.choose] at hcount
      omega
    have hZ : Z.card=9 := by omega
    have hmG : G.card=20 := by omega
    let f : ↥Z ≃ Fin 9 := Finset.equivFinOfCardEq hZ
    exact ⟨mapGraph f.toEmbedding G,mapGraph_equiv_saturated f G hg,by rw [mapGraph_card,hmG]⟩
  · have hI : isolatedHighVertices E=∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    have hn : (boundedDefectResidual E).card=15 := by
      simp [boundedDefectResidual,hI]
    have hcross := residual_fifteen_no_crossing_defect_thirty E hs hn (by omega)
    unfold crossingHighVertices at hcross
    rw [hI,Finset.sdiff_empty] at hcross
    have hmax (v : Fin 15) : degree E v≤9 := by
      have hle := degree_le_ten E hs.1 hs.2.1 v
      by_contra hh
      have hv : v∈highVertices E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      rw [hcross] at hv
      exact Finset.not_mem_empty _ hv
    exact False.elim (fifteen_defect_thirty_impossible_maxnine E hs (by simp) (by omega) hmax)

/-- The remaining four literal finite exclusions. -/
def SpectrumFourObligations : Prop :=
  ¬ ArbitraryRealized 8 19 ∧ ¬ ArbitraryRealized 9 20 ∧
  ¬ ArbitraryRealized 9 22 ∧ ¬ ArbitraryRealized 10 25

theorem arbitrary_spectrum_from_four_obstructions
    (hex : SpectrumFourObligations) (n m D : ℕ)
    (hD : D+3*m=10*n) : ArbitraryRealized n m ↔ SpectrumFormula n m D := by
  obtain ⟨h8,h920,h922,h10⟩ := hex
  exact arbitrary_spectrum_from_five_obstructions
    ⟨h8,h920,h922,h10,fun h => h920 (spectrum_fifteen_forty_descent h)⟩ n m D hD

theorem spectrum_global_iff_four_obstructions :
    (∀ n m D : ℕ, D+3*m=10*n →
      (ArbitraryRealized n m ↔ SpectrumFormula n m D)) ↔
    SpectrumFourObligations := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr
      exact (show ¬ SpectrumFormula 8 19 23 by decide) ((h 8 19 23 (by decide)).mp hr)
    · intro hr
      exact (show ¬ SpectrumFormula 9 20 30 by decide) ((h 9 20 30 (by decide)).mp hr)
    · intro hr
      exact (show ¬ SpectrumFormula 9 22 24 by decide) ((h 9 22 24 (by decide)).mp hr)
    · intro hr
      exact (show ¬ SpectrumFormula 10 25 25 by decide) ((h 10 25 25 (by decide)).mp hr)
  · intro h n m D hD
    exact arbitrary_spectrum_from_four_obstructions h n m D hD

end CampaignII.Berge
#print axioms CampaignII.Berge.fifteen_defect_thirty_impossible_maxnine
#print axioms CampaignII.Berge.spectrum_fifteen_forty_descent
#print axioms CampaignII.Berge.arbitrary_spectrum_from_four_obstructions
#print axioms CampaignII.Berge.spectrum_global_iff_four_obstructions
#check CampaignII.Berge.spectrum_global_iff_four_obstructions
