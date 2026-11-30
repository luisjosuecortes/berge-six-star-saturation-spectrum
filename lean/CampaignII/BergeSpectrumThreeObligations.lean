import CampaignII.BergeSpectrumFourObligations
import CampaignII.BergeTenAnalyticExclusion

/-! The analytic order-ten defect bound removes a fourth finite obligation.
The remaining literal finite statements are precisely (8,19), (9,20),
and (9,22). -/
namespace CampaignII.Berge

theorem spectrum_ten_twentyfive_impossible : ¬ ArbitraryRealized 10 25 := by
  rintro ⟨E,hs,hm⟩
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [Fintype.card_fin,hm] at hsum
  exact TenAnalytic.impossible E hs (by simp) (by omega)

def SpectrumThreeObligations : Prop :=
  ¬ ArbitraryRealized 8 19 ∧ ¬ ArbitraryRealized 9 20 ∧
  ¬ ArbitraryRealized 9 22

theorem arbitrary_spectrum_from_three_obstructions
    (hex : SpectrumThreeObligations) (n m D : ℕ)
    (hD : D+3*m=10*n) : ArbitraryRealized n m ↔ SpectrumFormula n m D := by
  obtain ⟨h8,h920,h922⟩ := hex
  exact arbitrary_spectrum_from_four_obstructions
    ⟨h8,h920,h922,spectrum_ten_twentyfive_impossible⟩ n m D hD

theorem spectrum_global_iff_three_obstructions :
    (∀ n m D : ℕ, D+3*m=10*n →
      (ArbitraryRealized n m ↔ SpectrumFormula n m D)) ↔
    SpectrumThreeObligations := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hr
      exact (show ¬ SpectrumFormula 8 19 23 by decide) ((h 8 19 23 (by decide)).mp hr)
    · intro hr
      exact (show ¬ SpectrumFormula 9 20 30 by decide) ((h 9 20 30 (by decide)).mp hr)
    · intro hr
      exact (show ¬ SpectrumFormula 9 22 24 by decide) ((h 9 22 24 (by decide)).mp hr)
  · intro h n m D hD
    exact arbitrary_spectrum_from_three_obstructions h n m D hD

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_ten_twentyfive_impossible
#print axioms CampaignII.Berge.arbitrary_spectrum_from_three_obstructions
#print axioms CampaignII.Berge.spectrum_global_iff_three_obstructions
#check CampaignII.Berge.spectrum_global_iff_three_obstructions
