import CampaignII.BergeSpectrumThreeObligations
import CampaignII.BergeNineAnalyticHigh
import CampaignII.BergeNineTwentyTwoAnalytic
import CampaignII.BergeSmallTargetBlockReduction

/-! The order-nine, size-twenty-two obstruction is analytic. The only
remaining premises of the global classification are (8,19) and (9,20). -/
namespace CampaignII.Berge

theorem spectrum_nine_twentytwo_impossible : ¬ ArbitraryRealized 9 22 := by
  rintro ⟨E,hs,hm⟩
  have ht : LocalObstruction.SmallTarget E := Or.inr ⟨by simp,hm⟩
  have h9 := LocalObstruction.small_target_degree_le_nine E hs ht
  have h8 := NineAnalytic.degree_nine_impossible E hs (by simp) (by omega) h9
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [Fintype.card_fin,hm] at hsum
  exact NineTwentyTwo.maxeight_impossible E hs (by simp) (by omega) h8

def SpectrumTwoObligations : Prop :=
  ¬ ArbitraryRealized 8 19 ∧ ¬ ArbitraryRealized 9 20

theorem arbitrary_spectrum_from_two_obstructions
    (hex : SpectrumTwoObligations) (n m D : ℕ)
    (hD : D+3*m=10*n) : ArbitraryRealized n m ↔ SpectrumFormula n m D := by
  exact arbitrary_spectrum_from_three_obstructions
    ⟨hex.1,hex.2,spectrum_nine_twentytwo_impossible⟩ n m D hD

theorem spectrum_global_iff_two_obstructions :
    (∀ n m D : ℕ, D+3*m=10*n →
      (ArbitraryRealized n m ↔ SpectrumFormula n m D)) ↔
    SpectrumTwoObligations := by
  constructor
  · intro h
    obtain ⟨h8,h9,_⟩ := spectrum_global_iff_three_obstructions.mp h
    exact ⟨h8,h9⟩
  · intro h n m D hD
    exact arbitrary_spectrum_from_two_obstructions h n m D hD

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_nine_twentytwo_impossible
#print axioms CampaignII.Berge.arbitrary_spectrum_from_two_obstructions
#print axioms CampaignII.Berge.spectrum_global_iff_two_obstructions
#check CampaignII.Berge.spectrum_global_iff_two_obstructions
