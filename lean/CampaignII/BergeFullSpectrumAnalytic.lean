import CampaignII.BergeSpectrumNineTwentyExclusion
import CampaignII.BergeEightAnalyticComplete
import CampaignII.BergeEightAnalyticHigh

/-! Exact arbitrary-order Berge-six-star saturation spectrum.
All necessary exclusions in this second proof follow from structural
and incidence-counting arguments. The positive direction still uses
the explicit checked constructions and finite arithmetic tables. No
SAT or exhaustive hypergraph nonexistence certificate is needed. -/
namespace CampaignII.Berge

theorem spectrum_eight_nineteen_impossible_analytic : ¬ ArbitraryRealized 8 19 := by
  rintro ⟨E,hs,hm⟩
  have ht : LocalObstruction.SmallTarget E := Or.inl ⟨by simp,hm⟩
  have h9 := LocalObstruction.small_target_degree_le_nine E hs ht
  have h8 := NineAnalytic.eight_degree_nine_impossible E hs (by simp) (by omega) h9
  exact EightAnalytic.maxeight_impossible E hs (by simp) (by omega) h8

theorem spectrum_two_obligations_proved_analytic : SpectrumTwoObligations :=
  ⟨spectrum_eight_nineteen_impossible_analytic,spectrum_nine_twenty_impossible⟩

theorem arbitrary_order_exact_spectrum_analytic (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔ SpectrumFormula n m D :=
  arbitrary_spectrum_from_two_obstructions spectrum_two_obligations_proved_analytic n m D hD

theorem arbitrary_realized_iff_exact_spectrum_analytic (n m : ℕ) :
    ArbitraryRealized n m ↔
      3*m≤10*n ∧ SpectrumFormula n m (10*n-3*m) := by
  constructor
  · rintro ⟨E,hs,hm⟩
    have hsum := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin,hm] at hsum
    have hle : 3*m≤10*n := by omega
    have hd : (10*n-3*m)+3*m=10*n := by omega
    exact ⟨hle,(arbitrary_order_exact_spectrum_analytic n m _ hd).mp ⟨E,hs,hm⟩⟩
  · rintro ⟨hle,hf⟩
    have hd : (10*n-3*m)+3*m=10*n := by omega
    exact (arbitrary_order_exact_spectrum_analytic n m _ hd).mpr hf

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_eight_nineteen_impossible_analytic
#print axioms CampaignII.Berge.spectrum_two_obligations_proved_analytic
#print axioms CampaignII.Berge.arbitrary_order_exact_spectrum_analytic
#print axioms CampaignII.Berge.arbitrary_realized_iff_exact_spectrum_analytic
#check CampaignII.Berge.arbitrary_realized_iff_exact_spectrum_analytic
