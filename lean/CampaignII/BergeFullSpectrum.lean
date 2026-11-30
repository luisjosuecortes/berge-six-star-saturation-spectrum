import CampaignII.BergeSpectrumEightExclusion
import CampaignII.BergeSpectrumNineTwentyExclusion

/-! Unconditional exact arbitrary-order saturation spectrum of simple
3-uniform Berge-K_{1,6}-saturated hypergraphs. The statement concerns
literal finite hypergraphs, including the empty vertex set. -/
namespace CampaignII.Berge

/-- The two remaining local exclusions have been discharged by the
imported literal proofs. -/
theorem spectrum_two_obligations_proved : SpectrumTwoObligations :=
  ⟨spectrum_eight_nineteen_impossible,spectrum_nine_twenty_impossible⟩

/-- Exact global spectrum in the degree-defect parametrization. -/
theorem arbitrary_order_exact_spectrum (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔ SpectrumFormula n m D :=
  arbitrary_spectrum_from_two_obstructions spectrum_two_obligations_proved n m D hD

/-- Exact global spectrum with no auxiliary parameter or hypothesis:
the upper degree bound and the explicit arithmetic formula determine
realizability for every pair of natural numbers (n,m). -/
theorem arbitrary_realized_iff_exact_spectrum (n m : ℕ) :
    ArbitraryRealized n m ↔
      3*m≤10*n ∧ SpectrumFormula n m (10*n-3*m) := by
  constructor
  · intro h
    obtain ⟨E,hs,hm⟩ := h
    have hsum := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin,hm] at hsum
    have hle : 3*m≤10*n := by omega
    have hd : (10*n-3*m)+3*m=10*n := by omega
    exact ⟨hle,(arbitrary_order_exact_spectrum n m _ hd).mp ⟨E,hs,hm⟩⟩
  · rintro ⟨hle,hf⟩
    have hd : (10*n-3*m)+3*m=10*n := by omega
    exact (arbitrary_order_exact_spectrum n m _ hd).mpr hf

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_two_obligations_proved
#print axioms CampaignII.Berge.arbitrary_order_exact_spectrum
#print axioms CampaignII.Berge.arbitrary_realized_iff_exact_spectrum
#check CampaignII.Berge.arbitrary_realized_iff_exact_spectrum
