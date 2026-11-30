import CampaignII.BergeGlobalSpectrumReduction
import CampaignII.BergeSpectrumResidualDescent

namespace CampaignII.Berge
set_option maxHeartbeats 400000

/-- The only local nonexistence statements not discharged in this theorem.
No external computation is accepted as a kernel proof. -/
def SpectrumFiveObligations : Prop :=
  ¬ ArbitraryRealized 8 19 ∧ ¬ ArbitraryRealized 9 20 ∧
  ¬ ArbitraryRealized 9 22 ∧ ¬ ArbitraryRealized 10 25 ∧
  ¬ ArbitraryRealized 15 40

/-- A global spectrum formula, conditional on precisely five finite
literal non-realizability statements. -/
theorem arbitrary_spectrum_from_five_obstructions
    (hex : SpectrumFiveObligations) (n m D : ℕ)
    (hD : D+3*m=10*n) : ArbitraryRealized n m ↔ SpectrumFormula n m D := by
  apply arbitrary_spectrum_from_obstructions _ n m D hD
  intro n0 m0 hp h
  obtain ⟨h8,h920,h922,h10,h15⟩ := hex
  rcases hp with hlow|hhigh
  · exact spectrum_low_exception_impossible n0 m0 hlow h
  unfold SpectrumHighObligation at hhigh
  rcases hhigh with hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase
  · obtain ⟨rfl,rfl⟩ := hcase
    exact h8 h
  · rcases spectrum_fourteen_fifteen_descent n0 m0 (Or.inl hcase) h with hh|hh
    · exact h8 hh
    · exact h922 hh
  · obtain ⟨rfl,hm⟩ := hcase
    rcases hm with rfl|rfl|rfl
    · exact h920 h
    · exact h922 h
    · exact spectrum_small_next_impossible 9 23 (by decide) h
  · obtain ⟨hn,hm⟩ := hcase
    rcases hm with hm|hm|hm
    · subst n0; subst m0
      exact h15 h
    · rcases spectrum_fourteen_fifteen_descent n0 m0 (Or.inr ⟨hn,Or.inl hm⟩) h with hh|hh
      · exact h8 hh
      · exact h922 hh
    · rcases spectrum_fourteen_fifteen_descent n0 m0 (Or.inr ⟨hn,Or.inr hm⟩) h with hh|hh
      · exact h8 hh
      · exact h922 hh
  · rcases spectrum_sixteen_twentyone_descent n0 m0 (Or.inr hcase) h with hh|hh|hh
    · exact h10 hh
    · exact h920 hh
    · exact h15 hh
  · obtain ⟨rfl,hm⟩ := hcase
    rcases hm with rfl|rfl
    · exact h10 h
    · exact spectrum_small_next_impossible 10 26 (by decide) h
  · rcases spectrum_sixteen_twentyone_descent n0 m0 (Or.inl hcase) h with hh|hh|hh
    · exact h10 hh
    · exact h920 hh
    · exact h15 hh
  · obtain ⟨rfl,rfl⟩ := hcase
    exact spectrum_small_next_impossible 11 29 (by decide) h

/-- Any actual failure of the proposed global classification yields an
actual realization of one of these five precise pairs. -/
theorem spectrum_counterexample_implies_five_failure (n m D : ℕ)
    (hD : D+3*m=10*n) (h : ArbitraryRealized n m) (hf : ¬SpectrumFormula n m D) :
    ¬SpectrumFiveObligations := by
  intro he
  exact hf ((arbitrary_spectrum_from_five_obstructions he n m D hD).mp h)

end CampaignII.Berge
#print axioms CampaignII.Berge.arbitrary_spectrum_from_five_obstructions
#print axioms CampaignII.Berge.spectrum_counterexample_implies_five_failure
#check CampaignII.Berge.arbitrary_spectrum_from_five_obstructions
