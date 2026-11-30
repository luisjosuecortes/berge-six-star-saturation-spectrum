import CampaignII.BergeEightConclusion
import CampaignII.BergePositiveSpectrum

/-! Exact saturation spectrum at orders divisible by six. -/
namespace CampaignII.Berge.Positive

theorem spectrum_necessary {V : Type*} [Fintype V] [DecidableEq V]
    (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) :
    (10*q-4 ≤ E.card ∧ E.card ≤ 20*q-9) ∨
      E.card = 20*q-7 ∨ E.card = 20*q := by
  have hlo := six_divisible_lower E hs q hn
  have hhi := six_divisible_upper E hs.1 hs.2.1 q hn
  have h8 := deficit_eight_impossible E hs q hn
  by_cases ht : 20*q-6 ≤ E.card
  · exact Or.inr (Or.inr (first_six_deficits_zero E hs q hn ht))
  · omega

/-- Both directions use literal saturated finite hypergraphs, not degree
sequences or a relaxed numerical feasibility predicate. -/
theorem exact_spectrum {q m : ℕ} (hq : 5 ≤ q) :
    Realized q m ↔ (10*q-4 ≤ m ∧ m ≤ 20*q-9) ∨
      m = 20*q-7 ∨ m = 20*q := by
  constructor
  · rintro ⟨E, hs, rfl⟩
    exact spectrum_necessary E hs q (Fintype.card_fin _)
  · exact positive_spectrum hq

#print axioms spectrum_necessary
#print axioms exact_spectrum
end CampaignII.Berge.Positive
