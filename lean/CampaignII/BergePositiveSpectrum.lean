import CampaignII.BergeBottomSeeds
import CampaignII.BergeUpperSeeds

namespace CampaignII.Berge.Positive

/-- Every edge count of the proposed six-divisible spectrum occurs,
for every order 6*q with q >= 5. -/
theorem positive_spectrum {q m : ℕ} (hq : 5 ≤ q)
    (hm : (10*q-4 ≤ m ∧ m ≤ 20*q-9) ∨ m = 20*q-7 ∨ m = 20*q) :
    Realized q m :=
  positive_spectrum_of_seeds bottomSeeds sparsePadSeed upperSeeds hq hm

#print axioms positive_spectrum
end CampaignII.Berge.Positive
