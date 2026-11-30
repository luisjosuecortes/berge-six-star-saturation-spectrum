import CampaignII.BergeBottomSeeds

/-! Uniform lower-spectrum coverage from the certified finite bases. -/
namespace CampaignII.Berge.Positive

theorem bottom_coverage_all {q b : ℕ} (hb : b < 10)
    (hq : BottomStart b ≤ q) : Realized q (10*q-4+b) :=
  bottom_of_seeds bottomSeeds sparsePadSeed hb hq

theorem bottom_coverage_eight {q b : ℕ} (hq : 4 ≤ q) (hb : b ≤ 7) :
    Realized q (10*q-4+b) := by
  apply bottom_coverage_all (by omega)
  unfold BottomStart
  split <;> omega

theorem bottom_coverage_four {q b : ℕ} (hq : 3 ≤ q) (hb : b ≤ 3) :
    Realized q (10*q-4+b) := by
  apply bottom_coverage_all (by omega)
  simpa [BottomStart, hb] using hq

theorem bulk_realized {q m : ℕ} (hq : 5 ≤ q)
    (hmin : 10*q-4 ≤ m) (hmax : m ≤ 20*q) (hd : 31 ≤ 20*q-m) :
    Realized q m := bulk_of_seeds bottomSeeds sparsePadSeed hq hmin hmax hd

#print axioms bottom_coverage_all
#print axioms bottom_coverage_eight
#print axioms bottom_coverage_four
#print axioms bulk_realized

end CampaignII.Berge.Positive
