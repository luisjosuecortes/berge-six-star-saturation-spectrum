import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueSeeds16

namespace CampaignII.Berge

/-- The gap D=43 in residue four is filled by the verified order-16 seed. -/
theorem residue4_defect43_positive (n m : ℕ) (hn : 23≤n)
    (hr : n%6=4) (hD : 43+3*m=10*n) : ArbitraryRealized n m :=
  realize_from_defect_seed dense_residue_seed_16_39.realized (by decide) hD
    (by omega) (by omega)

end CampaignII.Berge
#print axioms CampaignII.Berge.residue4_defect43_positive
