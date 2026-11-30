import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueCertificate
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueSeeds8
import CampaignII.BergeDenseResidueSeeds9

namespace CampaignII.Berge
open Finset Padding BlockCertificate
set_option maxHeartbeats 3000000

private theorem arbitrary_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

private theorem r3_Dense7_15 : ArbitraryRankRealized 7 15 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_15

private theorem r3_Dense7_17 : ArbitraryRankRealized 7 17 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_17

private theorem r3_Dense8_16 : ArbitraryRankRealized 8 16 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_8_16

private theorem r3_Dense9_17 : ArbitraryRankRealized 9 17 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_9_17

private theorem r3_Dense9_18 : ArbitraryRankRealized 9 18 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_9_18

private theorem r3_Dense9_19 : ArbitraryRankRealized 9 19 3 := by
  exact arbitrary_rank_of_dense dense_residue_seed_9_19

private theorem r3_K1 : ArbitraryRankRealized 1 0 1 := by
  exact complete_small_arbitrary_rank 1 (by decide)

private theorem r3_K3 : ArbitraryRankRealized 3 1 3 := by
  exact complete_small_arbitrary_rank 3 (by decide)

private theorem r3_Min7 : ArbitraryRankRealized 7 12 0 := by
  exact arbitrary_rank_of_full residueMinPad7_full

private theorem r3_Min8 : ArbitraryRankRealized 8 14 0 := by
  exact arbitrary_rank_of_full residueMinPad8_full

private theorem r3_Min9 : ArbitraryRankRealized 9 15 0 := by
  exact arbitrary_rank_of_full residueMinPad9_full

theorem residue3_defect27_seed : ArbitraryRealized 3 1 :=
  ArbitraryRankRealized.realized (r3_K3)

theorem residue3_defect33_seed : ArbitraryRealized 9 19 :=
  ArbitraryRankRealized.realized (r3_Dense9_19)

theorem residue3_defect36_seed : ArbitraryRealized 9 18 :=
  ArbitraryRankRealized.realized (r3_Dense9_18)

theorem residue3_defect39_seed : ArbitraryRealized 9 17 :=
  ArbitraryRankRealized.realized (r3_Dense9_17)

theorem residue3_defect42_seed : ArbitraryRealized 9 16 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Dense8_16) r3_K1 (by decide))

theorem residue3_defect45_seed : ArbitraryRealized 9 15 :=
  ArbitraryRankRealized.realized (r3_Min9)

theorem residue3_defect48_seed : ArbitraryRealized 9 14 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_K1) r3_Min8 (by decide))

theorem residue3_defect51_seed : ArbitraryRealized 15 33 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Dense7_17) r3_Dense8_16 (by decide))

theorem residue3_defect54_seed : ArbitraryRealized 9 12 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r3_K1) r3_K1 (by decide)) r3_Min7 (by decide))

theorem residue3_defect57_seed : ArbitraryRealized 15 31 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Dense7_15) r3_Dense8_16 (by decide))

theorem residue3_defect60_seed : ArbitraryRealized 15 30 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r3_Dense7_15) r3_Dense7_15 (by decide)) r3_K1 (by decide))

theorem residue3_defect63_seed : ArbitraryRealized 15 29 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Dense7_15) r3_Min8 (by decide))

theorem residue3_defect66_seed : ArbitraryRealized 15 28 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Dense8_16) r3_Min7 (by decide))

theorem residue3_defect69_seed : ArbitraryRealized 15 27 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r3_Dense7_15) r3_K1 (by decide)) r3_Min7 (by decide))

theorem residue3_defect72_seed : ArbitraryRealized 15 26 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r3_Min7) r3_Min8 (by decide))

theorem residue3_defect75_seed : ArbitraryRealized 21 45 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r3_Dense7_15) r3_Dense7_15 (by decide)) r3_Dense7_15 (by decide))

def residue3KnownDefect (D : ℕ) : Prop := D=27 ∨ D=33 ∨ D=36 ∨ D=39 ∨ D=42 ∨ D=45 ∨ D=48 ∨ D=51 ∨ D=54 ∨ D=57 ∨ D=60 ∨ D=63 ∨ D=66 ∨ D=69 ∨ D=72 ∨ D=75

theorem residue3_known_positive (n m D : ℕ) (hn : 23≤n) (hr : n%6=3) (hD : D+3*m=10*n) (hc : residue3KnownDefect D) : ArbitraryRealized n m := by
  unfold residue3KnownDefect at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst D
  · exact realize_from_defect_seed residue3_defect27_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect33_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect36_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect39_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect42_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect45_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect48_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect51_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect54_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect57_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect60_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect63_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect66_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect69_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect72_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue3_defect75_seed (by decide) hD (by omega) (by omega)

end CampaignII.Berge

#print axioms CampaignII.Berge.residue3_defect27_seed
#print axioms CampaignII.Berge.residue3_defect33_seed
#print axioms CampaignII.Berge.residue3_defect36_seed
#print axioms CampaignII.Berge.residue3_defect39_seed
#print axioms CampaignII.Berge.residue3_defect42_seed
#print axioms CampaignII.Berge.residue3_defect45_seed
#print axioms CampaignII.Berge.residue3_defect48_seed
#print axioms CampaignII.Berge.residue3_defect51_seed
#print axioms CampaignII.Berge.residue3_defect54_seed
#print axioms CampaignII.Berge.residue3_defect57_seed
#print axioms CampaignII.Berge.residue3_defect60_seed
#print axioms CampaignII.Berge.residue3_defect63_seed
#print axioms CampaignII.Berge.residue3_defect66_seed
#print axioms CampaignII.Berge.residue3_defect69_seed
#print axioms CampaignII.Berge.residue3_defect72_seed
#print axioms CampaignII.Berge.residue3_defect75_seed
#print axioms CampaignII.Berge.residue3_known_positive
