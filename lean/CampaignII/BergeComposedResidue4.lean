import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueCertificate
import CampaignII.BergeDenseResidueSeeds10
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueSeeds8
import CampaignII.BergeDenseResidueSeeds9
import CampaignII.BergeDenseResidueTargetGaps

namespace CampaignII.Berge
open Finset Padding BlockCertificate
set_option maxHeartbeats 3000000

private theorem arbitrary_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

private theorem r4_Dense10_20 : ArbitraryRankRealized 10 20 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_20

private theorem r4_Dense10_21 : ArbitraryRankRealized 10 21 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_21

private theorem r4_Dense10_22 : ArbitraryRankRealized 10 22 4 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_22

private theorem r4_Dense10_23 : ArbitraryRankRealized 10 23 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_23

private theorem r4_Dense7_15 : ArbitraryRankRealized 7 15 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_15

private theorem r4_Dense8_16 : ArbitraryRankRealized 8 16 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_8_16

private theorem r4_Dense9_17 : ArbitraryRankRealized 9 17 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_9_17

private theorem r4_Dense9_18 : ArbitraryRankRealized 9 18 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_9_18

private theorem r4_K1 : ArbitraryRankRealized 1 0 1 := by
  exact complete_small_arbitrary_rank 1 (by decide)

private theorem r4_K3 : ArbitraryRankRealized 3 1 3 := by
  exact complete_small_arbitrary_rank 3 (by decide)

private theorem r4_K4 : ArbitraryRankRealized 4 4 4 := by
  exact complete_small_arbitrary_rank 4 (by decide)

private theorem r4_Min10 : ArbitraryRankRealized 10 17 0 := by
  exact arbitrary_rank_of_full residueMinPad10_full

private theorem r4_Min7 : ArbitraryRankRealized 7 12 0 := by
  exact arbitrary_rank_of_full residueMinPad7_full

private theorem r4_Min8 : ArbitraryRankRealized 8 14 0 := by
  exact arbitrary_rank_of_full residueMinPad8_full

private theorem r4_Min9 : ArbitraryRankRealized 9 15 0 := by
  exact arbitrary_rank_of_full residueMinPad9_full

theorem residue4_defect28_seed : ArbitraryRealized 4 4 :=
  ArbitraryRankRealized.realized (r4_K4)

theorem residue4_defect31_seed : ArbitraryRealized 10 23 :=
  ArbitraryRankRealized.realized (r4_Dense10_23)

theorem residue4_defect34_seed : ArbitraryRealized 10 22 :=
  ArbitraryRankRealized.realized (r4_Dense10_22)

theorem residue4_defect37_seed : ArbitraryRealized 10 21 :=
  ArbitraryRankRealized.realized (r4_Dense10_21)

theorem residue4_defect40_seed : ArbitraryRealized 10 20 :=
  ArbitraryRankRealized.realized (r4_Dense10_20)

theorem residue4_defect46_seed : ArbitraryRealized 10 18 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_Dense9_18) r4_K1 (by decide))

theorem residue4_defect49_seed : ArbitraryRealized 10 17 :=
  ArbitraryRankRealized.realized (r4_Min10)

theorem residue4_defect52_seed : ArbitraryRealized 10 16 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r4_Dense8_16) r4_K1 (by decide)) r4_K1 (by decide))

theorem residue4_defect55_seed : ArbitraryRealized 10 15 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_K1) r4_Min9 (by decide))

theorem residue4_defect58_seed : ArbitraryRealized 10 14 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r4_K1) r4_K1 (by decide)) r4_Min8 (by decide))

theorem residue4_defect61_seed : ArbitraryRealized 10 13 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_K3) r4_Min7 (by decide))

theorem residue4_defect64_seed : ArbitraryRealized 16 32 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_Dense7_15) r4_Dense9_17 (by decide))

theorem residue4_defect67_seed : ArbitraryRealized 16 31 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r4_Dense7_15) r4_Dense8_16 (by decide)) r4_K1 (by decide))

theorem residue4_defect70_seed : ArbitraryRealized 16 30 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_Dense7_15) r4_Min9 (by decide))

theorem residue4_defect73_seed : ArbitraryRealized 16 29 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_Dense9_17) r4_Min7 (by decide))

theorem residue4_defect76_seed : ArbitraryRealized 16 28 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r4_Min8) r4_Min8 (by decide))

def residue4KnownDefect (D : ℕ) : Prop := D=28 ∨ D=31 ∨ D=34 ∨ D=37 ∨ D=40 ∨ D=46 ∨ D=49 ∨ D=52 ∨ D=55 ∨ D=58 ∨ D=61 ∨ D=64 ∨ D=67 ∨ D=70 ∨ D=73 ∨ D=76

theorem residue4_known_positive (n m D : ℕ) (hn : 23≤n) (hr : n%6=4) (hD : D+3*m=10*n) (hc : residue4KnownDefect D) : ArbitraryRealized n m := by
  unfold residue4KnownDefect at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst D
  · exact realize_from_defect_seed residue4_defect28_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect31_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect34_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect37_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect40_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect46_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect49_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect52_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect55_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect58_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect61_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect64_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect67_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect70_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect73_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue4_defect76_seed (by decide) hD (by omega) (by omega)

end CampaignII.Berge

#print axioms CampaignII.Berge.residue4_defect28_seed
#print axioms CampaignII.Berge.residue4_defect31_seed
#print axioms CampaignII.Berge.residue4_defect34_seed
#print axioms CampaignII.Berge.residue4_defect37_seed
#print axioms CampaignII.Berge.residue4_defect40_seed
#print axioms CampaignII.Berge.residue4_defect46_seed
#print axioms CampaignII.Berge.residue4_defect49_seed
#print axioms CampaignII.Berge.residue4_defect52_seed
#print axioms CampaignII.Berge.residue4_defect55_seed
#print axioms CampaignII.Berge.residue4_defect58_seed
#print axioms CampaignII.Berge.residue4_defect61_seed
#print axioms CampaignII.Berge.residue4_defect64_seed
#print axioms CampaignII.Berge.residue4_defect67_seed
#print axioms CampaignII.Berge.residue4_defect70_seed
#print axioms CampaignII.Berge.residue4_defect73_seed
#print axioms CampaignII.Berge.residue4_defect76_seed
#print axioms CampaignII.Berge.residue4_known_positive
