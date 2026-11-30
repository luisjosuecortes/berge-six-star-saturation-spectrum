import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueCertificate
import CampaignII.BergeDenseResidueSeeds10
import CampaignII.BergeDenseResidueSeeds11
import CampaignII.BergeDenseResidueSeeds13
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueTargetGaps

namespace CampaignII.Berge
open Finset Padding BlockCertificate
set_option maxHeartbeats 3000000

private theorem arbitrary_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

private theorem r1_Dense10_20 : ArbitraryRankRealized 10 20 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_20

private theorem r1_Dense11_22 : ArbitraryRankRealized 11 22 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_22

private theorem r1_Dense11_26 : ArbitraryRankRealized 11 26 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_26

private theorem r1_Dense13_33 : ArbitraryRankRealized 13 33 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_13_33

private theorem r1_Dense13_34 : ArbitraryRankRealized 13 34 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_13_34

private theorem r1_Dense7_15 : ArbitraryRankRealized 7 15 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_15

private theorem r1_Dense7_16 : ArbitraryRankRealized 7 16 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_16

private theorem r1_Dense7_17 : ArbitraryRankRealized 7 17 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_17

private theorem r1_K1 : ArbitraryRankRealized 1 0 1 := by
  exact complete_small_arbitrary_rank 1 (by decide)

private theorem r1_K3 : ArbitraryRankRealized 3 1 3 := by
  exact complete_small_arbitrary_rank 3 (by decide)

private theorem r1_K5 : ArbitraryRankRealized 5 10 5 := by
  exact complete_small_arbitrary_rank 5 (by decide)

private theorem r1_Min10 : ArbitraryRankRealized 10 17 0 := by
  exact arbitrary_rank_of_full residueMinPad10_full

private theorem r1_Min11 : ArbitraryRankRealized 11 19 0 := by
  exact arbitrary_rank_of_full residueMinPad11_full

private theorem r1_Min7 : ArbitraryRankRealized 7 12 0 := by
  exact arbitrary_rank_of_full residueMinPad7_full

private theorem r1_Min8 : ArbitraryRankRealized 8 14 0 := by
  exact arbitrary_rank_of_full residueMinPad8_full

private theorem r1_Old2_20 : ArbitraryRankRealized 12 20 0 := by
  exact arbitrary_rank_of_full Positive.sparsePadSeed

private theorem r1_Old2_28 : ArbitraryRankRealized 12 28 1 := by
  exact arbitrary_rank_of_except Positive.old_except_12

private theorem r1_Old2_29 : ArbitraryRankRealized 12 29 1 := by
  exact arbitrary_rank_of_except Positive.old_except_11

private theorem r1_Old2_31 : ArbitraryRankRealized 12 31 0 := by
  exact arbitrary_rank_of_except Positive.old_except_9

private theorem r1_Old2_33 : ArbitraryRankRealized 12 33 1 := by
  exact arbitrary_rank_old_seven

private theorem r1_Old3_50 : ArbitraryRankRealized 18 50 0 := by
  exact arbitrary_rank_of_except Positive.upper_seed_10

theorem residue1_defect10_seed : ArbitraryRealized 1 0 :=
  ArbitraryRankRealized.realized (r1_K1)

theorem residue1_defect19_seed : ArbitraryRealized 7 17 :=
  ArbitraryRankRealized.realized (r1_Dense7_17)

theorem residue1_defect22_seed : ArbitraryRealized 7 16 :=
  ArbitraryRankRealized.realized (r1_Dense7_16)

theorem residue1_defect25_seed : ArbitraryRealized 7 15 :=
  ArbitraryRankRealized.realized (r1_Dense7_15)

theorem residue1_defect28_seed : ArbitraryRealized 13 34 :=
  ArbitraryRankRealized.realized (r1_Dense13_34)

theorem residue1_defect31_seed : ArbitraryRealized 13 33 :=
  ArbitraryRankRealized.realized (r1_Dense13_33)

theorem residue1_defect34_seed : ArbitraryRealized 7 12 :=
  ArbitraryRankRealized.realized (r1_Min7)

theorem residue1_defect37_seed : ArbitraryRealized 13 31 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K1) r1_Old2_31 (by decide))

theorem residue1_defect40_seed : ArbitraryRealized 19 50 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K1) r1_Old3_50 (by decide))

theorem residue1_defect43_seed : ArbitraryRealized 13 29 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K1) r1_Old2_29 (by decide))

theorem residue1_defect46_seed : ArbitraryRealized 13 28 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K1) r1_Old2_28 (by decide))

theorem residue1_defect49_seed : ArbitraryRealized 19 47 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_Dense7_16) r1_Old2_31 (by decide))

theorem residue1_defect52_seed : ArbitraryRealized 13 26 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r1_Dense11_26) r1_K1 (by decide)) r1_K1 (by decide))

theorem residue1_defect55_seed : ArbitraryRealized 19 45 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_Min7) r1_Old2_33 (by decide))

theorem residue1_defect58_seed : ArbitraryRealized 13 24 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K5) r1_Min8 (by decide))

theorem residue1_defect61_seed : ArbitraryRealized 19 43 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_Min7) r1_Old2_31 (by decide))

theorem residue1_defect64_seed : ArbitraryRealized 13 22 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r1_Dense11_22) r1_K1 (by decide)) r1_K1 (by decide))

theorem residue1_defect67_seed : ArbitraryRealized 13 21 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_Dense10_20) r1_K3 (by decide))

theorem residue1_defect70_seed : ArbitraryRealized 13 20 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K1) r1_Old2_20 (by decide))

theorem residue1_defect73_seed : ArbitraryRealized 13 19 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r1_K1) r1_K1 (by decide)) r1_Min11 (by decide))

theorem residue1_defect76_seed : ArbitraryRealized 13 18 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r1_K3) r1_Min10 (by decide))

def residue1KnownDefect (D : ℕ) : Prop := D=10 ∨ D=19 ∨ D=22 ∨ D=25 ∨ D=28 ∨ D=31 ∨ D=34 ∨ D=37 ∨ D=40 ∨ D=43 ∨ D=46 ∨ D=49 ∨ D=52 ∨ D=55 ∨ D=58 ∨ D=61 ∨ D=64 ∨ D=67 ∨ D=70 ∨ D=73 ∨ D=76

theorem residue1_known_positive (n m D : ℕ) (hn : 23≤n) (hr : n%6=1) (hD : D+3*m=10*n) (hc : residue1KnownDefect D) : ArbitraryRealized n m := by
  unfold residue1KnownDefect at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst D
  · exact realize_from_defect_seed residue1_defect10_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect19_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect22_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect25_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect28_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect31_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect34_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect37_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect40_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect43_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect46_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect49_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect52_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect55_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect58_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect61_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect64_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect67_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect70_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect73_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue1_defect76_seed (by decide) hD (by omega) (by omega)

end CampaignII.Berge

#print axioms CampaignII.Berge.residue1_defect10_seed
#print axioms CampaignII.Berge.residue1_defect19_seed
#print axioms CampaignII.Berge.residue1_defect22_seed
#print axioms CampaignII.Berge.residue1_defect25_seed
#print axioms CampaignII.Berge.residue1_defect28_seed
#print axioms CampaignII.Berge.residue1_defect31_seed
#print axioms CampaignII.Berge.residue1_defect34_seed
#print axioms CampaignII.Berge.residue1_defect37_seed
#print axioms CampaignII.Berge.residue1_defect40_seed
#print axioms CampaignII.Berge.residue1_defect43_seed
#print axioms CampaignII.Berge.residue1_defect46_seed
#print axioms CampaignII.Berge.residue1_defect49_seed
#print axioms CampaignII.Berge.residue1_defect52_seed
#print axioms CampaignII.Berge.residue1_defect55_seed
#print axioms CampaignII.Berge.residue1_defect58_seed
#print axioms CampaignII.Berge.residue1_defect61_seed
#print axioms CampaignII.Berge.residue1_defect64_seed
#print axioms CampaignII.Berge.residue1_defect67_seed
#print axioms CampaignII.Berge.residue1_defect70_seed
#print axioms CampaignII.Berge.residue1_defect73_seed
#print axioms CampaignII.Berge.residue1_defect76_seed
#print axioms CampaignII.Berge.residue1_known_positive
