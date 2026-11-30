import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueCertificate
import CampaignII.BergeDenseResidueSeeds10
import CampaignII.BergeDenseResidueSeeds11
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueSeeds8
import CampaignII.BergeDenseResidueTargetGaps

namespace CampaignII.Berge
open Finset Padding BlockCertificate
set_option maxHeartbeats 3000000

private theorem arbitrary_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

private theorem r5_Dense10_20 : ArbitraryRankRealized 10 20 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_20

private theorem r5_Dense10_21 : ArbitraryRankRealized 10 21 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_21

private theorem r5_Dense10_23 : ArbitraryRankRealized 10 23 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_23

private theorem r5_Dense11_22 : ArbitraryRankRealized 11 22 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_22

private theorem r5_Dense11_26 : ArbitraryRankRealized 11 26 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_26

private theorem r5_Dense11_27 : ArbitraryRankRealized 11 27 4 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_27

private theorem r5_Dense11_28 : ArbitraryRankRealized 11 28 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_28

private theorem r5_Dense7_17 : ArbitraryRankRealized 7 17 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_17

private theorem r5_Dense8_16 : ArbitraryRankRealized 8 16 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_8_16

private theorem r5_K1 : ArbitraryRankRealized 1 0 1 := by
  exact complete_small_arbitrary_rank 1 (by decide)

private theorem r5_K4 : ArbitraryRankRealized 4 4 4 := by
  exact complete_small_arbitrary_rank 4 (by decide)

private theorem r5_K5 : ArbitraryRankRealized 5 10 5 := by
  exact complete_small_arbitrary_rank 5 (by decide)

private theorem r5_Min10 : ArbitraryRankRealized 10 17 0 := by
  exact arbitrary_rank_of_full residueMinPad10_full

private theorem r5_Min11 : ArbitraryRankRealized 11 19 0 := by
  exact arbitrary_rank_of_full residueMinPad11_full

private theorem r5_Min7 : ArbitraryRankRealized 7 12 0 := by
  exact arbitrary_rank_of_full residueMinPad7_full

private theorem r5_Min9 : ArbitraryRankRealized 9 15 0 := by
  exact arbitrary_rank_of_full residueMinPad9_full

theorem residue5_defect20_seed : ArbitraryRealized 5 10 :=
  ArbitraryRankRealized.realized (r5_K5)

theorem residue5_defect26_seed : ArbitraryRealized 11 28 :=
  ArbitraryRankRealized.realized (r5_Dense11_28)

theorem residue5_defect29_seed : ArbitraryRealized 11 27 :=
  ArbitraryRankRealized.realized (r5_Dense11_27)

theorem residue5_defect32_seed : ArbitraryRealized 11 26 :=
  ArbitraryRankRealized.realized (r5_Dense11_26)

theorem residue5_defect41_seed : ArbitraryRealized 11 23 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_23) r5_K1 (by decide))

theorem residue5_defect44_seed : ArbitraryRealized 11 22 :=
  ArbitraryRankRealized.realized (r5_Dense11_22)

theorem residue5_defect47_seed : ArbitraryRealized 11 21 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_21) r5_K1 (by decide))

theorem residue5_defect50_seed : ArbitraryRealized 11 20 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_20) r5_K1 (by decide))

theorem residue5_defect53_seed : ArbitraryRealized 11 19 :=
  ArbitraryRankRealized.realized (r5_Min11)

theorem residue5_defect56_seed : ArbitraryRealized 17 38 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_21) r5_Dense7_17 (by decide))

theorem residue5_defect59_seed : ArbitraryRealized 11 17 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_K1) r5_Min10 (by decide))

theorem residue5_defect62_seed : ArbitraryRealized 11 16 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_K4) r5_Min7 (by decide))

theorem residue5_defect65_seed : ArbitraryRealized 11 15 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (r5_K1) r5_K1 (by decide)) r5_Min9 (by decide))

theorem residue5_defect68_seed : ArbitraryRealized 17 34 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense7_17) r5_Min10 (by decide))

theorem residue5_defect71_seed : ArbitraryRealized 17 33 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_21) r5_Min7 (by decide))

theorem residue5_defect74_seed : ArbitraryRealized 17 32 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense10_20) r5_Min7 (by decide))

theorem residue5_defect77_seed : ArbitraryRealized 17 31 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r5_Dense8_16) r5_Min9 (by decide))

def residue5KnownDefect (D : ℕ) : Prop := D=20 ∨ D=26 ∨ D=29 ∨ D=32 ∨ D=41 ∨ D=44 ∨ D=47 ∨ D=50 ∨ D=53 ∨ D=56 ∨ D=59 ∨ D=62 ∨ D=65 ∨ D=68 ∨ D=71 ∨ D=74 ∨ D=77

theorem residue5_known_positive (n m D : ℕ) (hn : 23≤n) (hr : n%6=5) (hD : D+3*m=10*n) (hc : residue5KnownDefect D) : ArbitraryRealized n m := by
  unfold residue5KnownDefect at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst D
  · exact realize_from_defect_seed residue5_defect20_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect26_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect29_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect32_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect41_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect44_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect47_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect50_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect53_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect56_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect59_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect62_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect65_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect68_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect71_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect74_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue5_defect77_seed (by decide) hD (by omega) (by omega)

end CampaignII.Berge

#print axioms CampaignII.Berge.residue5_defect20_seed
#print axioms CampaignII.Berge.residue5_defect26_seed
#print axioms CampaignII.Berge.residue5_defect29_seed
#print axioms CampaignII.Berge.residue5_defect32_seed
#print axioms CampaignII.Berge.residue5_defect41_seed
#print axioms CampaignII.Berge.residue5_defect44_seed
#print axioms CampaignII.Berge.residue5_defect47_seed
#print axioms CampaignII.Berge.residue5_defect50_seed
#print axioms CampaignII.Berge.residue5_defect53_seed
#print axioms CampaignII.Berge.residue5_defect56_seed
#print axioms CampaignII.Berge.residue5_defect59_seed
#print axioms CampaignII.Berge.residue5_defect62_seed
#print axioms CampaignII.Berge.residue5_defect65_seed
#print axioms CampaignII.Berge.residue5_defect68_seed
#print axioms CampaignII.Berge.residue5_defect71_seed
#print axioms CampaignII.Berge.residue5_defect74_seed
#print axioms CampaignII.Berge.residue5_defect77_seed
#print axioms CampaignII.Berge.residue5_known_positive
