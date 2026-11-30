import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueCertificate
import CampaignII.BergeDenseResidueSeeds10
import CampaignII.BergeDenseResidueSeeds13
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueSeeds8
import CampaignII.BergeDenseResidueTargetGaps

namespace CampaignII.Berge
open Finset Padding BlockCertificate
set_option maxHeartbeats 3000000

private theorem arbitrary_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

private theorem r2_Dense10_21 : ArbitraryRankRealized 10 21 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_10_21

private theorem r2_Dense11_22 : ArbitraryRankRealized 11 22 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_11_22

private theorem r2_Dense13_33 : ArbitraryRankRealized 13 33 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_13_33

private theorem r2_Dense13_34 : ArbitraryRankRealized 13 34 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_13_34

private theorem r2_Dense7_15 : ArbitraryRankRealized 7 15 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_15

private theorem r2_Dense7_16 : ArbitraryRankRealized 7 16 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_16

private theorem r2_Dense7_17 : ArbitraryRankRealized 7 17 1 := by
  exact arbitrary_rank_of_dense dense_residue_seed_7_17

private theorem r2_Dense8_16 : ArbitraryRankRealized 8 16 0 := by
  exact arbitrary_rank_of_dense dense_residue_seed_8_16

private theorem r2_Dense8_18 : ArbitraryRankRealized 8 18 2 := by
  exact arbitrary_rank_of_dense dense_residue_seed_8_18

private theorem r2_K1 : ArbitraryRankRealized 1 0 1 := by
  exact complete_small_arbitrary_rank 1 (by decide)

private theorem r2_K3 : ArbitraryRankRealized 3 1 3 := by
  exact complete_small_arbitrary_rank 3 (by decide)

private theorem r2_K4 : ArbitraryRankRealized 4 4 4 := by
  exact complete_small_arbitrary_rank 4 (by decide)

private theorem r2_Min10 : ArbitraryRankRealized 10 17 0 := by
  exact arbitrary_rank_of_full residueMinPad10_full

private theorem r2_Min7 : ArbitraryRankRealized 7 12 0 := by
  exact arbitrary_rank_of_full residueMinPad7_full

private theorem r2_Min8 : ArbitraryRankRealized 8 14 0 := by
  exact arbitrary_rank_of_full residueMinPad8_full

theorem residue2_defect20_seed : ArbitraryRealized 2 0 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_K1) r2_K1 (by decide))

theorem residue2_defect26_seed : ArbitraryRealized 8 18 :=
  ArbitraryRankRealized.realized (r2_Dense8_18)

theorem residue2_defect29_seed : ArbitraryRealized 8 17 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_17) r2_K1 (by decide))

theorem residue2_defect32_seed : ArbitraryRealized 8 16 :=
  ArbitraryRankRealized.realized (r2_Dense8_16)

theorem residue2_defect35_seed : ArbitraryRealized 8 15 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_15) r2_K1 (by decide))

theorem residue2_defect38_seed : ArbitraryRealized 8 14 :=
  ArbitraryRankRealized.realized (r2_Min8)

theorem residue2_defect41_seed : ArbitraryRealized 14 33 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense13_33) r2_K1 (by decide))

theorem residue2_defect44_seed : ArbitraryRealized 8 12 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_K1) r2_Min7 (by decide))

theorem residue2_defect47_seed : ArbitraryRealized 14 31 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_15) r2_Dense7_16 (by decide))

theorem residue2_defect50_seed : ArbitraryRealized 14 30 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_15) r2_Dense7_15 (by decide))

theorem residue2_defect53_seed : ArbitraryRealized 14 29 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_17) r2_Min7 (by decide))

theorem residue2_defect56_seed : ArbitraryRealized 14 28 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_16) r2_Min7 (by decide))

theorem residue2_defect59_seed : ArbitraryRealized 14 27 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense7_15) r2_Min7 (by decide))

theorem residue2_defect62_seed : ArbitraryRealized 20 46 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense13_34) r2_Min7 (by decide))

theorem residue2_defect65_seed : ArbitraryRealized 14 25 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense10_21) r2_K4 (by decide))

theorem residue2_defect68_seed : ArbitraryRealized 14 24 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Min7) r2_Min7 (by decide))

theorem residue2_defect71_seed : ArbitraryRealized 14 23 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense11_22) r2_K3 (by decide))

theorem residue2_defect74_seed : ArbitraryRealized 20 42 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_Dense10_21) r2_Dense10_21 (by decide))

theorem residue2_defect77_seed : ArbitraryRealized 14 21 :=
  ArbitraryRankRealized.realized (arbitrary_rank_add (r2_K4) r2_Min10 (by decide))

def residue2KnownDefect (D : ℕ) : Prop := D=20 ∨ D=26 ∨ D=29 ∨ D=32 ∨ D=35 ∨ D=38 ∨ D=41 ∨ D=44 ∨ D=47 ∨ D=50 ∨ D=53 ∨ D=56 ∨ D=59 ∨ D=62 ∨ D=65 ∨ D=68 ∨ D=71 ∨ D=74 ∨ D=77

theorem residue2_known_positive (n m D : ℕ) (hn : 23≤n) (hr : n%6=2) (hD : D+3*m=10*n) (hc : residue2KnownDefect D) : ArbitraryRealized n m := by
  unfold residue2KnownDefect at hc
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst D
  · exact realize_from_defect_seed residue2_defect20_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect26_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect29_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect32_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect35_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect38_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect41_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect44_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect47_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect50_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect53_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect56_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect59_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect62_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect65_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect68_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect71_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect74_seed (by decide) hD (by omega) (by omega)
  · exact realize_from_defect_seed residue2_defect77_seed (by decide) hD (by omega) (by omega)

end CampaignII.Berge

#print axioms CampaignII.Berge.residue2_defect20_seed
#print axioms CampaignII.Berge.residue2_defect26_seed
#print axioms CampaignII.Berge.residue2_defect29_seed
#print axioms CampaignII.Berge.residue2_defect32_seed
#print axioms CampaignII.Berge.residue2_defect35_seed
#print axioms CampaignII.Berge.residue2_defect38_seed
#print axioms CampaignII.Berge.residue2_defect41_seed
#print axioms CampaignII.Berge.residue2_defect44_seed
#print axioms CampaignII.Berge.residue2_defect47_seed
#print axioms CampaignII.Berge.residue2_defect50_seed
#print axioms CampaignII.Berge.residue2_defect53_seed
#print axioms CampaignII.Berge.residue2_defect56_seed
#print axioms CampaignII.Berge.residue2_defect59_seed
#print axioms CampaignII.Berge.residue2_defect62_seed
#print axioms CampaignII.Berge.residue2_defect65_seed
#print axioms CampaignII.Berge.residue2_defect68_seed
#print axioms CampaignII.Berge.residue2_defect71_seed
#print axioms CampaignII.Berge.residue2_defect74_seed
#print axioms CampaignII.Berge.residue2_defect77_seed
#print axioms CampaignII.Berge.residue2_known_positive
