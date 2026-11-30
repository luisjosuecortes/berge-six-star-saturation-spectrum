import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueSeeds10
import CampaignII.BergeDenseResidueSeeds11
import CampaignII.BergeDenseResidueSeeds13
import CampaignII.BergeDenseResidueSeeds14A
import CampaignII.BergeDenseResidueSeeds15
import CampaignII.BergeDenseResidueSeeds16
import CampaignII.BergeDenseResidueSeeds17
import CampaignII.BergeDenseResidueSeeds7
import CampaignII.BergeDenseResidueSeeds8
import CampaignII.BergeDenseResidueSeeds9
import CampaignII.BergeDenseResidueTargetGaps
import CampaignII.BergeResidueMinimalPads
import CampaignII.BergeSmallMissing10
import CampaignII.BergeSmallMissing11
import CampaignII.BergeSmallMissing7
import CampaignII.BergeSmallMissing8
import CampaignII.BergeSmallMissing9
import CampaignII.BergeSmallMissingBottom15
import CampaignII.BergeSmallMissingBottom16
import CampaignII.BergeSmallMissingComposition
import CampaignII.BergeSmallSeed12_16
import CampaignII.BergeSmallSeed12_18
import CampaignII.BergeSmallSeed12_19
import CampaignII.BergeSmallSeed12_21
import CampaignII.BergeSmallSeed12_23
import CampaignII.BergeSmallSeed12_24
import CampaignII.BergeSmallSeed12_25
import CampaignII.BergeSmallSeed12_26
import CampaignII.BergeSmallSeed12_27
import CampaignII.BergeSmallSeed18_30

/-! Explicit rank bounds used by the finite positive spectrum table. -/
namespace CampaignII.Berge
open Finset Padding LeafCertificate BlockCertificate
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem rank_from_dense {n m d : ℕ} (h : DenseResidueSeed n m d) : ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

theorem small_positive_input_dense_residue_seed_10_20 : ArbitraryRankRealized 10 20 0 := rank_from_dense dense_residue_seed_10_20

theorem small_positive_input_dense_residue_seed_10_21 : ArbitraryRankRealized 10 21 0 := rank_from_dense dense_residue_seed_10_21

theorem small_positive_input_dense_residue_seed_10_22 : ArbitraryRankRealized 10 22 4 := rank_from_dense dense_residue_seed_10_22

theorem small_positive_input_dense_residue_seed_10_23 : ArbitraryRankRealized 10 23 1 := rank_from_dense dense_residue_seed_10_23

theorem small_positive_input_dense_residue_seed_11_22 : ArbitraryRankRealized 11 22 0 := rank_from_dense dense_residue_seed_11_22

theorem small_positive_input_dense_residue_seed_11_26 : ArbitraryRankRealized 11 26 0 := rank_from_dense dense_residue_seed_11_26

theorem small_positive_input_dense_residue_seed_11_27 : ArbitraryRankRealized 11 27 4 := rank_from_dense dense_residue_seed_11_27

theorem small_positive_input_dense_residue_seed_11_28 : ArbitraryRankRealized 11 28 1 := rank_from_dense dense_residue_seed_11_28

theorem small_positive_input_dense_residue_seed_13_33 : ArbitraryRankRealized 13 33 0 := rank_from_dense dense_residue_seed_13_33

theorem small_positive_input_dense_residue_seed_14_32 : ArbitraryRankRealized 14 32 0 := rank_from_dense dense_residue_seed_14_32

theorem small_positive_input_dense_residue_seed_15_33 : ArbitraryRankRealized 15 33 0 := rank_from_dense dense_residue_seed_15_33

theorem small_positive_input_dense_residue_seed_15_35 : ArbitraryRankRealized 15 35 0 := rank_from_dense dense_residue_seed_15_35

theorem small_positive_input_dense_residue_seed_16_38 : ArbitraryRankRealized 16 38 0 := rank_from_dense dense_residue_seed_16_38

theorem small_positive_input_dense_residue_seed_16_40 : ArbitraryRankRealized 16 40 0 := rank_from_dense dense_residue_seed_16_40

theorem small_positive_input_dense_residue_seed_17_43 : ArbitraryRankRealized 17 43 0 := rank_from_dense dense_residue_seed_17_43

theorem small_positive_input_dense_residue_seed_17_44 : ArbitraryRankRealized 17 44 3 := rank_from_dense dense_residue_seed_17_44

theorem small_positive_input_dense_residue_seed_17_45 : ArbitraryRankRealized 17 45 0 := rank_from_dense dense_residue_seed_17_45

theorem small_positive_input_dense_residue_seed_7_15 : ArbitraryRankRealized 7 15 0 := rank_from_dense dense_residue_seed_7_15

theorem small_positive_input_dense_residue_seed_7_16 : ArbitraryRankRealized 7 16 1 := rank_from_dense dense_residue_seed_7_16

theorem small_positive_input_dense_residue_seed_7_17 : ArbitraryRankRealized 7 17 1 := rank_from_dense dense_residue_seed_7_17

theorem small_positive_input_dense_residue_seed_8_16 : ArbitraryRankRealized 8 16 0 := rank_from_dense dense_residue_seed_8_16

theorem small_positive_input_dense_residue_seed_8_17 : ArbitraryRankRealized 8 17 2 := rank_from_dense dense_residue_seed_8_17

theorem small_positive_input_dense_residue_seed_8_18 : ArbitraryRankRealized 8 18 2 := rank_from_dense dense_residue_seed_8_18

theorem small_positive_input_dense_residue_seed_9_17 : ArbitraryRankRealized 9 17 0 := rank_from_dense dense_residue_seed_9_17

theorem small_positive_input_dense_residue_seed_9_18 : ArbitraryRankRealized 9 18 1 := rank_from_dense dense_residue_seed_9_18

theorem small_positive_input_dense_residue_seed_9_19 : ArbitraryRankRealized 9 19 3 := rank_from_dense dense_residue_seed_9_19

theorem small_positive_input_k1 : ArbitraryRankRealized 1 0 1 := complete_small_arbitrary_rank 1 (by decide)

theorem small_positive_input_k2 : ArbitraryRankRealized 2 0 2 := complete_small_arbitrary_rank 2 (by decide)

theorem small_positive_input_k3 : ArbitraryRankRealized 3 1 3 := complete_small_arbitrary_rank 3 (by decide)

theorem small_positive_input_k4 : ArbitraryRankRealized 4 4 4 := complete_small_arbitrary_rank 4 (by decide)

theorem small_positive_input_k5 : ArbitraryRankRealized 5 10 5 := complete_small_arbitrary_rank 5 (by decide)

theorem small_positive_input_k6 : ArbitraryRankRealized 6 20 0 := arbitrary_rank_of_full Positive.full_realized_one

theorem small_positive_input_leaf12_16 : ArbitraryRankRealized 12 16 3 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_16 Positive.smallCert12_16_checked {9,10,11}
  · rw [Positive.smallCert12_16.card_eq Positive.smallCert12_16_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_18 : ArbitraryRankRealized 12 18 2 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_18 Positive.smallCert12_18_checked {7,9}
  · rw [Positive.smallCert12_18.card_eq Positive.smallCert12_18_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_19 : ArbitraryRankRealized 12 19 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_19 Positive.smallCert12_19_checked {11}
  · rw [Positive.smallCert12_19.card_eq Positive.smallCert12_19_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_21 : ArbitraryRankRealized 12 21 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_21 Positive.smallCert12_21_checked {10}
  · rw [Positive.smallCert12_21.card_eq Positive.smallCert12_21_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_23 : ArbitraryRankRealized 12 23 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_23 Positive.smallCert12_23_checked {8}
  · rw [Positive.smallCert12_23.card_eq Positive.smallCert12_23_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_24 : ArbitraryRankRealized 12 24 0 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_24 Positive.smallCert12_24_checked ∅
  · rw [Positive.smallCert12_24.card_eq Positive.smallCert12_24_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_25 : ArbitraryRankRealized 12 25 0 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_25 Positive.smallCert12_25_checked ∅
  · rw [Positive.smallCert12_25.card_eq Positive.smallCert12_25_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_26 : ArbitraryRankRealized 12 26 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_26 Positive.smallCert12_26_checked {4}
  · rw [Positive.smallCert12_26.card_eq Positive.smallCert12_26_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf12_27 : ArbitraryRankRealized 12 27 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_27 Positive.smallCert12_27_checked {3}
  · rw [Positive.smallCert12_27.card_eq Positive.smallCert12_27_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_leaf18_30 : ArbitraryRankRealized 18 30 0 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert18_30 Positive.smallCert18_30_checked ∅
  · rw [Positive.smallCert18_30.card_eq Positive.smallCert18_30_checked.uniform]; decide
  · decide
  · decide

theorem small_positive_input_min10 : ArbitraryRankRealized 10 17 0 := arbitrary_rank_of_full residueMinPad10_full

theorem small_positive_input_min11 : ArbitraryRankRealized 11 19 0 := arbitrary_rank_of_full residueMinPad11_full

theorem small_positive_input_min7 : ArbitraryRankRealized 7 12 0 := arbitrary_rank_of_full residueMinPad7_full

theorem small_positive_input_min8 : ArbitraryRankRealized 8 14 0 := arbitrary_rank_of_full residueMinPad8_full

theorem small_positive_input_min9 : ArbitraryRankRealized 9 15 0 := arbitrary_rank_of_full residueMinPad9_full

theorem small_positive_input_old12_20 : ArbitraryRankRealized 12 20 0 := arbitrary_rank_of_full Positive.sparsePadSeed

theorem small_positive_input_old12_28 : ArbitraryRankRealized 12 28 1 := arbitrary_rank_of_except Positive.old_except_12

theorem small_positive_input_old12_29 : ArbitraryRankRealized 12 29 1 := arbitrary_rank_of_except Positive.old_except_11

theorem small_positive_input_old12_31 : ArbitraryRankRealized 12 31 0 := arbitrary_rank_of_except Positive.old_except_9

theorem small_positive_input_old12_33 : ArbitraryRankRealized 12 33 1 := arbitrary_rank_old_seven

theorem small_positive_input_old18_50 : ArbitraryRankRealized 18 50 0 := arbitrary_rank_of_except Positive.upper_seed_10

theorem small_positive_input_small_missing_seed_10_19 : ArbitraryRankRealized 10 19 1 := rank_from_dense small_missing_seed_10_19

theorem small_positive_input_small_missing_seed_11_18 : ArbitraryRankRealized 11 18 1 := rank_from_dense small_missing_seed_11_18

theorem small_positive_input_small_missing_seed_11_24 : ArbitraryRankRealized 11 24 3 := rank_from_dense small_missing_seed_11_24

theorem small_positive_input_small_missing_seed_11_25 : ArbitraryRankRealized 11 25 1 := rank_from_dense small_missing_seed_11_25

theorem small_positive_input_small_missing_seed_15_22 : ArbitraryRankRealized 15 22 3 := rank_from_dense small_missing_seed_15_22

theorem small_positive_input_small_missing_seed_16_23 : ArbitraryRankRealized 16 23 3 := rank_from_dense small_missing_seed_16_23

theorem small_positive_input_small_missing_seed_7_10 : ArbitraryRankRealized 7 10 2 := rank_from_dense small_missing_seed_7_10

theorem small_positive_input_small_missing_seed_7_11 : ArbitraryRankRealized 7 11 1 := rank_from_dense small_missing_seed_7_11

theorem small_positive_input_small_missing_seed_7_13 : ArbitraryRankRealized 7 13 0 := rank_from_dense small_missing_seed_7_13

theorem small_positive_input_small_missing_seed_7_14 : ArbitraryRankRealized 7 14 0 := rank_from_dense small_missing_seed_7_14

theorem small_positive_input_small_missing_seed_8_11 : ArbitraryRankRealized 8 11 2 := rank_from_dense small_missing_seed_8_11

theorem small_positive_input_small_missing_seed_8_13 : ArbitraryRankRealized 8 13 1 := rank_from_dense small_missing_seed_8_13

theorem small_positive_input_small_missing_seed_9_13 : ArbitraryRankRealized 9 13 2 := rank_from_dense small_missing_seed_9_13

end CampaignII.Berge
