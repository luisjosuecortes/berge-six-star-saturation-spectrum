import CampaignII.BergeSmallPositiveInputs

/-! Explicit, independently checkable small-order positive recipes. -/
namespace CampaignII.Berge
set_option maxHeartbeats 3000000

def smallKnown9 (m : ℕ) : Prop := m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=21

theorem small_known_9_positive (m : ℕ) (hm : smallKnown9 m) : ArbitraryRealized 9 m := by
  unfold smallKnown9 at hm
  rcases hm with h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_9_13)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_min9)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_9_17)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_9_18)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_9_19)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k3) small_positive_input_k6 (by decide))

#print axioms small_known_9_positive

def smallKnown15 (m : ℕ) : Prop := m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=41

theorem small_known_15_positive (m : ℕ) (hm : smallKnown15 m) : ArbitraryRealized 15 m := by
  unfold smallKnown15 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k3) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_15_22)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_8_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min7 (by decide)) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_8_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min8) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_8_16 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_14_32) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_15_33)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_k6 (by decide)) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_15_35)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_18) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_19) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k3) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_15_positive

def smallKnown21 (m : ℕ) : Prop := m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 ∨ m=41 ∨ m=42 ∨ m=43 ∨ m=44 ∨ m=45 ∨ m=46 ∨ m=47 ∨ m=48 ∨ m=49 ∨ m=50 ∨ m=51 ∨ m=52 ∨ m=53 ∨ m=54 ∨ m=55 ∨ m=56 ∨ m=57 ∨ m=58 ∨ m=59 ∨ m=61

theorem small_known_21_positive (m : ℕ) (hm : smallKnown21 m) : ArbitraryRealized 21 m := by
  unfold smallKnown21 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k3) small_positive_input_leaf18_30 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k2) small_positive_input_min10 (by decide)) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_18) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_19) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min9) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_min11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_min7) small_positive_input_min7 (by decide)) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_min11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_min11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_leaf12_24 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_11_22 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_dense_residue_seed_11_22 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_14_32) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_14_32) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_11_26 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_dense_residue_seed_11_26 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_old12_31 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_dense_residue_seed_8_16 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k6 (by decide)) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_8_16 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_14_32) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_33) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_35) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_18) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_19) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k3) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_21_positive

end CampaignII.Berge
