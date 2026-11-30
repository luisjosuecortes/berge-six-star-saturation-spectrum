import CampaignII.BergeSmallPositiveInputs

/-! Explicit, independently checkable small-order positive recipes. -/
namespace CampaignII.Berge
set_option maxHeartbeats 3000000

def smallKnown8 (m : ℕ) : Prop := m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=20

theorem small_known_8_positive (m : ℕ) (hm : smallKnown8 m) : ArbitraryRealized 8 m := by
  unfold smallKnown8 at hm
  rcases hm with h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_8_11)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_8_13)
  · exact ArbitraryRankRealized.realized (small_positive_input_min8)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_8_16)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_8_17)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_8_18)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_k6 (by decide))

#print axioms small_known_8_positive

def smallKnown14 (m : ℕ) : Prop := m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=40

theorem small_known_14_positive (m : ℕ) (hm : smallKnown14 m) : ArbitraryRealized 14 m := by
  unfold smallKnown14 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k4) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_7_10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_7_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_7_15 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_7_16 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_14_32)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k6) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_17) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_18) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k2) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_14_positive

def smallKnown20 (m : ℕ) : Prop := m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 ∨ m=41 ∨ m=42 ∨ m=43 ∨ m=44 ∨ m=45 ∨ m=46 ∨ m=47 ∨ m=48 ∨ m=49 ∨ m=50 ∨ m=51 ∨ m=52 ∨ m=53 ∨ m=54 ∨ m=55 ∨ m=56 ∨ m=57 ∨ m=58 ∨ m=60

theorem small_known_20_positive (m : ℕ) (hm : smallKnown20 m) : ArbitraryRealized 20 m := by
  unfold smallKnown20 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_leaf18_30 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_old12_20) small_positive_input_small_missing_seed_8_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min10 (by decide)) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_19) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_leaf12_19 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_22) small_positive_input_dense_residue_seed_9_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_10_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_10_21 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_dense_residue_seed_10_21 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_26) small_positive_input_dense_residue_seed_9_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k6) small_positive_input_min7 (by decide)) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_dense_residue_seed_7_15 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_k6 (by decide)) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_7_15 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_7_16 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_14_32) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k6) small_positive_input_k6 (by decide)) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_17) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_18) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k2) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_20_positive

end CampaignII.Berge
