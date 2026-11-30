import CampaignII.BergeSmallPositiveInputs

/-! Explicit, independently checkable small-order positive recipes. -/
namespace CampaignII.Berge
set_option maxHeartbeats 3000000

def smallKnown10 (m : ℕ) : Prop := m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24

theorem small_known_10_positive (m : ℕ) (hm : smallKnown10 m) : ArbitraryRealized 10 m := by
  unfold smallKnown10 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k3) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k2 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_min10)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_18) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_10_19)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_10_20)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_10_21)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_10_22)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_10_23)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k4) small_positive_input_k6 (by decide))

#print axioms small_known_10_positive

def smallKnown16 (m : ℕ) : Prop := m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 ∨ m=41 ∨ m=42 ∨ m=43 ∨ m=44

theorem small_known_16_positive (m : ℕ) (hm : smallKnown16 m) : ArbitraryRealized 16 m := by
  unfold smallKnown16 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_16_23)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k2) small_positive_input_min7 (by decide)) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_small_missing_seed_9_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min9) small_positive_input_small_missing_seed_7_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min7) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min8) small_positive_input_min8 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_9_17) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_9_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_33) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_17) small_positive_input_dense_residue_seed_9_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_35) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_k2 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k6) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_16_38)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k6) small_positive_input_small_missing_seed_10_19 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_16_40)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_22) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_23) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k4) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_16_positive

def smallKnown22 (m : ℕ) : Prop := m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 ∨ m=41 ∨ m=42 ∨ m=43 ∨ m=44 ∨ m=45 ∨ m=46 ∨ m=47 ∨ m=48 ∨ m=49 ∨ m=50 ∨ m=51 ∨ m=52 ∨ m=53 ∨ m=54 ∨ m=55 ∨ m=56 ∨ m=57 ∨ m=58 ∨ m=59 ∨ m=60 ∨ m=61 ∨ m=62 ∨ m=63 ∨ m=64

theorem small_known_22_positive (m : ℕ) (hm : smallKnown22 m) : ArbitraryRealized 22 m := by
  unfold smallKnown22 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_16) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_leaf12_19 (by decide)) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min9 (by decide)) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_19) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min11) small_positive_input_min11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_min7) small_positive_input_min8 (by decide)) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_old12_20 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_leaf12_25) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_7_15) small_positive_input_dense_residue_seed_8_16 (by decide)) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_leaf12_24 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_leaf12_25 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_leaf12_25 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_33) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_22) small_positive_input_dense_residue_seed_11_26 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_35) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_13_33) small_positive_input_dense_residue_seed_9_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_old12_31 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_old12_31 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_old12_33 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_old12_33 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_15_35) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_23) small_positive_input_old12_33 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k6) small_positive_input_k6 (by decide)) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_16_38) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k6) small_positive_input_k6 (by decide)) small_positive_input_small_missing_seed_10_19 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_16_40) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_22) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_23) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k4) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_22_positive

end CampaignII.Berge
