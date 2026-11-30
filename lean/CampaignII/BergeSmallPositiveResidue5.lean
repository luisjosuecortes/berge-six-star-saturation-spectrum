import CampaignII.BergeSmallPositiveInputs

/-! Explicit, independently checkable small-order positive recipes. -/
namespace CampaignII.Berge
set_option maxHeartbeats 3000000

def smallKnown11 (m : ℕ) : Prop := m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=30

theorem small_known_11_positive (m : ℕ) (hm : smallKnown11 m) : ArbitraryRealized 11 m := by
  unfold smallKnown11 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k2) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k4) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min10 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_11_18)
  · exact ArbitraryRankRealized.realized (small_positive_input_min11)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_11_22)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_23) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_11_24)
  · exact ArbitraryRankRealized.realized (small_positive_input_small_missing_seed_11_25)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_11_26)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_11_27)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_11_28)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k5) small_positive_input_k6 (by decide))

#print axioms small_known_11_positive

def smallKnown17 (m : ℕ) : Prop := m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 ∨ m=41 ∨ m=42 ∨ m=43 ∨ m=44 ∨ m=45 ∨ m=46 ∨ m=47 ∨ m=48 ∨ m=50

theorem small_known_17_positive (m : ℕ) (hm : smallKnown17 m) : ArbitraryRealized 17 m := by
  unfold smallKnown17 at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k3) small_positive_input_min7 (by decide)) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min9) small_positive_input_small_missing_seed_8_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k1) small_positive_input_min7 (by decide)) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_small_missing_seed_7_11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_min10) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_8_16) small_positive_input_min9 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_min7 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_small_missing_seed_7_13 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_small_missing_seed_7_14 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_7_15 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_dense_residue_seed_7_15 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_20) small_positive_input_dense_residue_seed_7_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_dense_residue_seed_7_17 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_k6) small_positive_input_min11 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_16_40) small_positive_input_k1 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_dense_residue_seed_10_21) small_positive_input_k1 (by decide)) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_22) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_17_43)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_17_44)
  · exact ArbitraryRankRealized.realized (small_positive_input_dense_residue_seed_17_45)
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_26) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_27) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (small_positive_input_dense_residue_seed_11_28) small_positive_input_k6 (by decide))
  · exact ArbitraryRankRealized.realized (arbitrary_rank_add (arbitrary_rank_add (small_positive_input_k5) small_positive_input_k6 (by decide)) small_positive_input_k6 (by decide))

#print axioms small_known_17_positive

end CampaignII.Berge
