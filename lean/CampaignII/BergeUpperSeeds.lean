import CampaignII.BergeUpperSeed10
import CampaignII.BergeUpperSeed14
import CampaignII.BergeUpperSeed16
import CampaignII.BergeUpperSeed18
import CampaignII.BergeUpperSeed25
import CampaignII.BergeOldRanks

namespace CampaignII.Berge.Positive

theorem upperSeeds : UpperSeeds := by
  intro d hmin hmax hOld
  unfold OldDeficit at hOld
  have hc : d = 10 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst d
  · exact realized_pad (q0:=3) (q:=5) (by decide) (except_realized_to_realized upper_seed_10)
  · exact realized_pad (q0:=3) (q:=5) (by decide) (except_realized_to_realized upper_seed_13)
  · exact realized_pad (q0:=4) (q:=5) (by decide) (except_realized_to_realized upper_seed_14)
  · exact realized_pad (q0:=3) (q:=5) (by decide) (except_realized_to_realized upper_seed_15)
  · exact realized_pad (q0:=4) (q:=5) (by decide) (except_realized_to_realized upper_seed_16)
  · exact realized_pad (q0:=3) (q:=5) (by decide) (except_realized_to_realized upper_seed_17)
  · exact realized_pad (q0:=4) (q:=5) (by decide) (except_realized_to_realized upper_seed_18)
  · exact realized_pad (q0:=5) (q:=5) (by decide) (except_realized_to_realized upper_seed_19)
  · exact realized_pad (q0:=4) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_9 old_except_11 (by decide)))
  · exact realized_pad (q0:=4) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_9 old_except_12 (by decide)))
  · exact realized_pad (q0:=4) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_11 old_except_11 (by decide)))
  · exact realized_pad (q0:=4) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_11 old_except_12 (by decide)))
  · exact realized_pad (q0:=4) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_12 old_except_12 (by decide)))
  · exact realized_pad (q0:=5) (q:=5) (by decide) (except_realized_to_realized upper_seed_25)
  · exact realized_pad (q0:=5) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_9 upper_seed_17 (by decide)))
  · exact realized_pad (q0:=5) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_12 upper_seed_15 (by decide)))
  · exact realized_pad (q0:=5) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_11 upper_seed_17 (by decide)))
  · exact realized_pad (q0:=5) (q:=5) (by decide)
      (except_realized_to_realized (except_realized_add old_except_12 upper_seed_17 (by decide)))
  · exact realized_pad (q0:=5) (q:=5) (by decide) (except_realized_to_realized upper_seed_30)

#print axioms upperSeeds

end CampaignII.Berge.Positive
