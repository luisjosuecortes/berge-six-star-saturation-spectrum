import CampaignII.BergeBottomSeed1
import CampaignII.BergeBottomSeed2
import CampaignII.BergeBottomSeed3
import CampaignII.BergeBottomSeed4
import CampaignII.BergeBottomSeed5
import CampaignII.BergeBottomSeed6
import CampaignII.BergeBottomSeed7
import CampaignII.BergeBottomSeed8
import CampaignII.BergeBottomSeed9

namespace CampaignII.Berge.Positive

theorem bottomSeeds : BottomSeeds := by
  intro b hb
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases hb' with h | h | h | h | h | h | h | h | h | h <;> subst b
  · exact ⟨bottom_zero_three, bottom_zero_four⟩
  · exact ⟨bottom_seed_1_3, bottom_seed_1_4⟩
  · exact ⟨bottom_seed_2_3, bottom_seed_2_4⟩
  · exact ⟨bottom_seed_3_3, bottom_seed_3_4⟩
  · exact ⟨bottom_seed_4_4, bottom_seed_4_5⟩
  · exact ⟨bottom_seed_5_4, bottom_seed_5_5⟩
  · exact ⟨bottom_seed_6_4, bottom_seed_6_5⟩
  · exact ⟨bottom_seed_7_4, bottom_seed_7_5⟩
  · exact ⟨bottom_seed_8_4, bottom_seed_8_5⟩
  · exact ⟨bottom_seed_9_4, bottom_seed_9_5⟩

#print axioms bottomSeeds

end CampaignII.Berge.Positive
