import CampaignII.BergeSpectrumTwoObligations
import CampaignII.BergeCanonicalRootMasks
import CampaignII.BergeN8T0LiteralRoot
import CampaignII.BergeCliqueRoot1Chunk18
import CampaignII.BergeCliqueRoot2Chunk37

/-! Exhaust the three canonical literal root patterns for (8,19).
The first root uses a pure-kernel RUP proof and the other two use
checked clique-cover trees. Every required obstruction is an actual
StarFreeModel contradiction. -/
namespace CampaignII.Berge
open Finset LocalObstruction
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem spectrum_eight_nineteen_impossible : ¬ ArbitraryRealized 8 19 := by
  rintro ⟨E,hs,hm⟩
  obtain ⟨t,F,hF,hI,hA⟩ := small_target8_exact_masks E hs hm
  fin_cases t
  · exact RUP.n8t0_excluded F hF hI hA
  · exact cliqueRoot1_excluded F hF hI hA
  · exact cliqueRoot2_excluded F hF hI hA

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_eight_nineteen_impossible
