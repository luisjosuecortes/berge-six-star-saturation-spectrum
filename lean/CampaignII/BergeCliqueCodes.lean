import CampaignII.BergeLocalObstructionSubtree8

namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def clique9CodesList : List (Code 9) := [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 1, 7), (0, 1, 8), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 2, 7), (0, 2, 8), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 3, 7), (0, 3, 8), (0, 4, 5), (0, 4, 6), (0, 4, 7), (0, 4, 8), (0, 5, 6), (0, 5, 7), (0, 5, 8), (0, 6, 7), (0, 6, 8), (0, 7, 8), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 3, 7), (1, 3, 8), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 6, 7), (1, 6, 8), (1, 7, 8), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 3, 8), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 4, 8), (2, 5, 6), (2, 5, 7), (2, 5, 8), (2, 6, 7), (2, 6, 8), (2, 7, 8), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 4, 8), (3, 5, 6), (3, 5, 7), (3, 5, 8), (3, 6, 7), (3, 6, 8), (3, 7, 8), (4, 5, 6), (4, 5, 7), (4, 5, 8), (4, 6, 7), (4, 6, 8), (4, 7, 8), (5, 6, 7), (5, 6, 8), (5, 7, 8), (6, 7, 8)]
def clique9Codes (i : Fin 84) : Code 9 := clique9CodesList.get ⟨i.val, by simpa only [clique9CodesList,List.length_cons,List.length_nil] using i.isLt⟩
theorem clique9CodesList_nodup : clique9CodesList.Nodup := by decide
theorem clique9Codes_sorted : ∀ i, Sorted (clique9Codes i) := by decide
theorem clique9Codes_inj : Function.Injective (fun i => decode (clique9Codes i)) := by
  intro i j h
  have he := decode_injective (clique9Codes_sorted i) (clique9Codes_sorted j) h
  unfold clique9Codes at he
  exact Fin.ext (congrArg Fin.val (clique9CodesList_nodup.get_inj_iff.mp he))

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.clique9Codes_inj
