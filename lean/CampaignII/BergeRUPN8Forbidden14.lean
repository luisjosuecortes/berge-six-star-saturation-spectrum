import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows14 : List (Rule 8 × Clause) := [
(⟨4672932807104, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (2, 4, 7), (0, 2, 5), (2, 3, 6)]⟩⟩, n8t0C0449),
(⟨36283892105664, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0455),
(⟨117440526, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0456),
(⟨184549390, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0457),
(⟨318767118, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0458),
(⟨2197815310, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 4, 6), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0461),
(⟨4345298958, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0462),
(⟨34443624462, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 6), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0467),
(⟨4445962254, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 6), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 4, 7)]⟩⟩, n8t0C0469),
(⟨34510733326, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 6), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0470),
(⟨4580179982, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 6), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 3, 6)]⟩⟩, n8t0C0473),
(⟨34644951054, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 6), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0476)
]

theorem n8t0ForbiddenRows14_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows14 = true := by rfl

theorem n8t0ForbiddenRows14_project :
    n8t0ForbiddenRows14.map Prod.snd = (n8t0B14.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB14_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B14.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows14_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows14 n8t0ForbiddenRows14_checked F hF hI a ha

#print axioms n8t0ForbiddenRows14_checked
#print axioms n8t0ForbiddenRows14_project
#print axioms n8t0ForbiddenB14_sat
end CampaignII.Berge.RUP
