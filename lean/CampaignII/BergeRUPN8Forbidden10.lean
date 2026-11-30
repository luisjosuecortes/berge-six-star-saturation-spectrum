import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows10 : List (Rule 8 × Clause) := [
(⟨29360142, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 5), (0, 1, 3), (1, 2, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0326),
(⟨46137358, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 4), (1, 2, 5), (0, 1, 3), (1, 2, 4), (0, 1, 5), (1, 2, 7)]⟩⟩, n8t0C0327),
(⟨35184384672192, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (1, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0333),
(⟨54525966, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 2, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0334),
(⟨88080398, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 4), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0335),
(⟨104857614, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 4), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 2, 7)]⟩⟩, n8t0C0351)
]

theorem n8t0ForbiddenRows10_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows10 = true := by rfl

theorem n8t0ForbiddenRows10_project :
    n8t0ForbiddenRows10.map Prod.snd = (n8t0B10.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB10_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B10.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows10_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows10 n8t0ForbiddenRows10_checked F hF hI a ha

#print axioms n8t0ForbiddenRows10_checked
#print axioms n8t0ForbiddenRows10_project
#print axioms n8t0ForbiddenB10_sat
end CampaignII.Berge.RUP
