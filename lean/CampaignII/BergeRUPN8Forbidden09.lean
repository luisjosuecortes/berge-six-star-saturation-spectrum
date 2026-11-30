import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows09 : List (Rule 8 × Clause) := [
(⟨36283885814208, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 3), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0319)
]

theorem n8t0ForbiddenRows09_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows09 = true := by rfl

theorem n8t0ForbiddenRows09_project :
    n8t0ForbiddenRows09.map Prod.snd = (n8t0B09.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB09_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B09.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows09_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows09 n8t0ForbiddenRows09_checked F hF hI a ha

#print axioms n8t0ForbiddenRows09_checked
#print axioms n8t0ForbiddenRows09_project
#print axioms n8t0ForbiddenB09_sat
end CampaignII.Berge.RUP
