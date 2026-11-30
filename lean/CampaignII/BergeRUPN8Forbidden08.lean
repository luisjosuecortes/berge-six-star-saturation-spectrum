import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows08 : List (Rule 8 × Clause) := [

]

theorem n8t0ForbiddenRows08_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows08 = true := by rfl

theorem n8t0ForbiddenRows08_project :
    n8t0ForbiddenRows08.map Prod.snd = (n8t0B08.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB08_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B08.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows08_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows08 n8t0ForbiddenRows08_checked F hF hI a ha

#print axioms n8t0ForbiddenRows08_checked
#print axioms n8t0ForbiddenRows08_project
#print axioms n8t0ForbiddenB08_sat
end CampaignII.Berge.RUP
