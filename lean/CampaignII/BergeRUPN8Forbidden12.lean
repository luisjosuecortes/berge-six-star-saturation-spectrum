import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows12 : List (Rule 8 × Clause) := [
(⟨35321815237056, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0385),
(⟨36283887911360, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0394),
(⟨58720270, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 5), (1, 2, 7), (0, 1, 3), (0, 1, 4), (1, 2, 5), (1, 2, 6)]⟩⟩, n8t0C0395),
(⟨92274702, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0396),
(⟨159383566, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0397),
(⟨293601294, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 2, 6)]⟩⟩, n8t0C0398),
(⟨109051918, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 5), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 2, 7)]⟩⟩, n8t0C0412),
(⟨176160782, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 5), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 2, 7)]⟩⟩, n8t0C0413),
(⟨310378510, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 5), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 2, 7)]⟩⟩, n8t0C0414)
]

theorem n8t0ForbiddenRows12_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows12 = true := by rfl

theorem n8t0ForbiddenRows12_project :
    n8t0ForbiddenRows12.map Prod.snd = (n8t0B12.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB12_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B12.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows12_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows12 n8t0ForbiddenRows12_checked F hF hI a ha

#print axioms n8t0ForbiddenRows12_checked
#print axioms n8t0ForbiddenRows12_project
#print axioms n8t0ForbiddenB12_sat
end CampaignII.Berge.RUP
