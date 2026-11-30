import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows13 : List (Rule 8 × Clause) := [
(⟨34435235854, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0428),
(⟨34502344718, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0431),
(⟨34636562446, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0435),
(⟨34904997902, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 3, 7), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0439),
(⟨35441868814, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 5), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0440),
(⟨35253099954624, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 4), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0443),
(⟨35321819431360, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0446)
]

theorem n8t0ForbiddenRows13_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows13 = true := by rfl

theorem n8t0ForbiddenRows13_project :
    n8t0ForbiddenRows13.map Prod.snd = (n8t0B13.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB13_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B13.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows13_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows13 n8t0ForbiddenRows13_checked F hF hI a ha

#print axioms n8t0ForbiddenRows13_checked
#print axioms n8t0ForbiddenRows13_project
#print axioms n8t0ForbiddenB13_sat
end CampaignII.Berge.RUP
