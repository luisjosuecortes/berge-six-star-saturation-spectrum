import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows15 : List (Rule 8 × Clause) := [
(⟨17733517326, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 5), (1, 2, 6), (0, 1, 3), (0, 1, 4), (1, 5, 7), (1, 3, 7)]⟩⟩, n8t0C0481),
(⟨35450257422, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 6), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0482),
(⟨10754195470, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 5), (1, 2, 6), (0, 1, 3), (0, 1, 4), (1, 5, 6), (1, 4, 6)]⟩⟩, n8t0C0483),
(⟨35253108343232, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 6), (2, 3, 4), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0491),
(⟨35321827819968, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 6), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0494),
(⟨9070987706816, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 5), (1, 2, 6), (0, 2, 3), (0, 2, 4), (2, 5, 6), (2, 3, 6)]⟩⟩, n8t0C0497),
(⟨36283900494272, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 6), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0501),
(⟨34460401678, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0504),
(⟨4462739470, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 3), (1, 2, 7), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 4, 7)]⟩⟩, n8t0C0506),
(⟨34527510542, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0507),
(⟨4596957198, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 3, 6)]⟩⟩, n8t0C0510)
]

theorem n8t0ForbiddenRows15_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows15 = true := by rfl

theorem n8t0ForbiddenRows15_project :
    n8t0ForbiddenRows15.map Prod.snd = (n8t0B15.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB15_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B15.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows15_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows15 n8t0ForbiddenRows15_checked F hF hI a ha

#print axioms n8t0ForbiddenRows15_checked
#print axioms n8t0ForbiddenRows15_project
#print axioms n8t0ForbiddenB15_sat
end CampaignII.Berge.RUP
