import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows16 : List (Rule 8 × Clause) := [
(⟨17750294542, 1, some ⟨![0, 2, 3, 4, 5, 7], ![(0, 1, 5), (1, 2, 7), (0, 1, 3), (0, 1, 4), (1, 5, 7), (1, 3, 7)]⟩⟩, n8t0C0517),
(⟨34930163726, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 7), (1, 3, 7), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0518),
(⟨35467034638, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0519),
(⟨10770972686, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 5), (1, 2, 7), (0, 1, 3), (0, 1, 4), (1, 5, 6), (1, 4, 6)]⟩⟩, n8t0C0520),
(⟨38688260110, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 7), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 6, 7)]⟩⟩, n8t0C0524),
(⟨51573161998, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 5), (1, 2, 7), (0, 1, 3), (0, 1, 4), (1, 5, 7), (1, 6, 7)]⟩⟩, n8t0C0525),
(⟨35253125120448, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 7), (2, 3, 4), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0528),
(⟨35321844597184, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 7), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0531),
(⟨9071004484032, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 5), (1, 2, 7), (0, 2, 3), (0, 2, 4), (2, 5, 6), (2, 3, 6)]⟩⟩, n8t0C0534),
(⟨36283917271488, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 7), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩, n8t0C0538),
(⟨36641439758, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 4, 6), (1, 6, 7)]⟩⟩, n8t0C0540),
(⟨35701915662, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 3, 6), (1, 6, 7)]⟩⟩, n8t0C0541),
(⟨36775657486, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 6), (0, 1, 5), (1, 3, 6), (1, 6, 7)]⟩⟩, n8t0C0543)
]

theorem n8t0ForbiddenRows16_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows16 = true := by rfl

theorem n8t0ForbiddenRows16_project :
    n8t0ForbiddenRows16.map Prod.snd = (n8t0B16.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB16_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B16.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows16_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows16 n8t0ForbiddenRows16_checked F hF hI a ha

#print axioms n8t0ForbiddenRows16_checked
#print axioms n8t0ForbiddenRows16_project
#print axioms n8t0ForbiddenB16_sat
end CampaignII.Berge.RUP
