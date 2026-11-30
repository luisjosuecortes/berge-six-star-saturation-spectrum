import CampaignII.BergeRUPN8ForbiddenBase

namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction BlockNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0ForbiddenRows00 : List (Rule 8 × Clause) := [
(⟨270538818, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩, n8t0C0001),
(⟨538974274, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩, n8t0C0002),
(⟨274880010306, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩, n8t0C0003),
(⟨549757917250, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 3, 4), (0, 3, 5), (2, 3, 7)]⟩⟩, n8t0C0004),
(⟨2151712900, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 2, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (1, 4, 6)]⟩⟩, n8t0C0010),
(⟨4299196548, 4, some ⟨![0, 1, 2, 3, 5, 7], ![(0, 1, 4), (1, 2, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (1, 4, 7)]⟩⟩, n8t0C0011),
(⟨2199027484804, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 2, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (2, 4, 6)]⟩⟩, n8t0C0012),
(⟨4398050740356, 4, some ⟨![0, 1, 2, 3, 5, 7], ![(0, 1, 4), (1, 2, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (2, 4, 7)]⟩⟩, n8t0C0013),
(⟨18014398513711236, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 2, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩, n8t0C0018),
(⟨8598360328, 5, some ⟨![0, 1, 2, 3, 4, 6], ![(0, 1, 5), (1, 2, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (1, 5, 6)]⟩⟩, n8t0C0019),
(⟨17188294920, 5, some ⟨![0, 1, 2, 3, 4, 7], ![(0, 1, 5), (1, 2, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (1, 5, 7)]⟩⟩, n8t0C0020),
(⟨8796101447944, 5, some ⟨![0, 1, 2, 3, 4, 6], ![(0, 1, 5), (1, 2, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (2, 5, 6)]⟩⟩, n8t0C0021),
(⟨17592194470152, 5, some ⟨![0, 1, 2, 3, 4, 7], ![(0, 1, 5), (1, 2, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (2, 5, 7)]⟩⟩, n8t0C0022),
(⟨36028797027389704, 5, some ⟨![0, 1, 2, 3, 4, 6], ![(0, 1, 5), (1, 2, 5), (0, 2, 5), (0, 3, 5), (0, 4, 5), (5, 6, 7)]⟩⟩, n8t0C0027),
(⟨335550530, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 3, 4), (0, 2, 3), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩, n8t0C0028),
(⟨603985986, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 3, 4), (0, 2, 3), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩, n8t0C0029),
(⟨2214627460, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (1, 4, 6)]⟩⟩, n8t0C0030),
(⟨4362111108, 4, some ⟨![0, 1, 2, 3, 5, 7], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (0, 3, 4), (0, 4, 5), (1, 4, 7)]⟩⟩, n8t0C0031),
(⟨274945022018, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 3, 4), (0, 2, 3), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩, n8t0C0032)
]

theorem n8t0ForbiddenRows00_checked : n8t0ForbiddenRowsCheck n8t0ForbiddenRows00 = true := by rfl

theorem n8t0ForbiddenRows00_project :
    n8t0ForbiddenRows00.map Prod.snd = (n8t0B00.filter Prod.fst).map Prod.snd := by rfl

theorem n8t0ForbiddenB00_sat
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a ((n8t0B00.filter Prod.fst).map Prod.snd) = true := by
  rw [← n8t0ForbiddenRows00_project]
  exact n8t0_forbidden_rows_sat n8t0ForbiddenRows00 n8t0ForbiddenRows00_checked F hF hI a ha

#print axioms n8t0ForbiddenRows00_checked
#print axioms n8t0ForbiddenRows00_project
#print axioms n8t0ForbiddenB00_sat
end CampaignII.Berge.RUP
