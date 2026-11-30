import CampaignII.BergeForbiddenCNF
import CampaignII.BergeLocalObstructionSubtree8
import CampaignII.BergeRUPN8CoreInput

/-! Concrete root semantics for the retained forbidden input clauses.
The per-block modules check literal witness/projection rows against the
existing RUP input clauses, independently of the external generator. -/
namespace CampaignII.Berge.RUP
open Finset Std.Sat LocalObstruction
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem n8t0_forbidden_range_ok :
    optionalRangeCheck 56 72057594035830784 21 35 = true := by rfl

def n8t0ForbiddenRowsCheck (rows : List (Rule 8 × Clause)) : Bool :=
  rows.all fun p => forbiddenProjectionCheck subtree8Codes 9 39374
    72057594035830784 21 p.1 p.2

theorem n8t0_forbidden_rows_sat (rows : List (Rule 8 × Clause))
    (hc : n8t0ForbiddenRowsCheck rows = true)
    (F : Finset (Fin 56)) (hF : StarFreeModel subtree8Codes 9 19 F)
    (hI : maskSet 56 39374 ⊆ F) (a : ℕ → Bool)
    (ha : ∀ v < 35, a v = optionalAssignment 21 35 F v) :
    CNF.eval a (rows.map Prod.snd) = true := by
  apply List.all_eq_true.mpr
  intro c hmem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
  have hr := List.all_eq_true.mp hc p hp
  exact forbiddenProjectionCheck_sound subtree8Codes subtree8Codes_inj
    F hF 39374 72057594035830784 21 35 p.1 p.2 hr hI
    n8t0_forbidden_range_ok a ha

#print axioms n8t0_forbidden_range_ok
#print axioms n8t0_forbidden_rows_sat
end CampaignII.Berge.RUP
