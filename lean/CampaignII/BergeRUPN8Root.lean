import CampaignII.BergeRUPN8Derive18

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

/-- No Boolean assignment satisfies the retained input clauses. -/
theorem n8t0_core_unsat : CNF.Unsat n8t0CoreCNF := by
  intro a
  cases he : CNF.eval a n8t0CoreCNF
  · rfl
  · have hf : n8t0C1511.eval a = true := n8t0S1511 a he
    change false = true at hf
    contradiction

/-- The exact original 1152-clause DIMACS CNF is unsatisfiable. -/
theorem n8t0_full_unsat : CNF.Unsat n8t0FullCNF := by
  intro a
  cases he : CNF.eval a n8t0FullCNF
  · rfl
  · have hc : CNF.eval a n8t0CoreCNF = true :=
      List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp he c (n8t0_core_subset_full hc))
    have hn := n8t0_core_unsat a
    rw [hc] at hn
    contradiction
#print axioms n8t0_core_unsat
#print axioms n8t0_full_unsat
end CampaignII.Berge.RUP
