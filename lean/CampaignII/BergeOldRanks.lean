import CampaignII.BergeDeficientPadding
import Mathlib.Data.List.FinRange

/-! Full five-witnesses on the already verified old bases; their saturation
theorems are reused unchanged. -/
namespace CampaignII.Berge.Positive
open Padding BlockCertificate Finset
set_option maxRecDepth 10000

private instance (E : Hypergraph (Fin 12)) (v : Fin 12) (w : FiveWitness (Fin 12)) :
    Decidable (w.Valid E v) := by
  unfold FiveWitness.Valid Function.Injective
  infer_instance

private theorem old_full_except (E : Hypergraph (Fin 12)) (D : Finset (Fin 12))
    (W : Fin 12 → FiveWitness (Fin 12))
    (h : (List.finRange 12).all (fun v => if v ∈ D then true else decide ((W v).Valid E v)) = true) :
    FullExcept E D := by
  intro v hv
  have h' := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [if_neg hv] at h'
  exact ⟨W v,of_decide_eq_true h'⟩

def oldWitness9 : Fin 12 → FiveWitness (Fin 12) := ![⟨![1, 2, 3, 4, 5], ![{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 2, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 1, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}]⟩, ⟨![0, 1, 2, 4, 5], ![{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}]⟩, ⟨![0, 1, 2, 3, 5], ![{0, 1, 4}, {1, 2, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5}]⟩, ⟨![0, 1, 2, 3, 10], ![{0, 4, 5}, {0, 1, 5}, {0, 2, 5}, {0, 3, 5}, {5, 10, 11}]⟩, ⟨![7, 8, 9, 10, 11], ![{6, 7, 8}, {6, 8, 9}, {6, 7, 9}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![6, 8, 9, 10, 11], ![{6, 7, 8}, {7, 8, 9}, {6, 7, 9}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![6, 7, 9, 10, 11], ![{6, 7, 8}, {7, 8, 9}, {6, 8, 9}, {6, 8, 10}, {6, 8, 11}]⟩, ⟨![6, 7, 8, 10, 11], ![{6, 7, 9}, {7, 8, 9}, {6, 8, 9}, {6, 9, 10}, {6, 9, 11}]⟩, ⟨![5, 6, 7, 8, 9], ![{5, 10, 11}, {6, 7, 10}, {7, 8, 10}, {6, 8, 10}, {6, 9, 10}]⟩, ⟨![5, 6, 7, 8, 9], ![{5, 10, 11}, {6, 7, 11}, {7, 8, 11}, {6, 8, 11}, {6, 9, 11}]⟩]
theorem old_except_9 : ExceptRealized 2 31 0 := by
  refine ⟨Coded.graph Coded.Deficit9.E.toFinset, ∅,
    Coded.Deficit9.saturated, Coded.Deficit9.edge_count, by decide, ?_⟩
  exact old_full_except _ _ oldWitness9 (by decide)

#print axioms old_except_9

def oldWitness11 : Fin 12 → FiveWitness (Fin 12) := ![⟨![1, 2, 3, 4, 5], ![{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 2, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 1, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}]⟩, ⟨![0, 1, 2, 4, 5], ![{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}]⟩, ⟨![0, 1, 2, 3, 6], ![{0, 1, 4}, {1, 2, 4}, {0, 2, 4}, {0, 3, 4}, {4, 6, 7}]⟩, ⟨![0, 1, 2, 3, 8], ![{0, 1, 5}, {1, 2, 5}, {0, 2, 5}, {0, 3, 5}, {5, 8, 9}]⟩, ⟨![4, 7, 8, 10, 11], ![{4, 6, 7}, {6, 7, 8}, {6, 8, 10}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![4, 6, 8, 10, 11], ![{4, 6, 7}, {6, 7, 8}, {7, 8, 10}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![5, 6, 7, 10, 11], ![{5, 8, 9}, {6, 7, 8}, {7, 8, 10}, {6, 8, 10}, {6, 8, 11}]⟩, ⟨fun _ => 0, fun _ => ∅⟩, ⟨![6, 7, 8, 9, 11], ![{6, 7, 10}, {7, 8, 10}, {6, 8, 10}, {9, 10, 11}, {6, 10, 11}]⟩, ⟨![6, 7, 8, 9, 10], ![{6, 7, 11}, {7, 8, 11}, {6, 8, 11}, {9, 10, 11}, {6, 10, 11}]⟩]
theorem old_except_11 : ExceptRealized 2 29 1 := by
  refine ⟨Coded.graph Coded.Deficit11.E.toFinset, {9},
    Coded.Deficit11.saturated, Coded.Deficit11.edge_count, by decide, ?_⟩
  exact old_full_except _ _ oldWitness11 (by decide)

#print axioms old_except_11

def oldWitness12 : Fin 12 → FiveWitness (Fin 12) := ![⟨![1, 2, 3, 4, 5], ![{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 2, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}]⟩, ⟨![0, 1, 3, 4, 5], ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}]⟩, ⟨![0, 1, 2, 4, 5], ![{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}]⟩, ⟨![0, 1, 2, 3, 9], ![{0, 1, 4}, {1, 2, 4}, {0, 2, 4}, {0, 3, 4}, {4, 9, 10}]⟩, ⟨![0, 1, 2, 3, 9], ![{0, 1, 5}, {1, 2, 5}, {0, 2, 5}, {0, 3, 5}, {5, 9, 10}]⟩, ⟨![7, 8, 9, 10, 11], ![{6, 7, 8}, {6, 8, 9}, {6, 7, 9}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![6, 8, 9, 10, 11], ![{6, 7, 8}, {7, 8, 9}, {6, 7, 9}, {6, 7, 10}, {6, 7, 11}]⟩, ⟨![6, 7, 9, 10, 11], ![{6, 7, 8}, {7, 8, 9}, {6, 8, 9}, {6, 8, 10}, {6, 8, 11}]⟩, ⟨![4, 5, 6, 7, 8], ![{4, 9, 10}, {5, 9, 10}, {6, 7, 9}, {7, 8, 9}, {6, 8, 9}]⟩, ⟨![4, 5, 6, 7, 8], ![{4, 9, 10}, {5, 9, 10}, {6, 7, 10}, {7, 8, 10}, {6, 8, 10}]⟩, ⟨fun _ => 0, fun _ => ∅⟩]
theorem old_except_12 : ExceptRealized 2 28 1 := by
  refine ⟨Coded.graph Coded.Deficit12.E.toFinset, {11},
    Coded.Deficit12.saturated, Coded.Deficit12.edge_count, by decide, ?_⟩
  exact old_full_except _ _ oldWitness12 (by decide)

#print axioms old_except_12

end CampaignII.Berge.Positive
