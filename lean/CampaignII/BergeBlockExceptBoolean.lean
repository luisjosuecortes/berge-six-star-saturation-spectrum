import CampaignII.BergeBlockBoolean
import CampaignII.BergeDeficientPadding

/-! Finite block certificates when at most two vertices are exceptional. -/

namespace CampaignII.Berge.BlockBoolean.Certificate

open Padding BlockCertificate Finset

variable {n : ℕ}

private instance (E : Hypergraph (Fin n)) (v : Fin n) (w : FiveWitness (Fin n)) :
    Decidable (w.Valid E v) := by
  unfold FiveWitness.Valid Function.Injective
  infer_instance

def fiveExceptCheck (c : Certificate n) (D : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun v =>
    if v ∈ D then true else decide ((c.five v).Valid c.graph v)

structure ExceptChecked (c : Certificate n) (D : Finset (Fin n)) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveExceptCheck D = true
  cross : c.crossCheck = true
  unique : c.uniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

theorem fullExcept_sound (c : Certificate n) (D : Finset (Fin n))
    (h : c.fiveExceptCheck D = true) : FullExcept c.graph D := by
  intro v hv
  have h' := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [if_neg hv] at h'
  exact ⟨c.five v, of_decide_eq_true h'⟩

theorem sound_except (c : Certificate n) (D : Finset (Fin n))
    (hD : D.card ≤ 2) (h : c.ExceptChecked D) :
    BergeSixStarSaturated c.graph ∧ FullExcept c.graph D := by
  have hfull := fullExcept_sound c D h.five
  exact ⟨saturated_of_local_except c.graph c.block D hD
    (uniform_sound c h.uniform) (free_sound c h.covers)
    hfull (crossUnique_sound c h.unique) (crossThird_sound c h.uniform h.cross)
    (inside_sound c h.membership h.coverage h.inside), hfull⟩

#print axioms sound_except

end CampaignII.Berge.BlockBoolean.Certificate
