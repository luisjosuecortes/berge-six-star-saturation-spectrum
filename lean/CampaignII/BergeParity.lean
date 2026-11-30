import CampaignII.BergeDegreeNine

/-! The handshake parity identity, for finite symmetric irreflexive
relations represented by an actual finite set of vertices. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem symmetric_relation_even_degree_sum (s : Finset V)
    (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ a b, R a b ↔ R b a) (hirr : ∀ a, ¬ R a a) :
    ∃ k : ℕ, (∑ a ∈ s, (s.filter (R a)).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    let c := (s.filter (R a)).card
    have hself : ((insert a s).filter (R a)).card = c := by
      simp [Finset.filter_insert, hirr a,c]
    have hother (b : V) :
        ((insert a s).filter (R b)).card =
          (s.filter (R b)).card + (if R a b then 1 else 0) := by
      by_cases hr : R a b
      · have hr' := (hsym a b).mp hr
        have hna : a ∉ s.filter (R b) := fun h => ha (Finset.mem_filter.mp h).1
        simp [Finset.filter_insert,hr,hr',Finset.card_insert_of_not_mem hna]
      · have hr' : ¬ R b a := fun h => hr ((hsym a b).mpr h)
        simp [Finset.filter_insert,hr,hr']
    have hc : (∑ b ∈ s, (if R a b then 1 else 0 : ℕ)) = c := by
      rw [← Finset.sum_filter]
      simp [c]
    refine ⟨k+c,?_⟩
    rw [Finset.sum_insert ha,hself]
    have hsum : (∑ b ∈ s, ((insert a s).filter (R b)).card) =
        ∑ b ∈ s, ((s.filter (R b)).card + (if R a b then 1 else 0 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact hother b
    rw [hsum,Finset.sum_add_distrib,hk,hc]
    omega

#print axioms symmetric_relation_even_degree_sum
end CampaignII.Berge
