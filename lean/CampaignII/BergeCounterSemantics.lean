import CampaignII.BergeRUPChecker

/-! A pure-kernel semantic bridge for the backward sequential threshold
counter used in the finite Berge obstruction certificates. The arbitrary
layout and every counter row are checked explicitly. No SAT solver or
native evaluation is an assumption of these theorems. -/
namespace CampaignII.Berge.RUP
open Std.Sat Finset

def prefixCount (a : Nat → Bool) (i : Nat) : Nat :=
  ((Finset.range i).filter fun v => a v = true).card

theorem prefixCount_le (a : Nat → Bool) (i : Nat) :
    prefixCount a i ≤ i := by
  unfold prefixCount
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

theorem prefixCount_succ (a : Nat → Bool) (i : Nat) :
    prefixCount a (i+1) = prefixCount a i + (if a i then 1 else 0) := by
  unfold prefixCount
  rw [Finset.range_succ, Finset.filter_insert]
  have hn : i ∉ (Finset.range i).filter (fun v => a v = true) := by simp
  cases h : a i <;> simp [h,Finset.card_insert_of_not_mem hn]

/-- The first count variables encode optional edges. The remaining
variables refer to a checked finite list of pairs (prefix length, threshold). -/
def counterAssignment (count : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (v : Nat) : Bool :=
  if v < count then a v
  else match states[v-count]? with
       | none => false
       | some (i,j) => decide (j ≤ prefixCount a i)

def IsState (count : Nat) (states : List (Nat × Nat)) (v i j : Nat) : Prop :=
  count ≤ v ∧ states[v-count]? = some (i,j)

instance (count : Nat) (states : List (Nat × Nat)) (v i j : Nat) :
    Decidable (IsState count states v i j) := by unfold IsState; infer_instance

theorem counterAssignment_edge (count : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (v : Nat) (hv : v < count) :
    counterAssignment count states a v = a v := by simp [counterAssignment,hv]

theorem counterAssignment_state (count : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (v i j : Nat) (h : IsState count states v i j) :
    counterAssignment count states a v = decide (j ≤ prefixCount a i) := by
  unfold counterAssignment
  rw [if_neg (Nat.not_lt.mpr h.1),h.2]

/-- An absent predecessor is legal only when its threshold exceeds its
prefix length. This handles the diagonal of the triangular counter. -/
def PrevValid (count : Nat) (states : List (Nat × Nat))
    (p : Option Nat) (i j : Nat) : Prop :=
  match p with
  | none => i < j
  | some v => IsState count states v i j

instance (count : Nat) (states : List (Nat × Nat)) (p : Option Nat) (i j : Nat) :
    Decidable (PrevValid count states p i j) := by cases p <;> unfold PrevValid <;> infer_instance

def prevLits (p : Option Nat) : Clause := p.toList.map (fun v => (v,true))

theorem prevLits_sound (count : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (p : Option Nat) (i j : Nat)
    (h : PrevValid count states p i j) (hj : j ≤ prefixCount a i) :
    (prevLits p).eval (counterAssignment count states a) = true := by
  cases p with
  | none =>
    have hb := prefixCount_le a i
    change i<j at h
    omega
  | some v =>
    have he := counterAssignment_state count states a v i j h
    simp [prevLits,CNF.Clause.eval,he,hj]

/-- Exactly the three types of threshold clauses in the stored CNF:
s(i+1,j) implies (s(i,j) or x_i);
s(i+1,j) implies (s(i,j) or s(i,j−1)) for j>1;
the final unit threshold. -/
inductive CounterRow where
  | stepX (s : Nat) (p : Option Nat) (i j : Nat)
  | stepY (s : Nat) (p : Option Nat) (q i j : Nat)
  | goal (s : Nat)
  deriving Repr

def CounterRow.clause : CounterRow → Clause
  | .stepX s p i _ => [(s,false)] ++ prevLits p ++ [(i,true)]
  | .stepY s p q _ _ => [(s,false)] ++ prevLits p ++ [(q,true)]
  | .goal s => [(s,true)]

def CounterRow.Valid (count k : Nat) (states : List (Nat × Nat)) :
    CounterRow → Prop
  | .stepX s p i j => i < count ∧ 0 < j ∧
      IsState count states s (i+1) j ∧ PrevValid count states p i j
  | .stepY s p q i j => i < count ∧ 1 < j ∧
      IsState count states s (i+1) j ∧ PrevValid count states p i j ∧
      IsState count states q i (j-1)
  | .goal s => IsState count states s count k

instance (count k : Nat) (states : List (Nat × Nat)) (r : CounterRow) :
    Decidable (r.Valid count k states) := by cases r <;> unfold CounterRow.Valid <;> infer_instance

theorem CounterRow.sound (count k : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (hk : k ≤ prefixCount a count)
    (r : CounterRow) (hr : r.Valid count k states) :
    r.clause.eval (counterAssignment count states a) = true := by
  cases r with
  | stepX s p i j =>
    obtain ⟨hi,hj,hs,hp⟩ := hr
    have hsem := counterAssignment_state count states a s (i+1) j hs
    have hx := counterAssignment_edge count states a i hi
    by_cases hnow : j ≤ prefixCount a (i+1)
    · by_cases hprev : j ≤ prefixCount a i
      · have h := prevLits_sound count states a p i j hp hprev
        simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow,
          show (prevLits p).any (fun x => counterAssignment count states a x.1 == x.2) = true from h]
      · have htrue : a i = true := by
          rw [prefixCount_succ] at hnow
          cases he : a i <;> simp [he] at hnow ⊢ <;> omega
        simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow,hx,htrue]
    · simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow]
  | stepY s p q i j =>
    obtain ⟨hi,hj,hs,hp,hq⟩ := hr
    have hsem := counterAssignment_state count states a s (i+1) j hs
    have hqs := counterAssignment_state count states a q i (j-1) hq
    by_cases hnow : j ≤ prefixCount a (i+1)
    · by_cases hprev : j ≤ prefixCount a i
      · have h := prevLits_sound count states a p i j hp hprev
        simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow,
          show (prevLits p).any (fun x => counterAssignment count states a x.1 == x.2) = true from h]
      · have hprevlow : j-1 ≤ prefixCount a i := by
          rw [prefixCount_succ] at hnow
          cases he : a i <;> simp [he] at hnow <;> omega
        simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow,hqs,hprevlow]
    · simp [CounterRow.clause,CNF.Clause.eval,List.any_append,hsem,hnow]
  | goal s =>
    have hs := counterAssignment_state count states a s count k hr
    simp [CounterRow.clause,CNF.Clause.eval,hs,hk]

theorem counterRows_sound (count k : Nat) (states : List (Nat × Nat))
    (a : Nat → Bool) (hk : k ≤ prefixCount a count) (rows : List CounterRow)
    (hr : rows.all (fun r => decide (r.Valid count k states)) = true) :
    CNF.eval (counterAssignment count states a) (rows.map CounterRow.clause) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hc
  exact r.sound count k states a hk (of_decide_eq_true (List.all_eq_true.mp hr r hr'))

end CampaignII.Berge.RUP
#print axioms CampaignII.Berge.RUP.CounterRow.sound
#print axioms CampaignII.Berge.RUP.counterRows_sound
