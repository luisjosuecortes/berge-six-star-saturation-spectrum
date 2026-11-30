import CampaignII.BergeCoded
import Mathlib.Data.List.FinRange

/-! Boolean reflection for the coded Berge certificates. The computation
traverses lists of numeric triples and bounded lists of indices. Finsets
and graph-level propositions are used only in the soundness theorems. -/

namespace CampaignII.Berge.Coded

/-- Sortedness tested by two comparisons of vertex numbers. -/
def sortedB (c : Code) : Bool :=
  decide (c.1 < c.2.1) && decide (c.2.1 < c.2.2)

@[simp] theorem sortedB_eq_true (c : Code) : sortedB c = true ↔ Sorted c := by
  simp [sortedB, Sorted]

/-- Numeric incidence, without constructing a decoded edge. -/
def hasB (v : V) (c : Code) : Bool :=
  (v == c.1) || ((v == c.2.1) || (v == c.2.2))

@[simp] theorem hasB_eq_true (v : V) (c : Code) : hasB v c = true ↔ Has v c := by
  simp [hasB, Has]

private theorem contains_code (E : List Code) (c : Code) :
    E.contains c = true ↔ c ∈ E.toFinset := by
  simp

/-- Check distinct leaves and distinct edge codes for two indices. -/
private def Witness.checkPair (w : Witness) (i j : Fin 6) : Bool :=
  (i == j) || (!(w.leaf i == w.leaf j) && !(w.edge i == w.edge j))

/-- Check the sortedness, incidence and availability of one witness edge. -/
private def Witness.checkRow (E : List Code) (e : Code) (w : Witness)
    (i : Fin 6) : Bool :=
  sortedB (w.edge i) &&
    (!(w.leaf i == w.center) &&
      (((w.edge i == e) || E.contains (w.edge i)) &&
        (hasB w.center (w.edge i) && hasB (w.leaf i) (w.edge i))))

/-- The computational predicate does not construct any proof of a universal
proposition, does not decode any edge and never converts E to a Finset. -/
def Witness.check (E : List Code) (e : Code) (w : Witness) : Bool :=
  (List.finRange 6).all (fun i =>
    (List.finRange 6).all (fun j => w.checkPair i j)) &&
  (List.finRange 6).all (fun i => w.checkRow E e i)

theorem Witness.check_sound (E : List Code) (e : Code) (w : Witness)
    (hc : w.check E e = true) : w.ValidAfter E.toFinset e := by
  have hs := Bool.and_eq_true_iff.mp hc
  have hp (i j : Fin 6) :
      i = j ∨ (w.leaf i ≠ w.leaf j ∧ w.edge i ≠ w.edge j) := by
    have h := List.all_eq_true.mp
      (List.all_eq_true.mp hs.1 i (List.mem_finRange i))
      j (List.mem_finRange j)
    simpa [Witness.checkPair] using h
  refine ⟨?_, ?_, ?_⟩
  · intro i j heq
    rcases hp i j with h | h
    · exact h
    · exact False.elim (h.1 heq)
  · intro i j heq
    rcases hp i j with h | h
    · exact h
    · exact False.elim (h.2 heq)
  · intro i
    have h := List.all_eq_true.mp hs.2 i (List.mem_finRange i)
    simpa [Witness.checkRow, contains_code] using h

/-- Check a code only if it is sorted and missing from the original list.
A missing sorted code must have a supplied, valid witness. -/
def checkCode (E : List Code) (lookup : Code → Option Witness) (c : Code) : Bool :=
  if sortedB c && !E.contains c then
    match lookup c with
    | none => false
    | some w => w.check E c
  else true

theorem checkCode_sound (E : List Code) (lookup : Code → Option Witness)
    (c : Code) (hs : Sorted c) (hm : c ∉ E.toFinset)
    (hc : checkCode E lookup c = true) :
    ∃ w : Witness, lookup c = some w ∧ w.ValidAfter E.toFinset c := by
  have hs' : sortedB c = true := (sortedB_eq_true c).mpr hs
  have hm' : E.contains c = false := by
    cases h : E.contains c
    · rfl
    · exact False.elim (hm ((contains_code E c).mp h))
  have hcond : (sortedB c && !E.contains c) = true := by
    rw [hs', hm']
    rfl
  unfold checkCode at hc
  rw [if_pos hcond] at hc
  cases hw : lookup c with
  | none =>
    simp only [hw] at hc
    cases hc
  | some w =>
    have hcheck : w.check E c = true := by
      simpa only [hw] using hc
    exact ⟨w, rfl, w.check_sound E c hcheck⟩

/-- List-based lookup; there is no large generated match expression. -/
def lookupRows (rows : List (Code × Witness)) (c : Code) : Option Witness :=
  (rows.find? (fun p => p.1 == c)).map Prod.snd

/-- A small independently checkable group of codes. -/
def checksForPair (E : List Code) (lookup : Code → Option Witness)
    (a b : V) : Bool :=
  (List.finRange 12).all (fun c => checkCode E lookup (a,b,c))

def checksForFirst (E : List Code) (lookup : Code → Option Witness)
    (a : V) : Bool :=
  (List.finRange 12).all (fun b => checksForPair E lookup a b)

theorem checksForPair_sound (E : List Code) (lookup : Code → Option Witness)
    (a b : V) (hc : checksForPair E lookup a b = true) (c : V) :
    checkCode E lookup (a,b,c) = true :=
  List.all_eq_true.mp hc c (List.mem_finRange c)

theorem checksForFirst_sound (E : List Code) (lookup : Code → Option Witness)
    (a : V) (hc : checksForFirst E lookup a = true) (b c : V) :
    checkCode E lookup (a,b,c) = true :=
  checksForPair_sound E lookup a b
    (List.all_eq_true.mp hc b (List.mem_finRange b)) c

/-- Check every numeric triple, skipping invalid or already present ones.
The explicit nested lists are much cheaper than a powerset of Finsets. -/
def allChecks (E : List Code) (lookup : Code → Option Witness) : Bool :=
  (List.finRange 12).all (fun a => checksForFirst E lookup a)

theorem allChecks_sound (E : List Code) (lookup : Code → Option Witness)
    (hc : allChecks E lookup = true) (c : Code) :
    checkCode E lookup c = true := by
  rcases c with ⟨a,b,c⟩
  exact checksForFirst_sound E lookup a
    (List.all_eq_true.mp hc a (List.mem_finRange a)) b c

theorem list_sorted_sound (E : List Code) (h : E.all sortedB = true) :
    ∀ c ∈ E.toFinset, Sorted c := by
  intro c hc
  exact (sortedB_eq_true c).mp (List.all_eq_true.mp h c (List.mem_toFinset.mp hc))

/-- Generic saturation theorem with pointwise Boolean certificates. This
also permits checking the triples in separately compiled groups. -/
theorem saturated_of_checks (E : List Code) (lookup : Code → Option Witness)
    (hall : E.all sortedB = true)
    (hfree : ¬ HasBergeSixStar (graph E.toFinset))
    (hchecks : ∀ c : Code, checkCode E lookup c = true) :
    BergeSixStarSaturated (graph E.toFinset) := by
  apply saturated_of_codes E.toFinset (list_sorted_sound E hall) hfree
  intro c hs hm
  obtain ⟨w, _, hw⟩ := checkCode_sound E lookup c hs hm (hchecks c)
  exact ⟨w, hw⟩

theorem saturated_of_allChecks (E : List Code) (lookup : Code → Option Witness)
    (hall : E.all sortedB = true)
    (hfree : ¬ HasBergeSixStar (graph E.toFinset))
    (hchecks : allChecks E lookup = true) :
    BergeSixStarSaturated (graph E.toFinset) :=
  saturated_of_checks E lookup hall hfree (allChecks_sound E lookup hchecks)

#print axioms Witness.check_sound
#print axioms checkCode_sound
#print axioms allChecks_sound
#print axioms saturated_of_checks
#print axioms saturated_of_allChecks

end CampaignII.Berge.Coded
