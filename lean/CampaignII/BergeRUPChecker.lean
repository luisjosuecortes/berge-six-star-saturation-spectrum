import CampaignII.BergeLocalBlockObstruction
import Std.Sat.CNF

/-! A lightweight RUP-only certificate checker. The known assignment is
encoded by two natural-number masks. This bypasses native array evaluation:
each LRAT addition is checked independently by ordinary kernel reduction. -/
namespace CampaignII.Berge.RUP
open Std.Sat

abbrev Lit := Nat × Bool
abbrev Clause := CNF.Clause Nat

def negate (l : Lit) : Lit := (l.1, !l.2)

structure Known where
  pos : Nat
  neg : Nat

def Known.Valid (K : Known) (a : Nat → Bool) : Prop :=
  (∀ i, K.pos.testBit i = true → a i = true) ∧
  (∀ i, K.neg.testBit i = true → a i = false)

def Known.empty : Known := ⟨0,0⟩

def Known.assume (K : Known) (l : Lit) : Known :=
  if l.2 then ⟨K.pos ||| 2^l.1,K.neg⟩
  else ⟨K.pos,K.neg ||| 2^l.1⟩

def Known.falsifies (K : Known) (l : Lit) : Bool :=
  (if l.2 then K.neg else K.pos).testBit l.1

theorem empty_valid (a : Nat → Bool) : Known.empty.Valid a := by
  constructor <;> intro i hi <;> simp [Known.empty] at hi

theorem assume_valid (K : Known) (a : Nat → Bool) (l : Lit)
    (hK : K.Valid a) (hl : a l.1 = l.2) :
    (K.assume l).Valid a := by
  rcases l with ⟨i,b⟩
  cases b
  · constructor
    · exact hK.1
    · intro j hj
      change (K.neg ||| 2^i).testBit j = true at hj
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hK.2 j h
      · rw [Nat.testBit_two_pow] at h
        have he : j = i := by simpa [eq_comm] using h
        simpa [he] using hl
  · constructor
    · intro j hj
      change (K.pos ||| 2^i).testBit j = true at hj
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hK.1 j h
      · rw [Nat.testBit_two_pow] at h
        have he : j = i := by simpa [eq_comm] using h
        simpa [he] using hl
    · exact hK.2

theorem falsifies_sound (K : Known) (a : Nat → Bool) (hK : K.Valid a)
    (l : Lit) (h : K.falsifies l = true) : a l.1 ≠ l.2 := by
  rcases l with ⟨i,b⟩
  cases b
  · have hh := hK.1 i h
    simp [hh]
  · have hh := hK.2 i h
    simp [hh]

def initKnown (target : Clause) : Known :=
  target.foldl (fun K l => K.assume (negate l)) Known.empty

private theorem init_valid_aux (a : Nat → Bool) (C : Clause)
    (K : Known) (hK : K.Valid a)
    (h : ∀ l ∈ C, a l.1 ≠ l.2) :
    (C.foldl (fun K l => K.assume (negate l)) K).Valid a := by
  induction C generalizing K with
  | nil => exact hK
  | cons l ls ih =>
    apply ih
    · apply assume_valid _ a _ hK
      have hh := h l (List.mem_cons_self)
      rcases l with ⟨i,b⟩
      cases b <;> cases he : a i <;> simp_all [negate]
    · intro x hx
      exact h x (List.mem_cons_of_mem _ hx)

theorem init_valid (a : Nat → Bool) (C : Clause)
    (h : C.eval a = false) : (initKnown C).Valid a := by
  apply init_valid_aux a C _ (empty_valid a)
  intro l hl he
  have hh : C.eval a = true := by
    apply List.any_eq_true.mpr
    exact ⟨l,hl,by simp [he]⟩
  rw [h] at hh
  contradiction

/-- Reverse unit propagation on explicitly supplied LRAT hint clauses.
A hint with no remaining literal is a contradiction; a singleton is
forced true; any other hint is rejected. -/
def checkHints (K : Known) : List Clause → Bool
  | [] => false
  | c :: cs =>
    match c.filter (fun l => !(K.falsifies l)) with
    | [] => true
    | [l] => checkHints (K.assume l) cs
    | _ => false

theorem checkHints_sound (a : Nat → Bool) (K : Known) (cs : List Clause)
    (hK : K.Valid a) (hcs : ∀ c ∈ cs, c.eval a = true)
    (hc : checkHints K cs = true) : False := by
  induction cs generalizing K with
  | nil => simp [checkHints] at hc
  | cons c cs ih =>
    have hs := hcs c List.mem_cons_self
    obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp hs
    have htrue : a l.1 = l.2 := beq_iff_eq.mp ht
    have hn : K.falsifies l = false := by
      cases he : K.falsifies l
      · rfl
      · exact False.elim (falsifies_sound K a hK l he htrue)
    have hm : l ∈ c.filter (fun l => !(K.falsifies l)) :=
      List.mem_filter.mpr ⟨hl,by simp [hn]⟩
    simp only [checkHints] at hc
    split at hc
    · rename_i he
      rw [he] at hm
      contradiction
    · rename_i u he
      rw [he] at hm
      have hu : l = u := by simpa using hm
      apply ih (K.assume u) (assume_valid K a u hK (hu ▸ htrue)) _ hc
      intro d hd
      exact hcs d (List.mem_cons_of_mem _ hd)
    · contradiction

def check (target : Clause) (hints : List Clause) : Bool :=
  checkHints (initKnown target) hints

theorem checked_rup (target : Clause) (hints : List Clause)
    (h : check target hints = true) (a : Nat → Bool)
    (hs : ∀ c ∈ hints, c.eval a = true) : target.eval a = true := by
  cases he : target.eval a
  · exact False.elim (checkHints_sound a _ _ (init_valid a target he) hs h)
  · rfl

#print axioms checked_rup
end CampaignII.Berge.RUP
