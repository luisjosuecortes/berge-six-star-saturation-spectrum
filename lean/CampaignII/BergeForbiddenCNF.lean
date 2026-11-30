import CampaignII.BergeRUPChecker

/-! Exact projection of checked forbidden edge masks into the zero-based
CNF variables for a fixed local-block root. -/
namespace CampaignII.Berge.LocalObstruction
open Finset BlockNumeric Std.Sat

/-- The optional edge at position offset+v has SAT variable v. Variables
outside the optional range are left false here; a counter encoding may
assign them independently. DIMACS labels are one more than these indices. -/
def optionalAssignment {N : ℕ} (offset count : ℕ)
    (F : Finset (Fin N)) (v : ℕ) : Bool :=
  if h : v < count ∧ offset+v < N then
    decide ((⟨offset+v,h.2⟩ : Fin N) ∈ F)
  else false

theorem optionalAssignment_eq {N : ℕ} (offset count : ℕ)
    (F : Finset (Fin N)) (i : Fin N)
    (hlo : offset ≤ i.val) (hhi : i.val < offset+count) :
    optionalAssignment offset count F (i.val-offset) = decide (i ∈ F) := by
  have he : offset+(i.val-offset)=i.val := by omega
  have hv : i.val-offset<count ∧ offset+(i.val-offset)<N :=
    ⟨by omega,by rw [he]; exact i.isLt⟩
  unfold optionalAssignment
  rw [dif_pos hv]
  have hi : (⟨offset+(i.val-offset),hv.2⟩ : Fin N)=i := Fin.ext he
  rw [hi]

/-- The ordered optional projection of a forbidden mask, with false polarity
for every literal. Fixed included bits are removed by the optional filter
when the root masks are disjoint. -/
def forbiddenClause {n : ℕ} (N A offset : ℕ) (r : Rule n) : RUP.Clause :=
  ((maskBits N A).filter fun i => r.mask.testBit i.val).map
    fun i => (i.val-offset,false)

theorem mem_forbiddenClause_iff {n : ℕ} (N A offset : ℕ) (r : Rule n)
    (l : RUP.Lit) :
    l ∈ forbiddenClause N A offset r ↔
      ∃ i : Fin N, i ∈ maskSet N A ∧ i ∈ maskSet N r.mask ∧
        l = (i.val-offset,false) := by
  unfold forbiddenClause
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    obtain ⟨hA,hR⟩ := List.mem_filter.mp hi
    exact ⟨i,List.mem_toFinset.mpr hA,(mem_maskSet i).mpr hR,he.symm⟩
  · rintro ⟨i,hi,hr,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hi,(mem_maskSet i).mp hr⟩,rfl⟩

/-- All checked rules whose masks fit the fixed/optional root give clauses
satisfied by any actual model. The assignment can be extended arbitrarily
on counter variables, provided it agrees at the optional edge indices. -/
theorem forbidden_clause_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (F : Finset (Fin N)) (hF : StarFreeModel codes cap m F)
    (I A offset : ℕ) (r : Rule n) (hr : r.check codes cap = true)
    (hI : maskSet N I ⊆ F)
    (hR : maskSet N r.mask ⊆ maskSet N (I ||| A))
    (a : ℕ → Bool)
    (hproj : ∀ i ∈ maskSet N A, a (i.val-offset) = decide (i ∈ F)) :
    (forbiddenClause N A offset r).eval a = true := by
  cases he : (forbiddenClause N A offset r).eval a
  · exfalso
    apply rule_sound codes hinj F hF r hr
    intro i hi
    rcases (mem_mask_union i).mp (hR hi) with hf|ha
    · exact hI hf
    · by_contra hn
      have hm : (i.val-offset,false) ∈ forbiddenClause N A offset r :=
        (mem_forbiddenClause_iff N A offset r _).mpr ⟨i,ha,hi,rfl⟩
      have hf : a (i.val-offset) = false := by rw [hproj i ha]; simp [hn]
      have ht : (forbiddenClause N A offset r).eval a = true := by
        apply List.any_eq_true.mpr
        exact ⟨_,hm,by simp [hf]⟩
      rw [he] at ht
      contradiction
  · rfl

/-- Finite verification of the range of the projected optional bits. -/
def optionalRangeCheck (N A offset count : ℕ) : Bool :=
  (maskBits N A).all fun i => decide (offset ≤ i.val ∧ i.val < offset+count)

theorem optionalRangeCheck_sound (N A offset count : ℕ)
    (h : optionalRangeCheck N A offset count = true) :
    ∀ i ∈ maskSet N A, offset ≤ i.val ∧ i.val < offset+count := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_toFinset.mp hi))

theorem optionalProjection_of_agreement {N : ℕ} (A offset count : ℕ)
    (F : Finset (Fin N)) (a : ℕ → Bool)
    (hRange : ∀ i ∈ maskSet N A, offset ≤ i.val ∧ i.val < offset+count)
    (ha : ∀ v<count, a v = optionalAssignment offset count F v) :
    ∀ i ∈ maskSet N A, a (i.val-offset) = decide (i ∈ F) := by
  intro i hi
  obtain ⟨hlo,hhi⟩ := hRange i hi
  rw [ha _ (by omega),optionalAssignment_eq offset count F i hlo hhi]

/-- Check the precise mask containment and clause projection, independent of
the already checked forbidden witness. This also validates the polarity,
variable indices and literal order of the supplied clause. -/
def ruleClauseProjectionCheck {n : ℕ} (N I A offset : ℕ) (r : Rule n)
    (c : RUP.Clause) : Bool :=
  decide (r.mask &&& (I ||| A) = r.mask) &&
    decide (c = forbiddenClause N A offset r)

theorem checked_forbidden_clause_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (F : Finset (Fin N)) (hF : StarFreeModel codes cap m F)
    (I A offset : ℕ) (r : Rule n) (hr : r.check codes cap = true)
    (hI : maskSet N I ⊆ F) (c : RUP.Clause)
    (hc : ruleClauseProjectionCheck N I A offset r c = true)
    (a : ℕ → Bool)
    (hproj : ∀ i ∈ maskSet N A, a (i.val-offset) = decide (i ∈ F)) :
    c.eval a = true := by
  obtain ⟨hmask,hc'⟩ := Bool.and_eq_true_iff.mp hc
  have he : c = forbiddenClause N A offset r := of_decide_eq_true hc'
  rw [he]
  exact forbidden_clause_sound codes hinj F hF I A offset r hr hI
    (maskSubset_sound (of_decide_eq_true hmask)) a hproj

/-- Check exact source-rule correspondence for a projected root clause. -/
def forbiddenProjectionCheck {n N : ℕ} (codes : Fin N → Code n)
    (cap I A offset : ℕ) (r : Rule n) (c : RUP.Clause) : Bool :=
  r.check codes cap && ruleClauseProjectionCheck N I A offset r c

theorem forbiddenProjectionCheck_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (F : Finset (Fin N)) (hF : StarFreeModel codes cap m F)
    (I A offset count : ℕ) (r : Rule n) (c : RUP.Clause)
    (hc : forbiddenProjectionCheck codes cap I A offset r c = true)
    (hI : maskSet N I ⊆ F)
    (hRange : optionalRangeCheck N A offset count = true)
    (a : ℕ → Bool)
    (ha : ∀ v<count, a v = optionalAssignment offset count F v) :
    c.eval a = true := by
  obtain ⟨hr,hc'⟩ := Bool.and_eq_true_iff.mp hc
  exact checked_forbidden_clause_sound codes hinj F hF I A offset r hr hI c hc' a
    (optionalProjection_of_agreement A offset count F a
      (optionalRangeCheck_sound N A offset count hRange) ha)

/-- Exact cardinality of true optional variables under the contiguous
zero-based encoding. -/
theorem optionalAssignment_card_eq_inter {N : ℕ} (A offset count : ℕ)
    (F : Finset (Fin N)) (hN : offset+count ≤ N)
    (hRange : ∀ i : Fin N, i ∈ maskSet N A ↔
      offset ≤ i.val ∧ i.val < offset+count) :
    ((Finset.range count).filter (fun v => optionalAssignment offset count F v)).card =
      (F ∩ maskSet N A).card := by
  classical
  let S := (Finset.range count).filter (fun v => optionalAssignment offset count F v)
  let T := F ∩ maskSet N A
  have hb (v : ℕ) (hv : v ∈ S) : v<count ∧ offset+v<N := by
    have hc := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    exact ⟨hc,by omega⟩
  apply Finset.card_bij (fun v hv => (⟨offset+v,(hb v hv).2⟩ : Fin N))
  · intro v hv
    have ht := (Finset.mem_filter.mp hv).2
    change optionalAssignment offset count F v = true at ht
    unfold optionalAssignment at ht
    rw [dif_pos (hb v hv)] at ht
    exact Finset.mem_inter.mpr ⟨of_decide_eq_true ht,
      (hRange _).mpr ⟨by simp,by have := (hb v hv).1; simp; omega⟩⟩
  · intro v hv w hw he
    have h := congrArg Fin.val he
    change offset+v=offset+w at h
    omega
  · intro i hi
    obtain ⟨hiF,hiA⟩ := Finset.mem_inter.mp hi
    obtain ⟨hlo,hhi⟩ := (hRange i).mp hiA
    have hv : i.val-offset ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega),?_⟩
      change optionalAssignment offset count F (i.val-offset) = true
      rw [optionalAssignment_eq offset count F i hlo hhi]
      exact decide_eq_true hiF
    refine ⟨i.val-offset,hv,Fin.ext ?_⟩
    change offset+(i.val-offset)=i.val
    omega

/-- Fixed inclusions and disjoint root masks give the exact number of true
optional variables. This is the bridge to prefix-count threshold clauses. -/
theorem optionalAssignment_prefix_count {N : ℕ} (I A offset count : ℕ)
    (F : Finset (Fin N)) (hN : offset+count ≤ N)
    (hRange : ∀ i : Fin N, i ∈ maskSet N A ↔
      offset ≤ i.val ∧ i.val < offset+count)
    (hI : maskSet N I ⊆ F) (hF : F ⊆ maskSet N (I ||| A))
    (hd : Disjoint (maskSet N I) (maskSet N A)) :
    ((Finset.range count).filter (fun v => optionalAssignment offset count F v)).card =
      F.card-maskCount N I := by
  rw [optionalAssignment_card_eq_inter A offset count F hN hRange,maskCount_eq]
  have hpart : maskSet N I ∪ (F ∩ maskSet N A) = F := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with h|h
      · exact hI h
      · exact (Finset.mem_inter.mp h).1
    · intro hi
      rcases (mem_mask_union i).mp (hF hi) with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,h⟩)
  have hdis : Disjoint (maskSet N I) (F ∩ maskSet N A) :=
    hd.mono_right Finset.inter_subset_right
  have he := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdis] at he
  omega

end CampaignII.Berge.LocalObstruction

#print axioms CampaignII.Berge.LocalObstruction.optionalAssignment_eq
#print axioms CampaignII.Berge.LocalObstruction.mem_forbiddenClause_iff
#print axioms CampaignII.Berge.LocalObstruction.forbidden_clause_sound
#print axioms CampaignII.Berge.LocalObstruction.optionalRangeCheck_sound
#print axioms CampaignII.Berge.LocalObstruction.optionalProjection_of_agreement
#print axioms CampaignII.Berge.LocalObstruction.checked_forbidden_clause_sound
#print axioms CampaignII.Berge.LocalObstruction.forbiddenProjectionCheck_sound
#print axioms CampaignII.Berge.LocalObstruction.optionalAssignment_card_eq_inter
#print axioms CampaignII.Berge.LocalObstruction.optionalAssignment_prefix_count
