import CampaignII.BergeBlockNumeric
import CampaignII.BergeLowerBound
import Mathlib.Data.List.FinRange

/-! Kernel soundness of finite local-block exclusion certificates.
Only the explicit degree and six-star witnesses are trusted by the checker;
the external search and its rank formula are not premises. -/
namespace CampaignII.Berge.LocalObstruction
open Finset BlockNumeric

def maskBits (N M : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun i => M.testBit i.val)
def maskSet (N M : ℕ) : Finset (Fin N) := (maskBits N M).toFinset
def maskCount (N M : ℕ) : ℕ := (maskBits N M).length
def maskCodes {n N : ℕ} (codes : Fin N → Code n) (M : ℕ) : List (Code n) :=
  (maskBits N M).map codes
def indexGraph {n N : ℕ} (codes : Fin N → Code n) (F : Finset (Fin N)) :
    Hypergraph (Fin n) := F.image (fun i => decode (codes i))

@[simp] theorem mem_maskSet {N M : ℕ} (i : Fin N) :
    i ∈ maskSet N M ↔ M.testBit i.val = true := by
  simp [maskSet,maskBits]

theorem maskCount_eq (N M : ℕ) : maskCount N M = (maskSet N M).card := by
  symm
  exact List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)

theorem mem_mask_union {N I A : ℕ} (i : Fin N) :
    i ∈ maskSet N (I ||| A) ↔ i ∈ maskSet N I ∨ i ∈ maskSet N A := by
  simp [Nat.testBit_or]

theorem mem_mask_singleton {N i : ℕ} (j : Fin N) :
    j ∈ maskSet N (2^i) ↔ j.val=i := by
  simp [Nat.testBit_two_pow,eq_comm]

def maskDrop (A i : ℕ) : ℕ := A ^^^ (A &&& 2^i)

theorem mem_mask_drop {N A i : ℕ} (j : Fin N) :
    j ∈ maskSet N (maskDrop A i) ↔ j ∈ maskSet N A ∧ j.val ≠ i := by
  simp only [mem_maskSet,maskDrop,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
  by_cases hi : i=j.val
  · cases hA : A.testBit j.val <;> simp [hi,hA]
  · have hj : j.val≠i := Ne.symm hi
    cases hA : A.testBit j.val <;> simp [hi,hj,hA]

theorem maskSubset_sound {N R M : ℕ} (h : (R &&& M) = R) :
    maskSet N R ⊆ maskSet N M := by
  intro i hi
  have hb := congrArg (fun x : ℕ => x.testBit i.val) h
  change (R &&& M).testBit i.val = R.testBit i.val at hb
  rw [Nat.testBit_and,(mem_maskSet i).mp hi] at hb
  exact (mem_maskSet i).mpr (by simpa using hb)

def StarFreeModel {n N : ℕ} (codes : Fin N → Code n) (cap m : ℕ)
    (F : Finset (Fin N)) : Prop :=
  F.card=m ∧ ¬HasBergeSixStar (indexGraph codes F) ∧
    ∀ v, degree (indexGraph codes F) v≤cap

structure Rule (n : ℕ) where
  mask : ℕ
  center : Fin n
  witness : Option (Witness n 6)

def Rule.check {n N : ℕ} (codes : Fin N → Code n) (cap : ℕ) (r : Rule n) : Bool :=
  match r.witness with
  | none => decide (cap < maskCount N r.mask) &&
      (maskCodes codes r.mask).all (hasB r.center)
  | some w => w.check (maskCodes codes r.mask) none r.center

theorem rule_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (F : Finset (Fin N)) (hF : StarFreeModel codes cap m F)
    (r : Rule n) (hr : r.check codes cap = true) (hR : maskSet N r.mask ⊆ F) : False := by
  classical
  cases hw : r.witness with
  | none =>
    have hh : (decide (cap < maskCount N r.mask) &&
        (maskCodes codes r.mask).all (hasB r.center)) = true := by simpa [Rule.check,hw] using hr
    obtain ⟨hc,ha⟩ := Bool.and_eq_true_iff.mp hh
    have hsub : indexGraph codes (maskSet N r.mask) ⊆ incident (indexGraph codes F) r.center := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have hmem : codes i ∈ maskCodes codes r.mask := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hR hi,rfl⟩,
        (mem_decode _ _).mpr ((hasB_true _ _).mp (List.all_eq_true.mp ha _ hmem))⟩
    have hcard := Finset.card_le_card hsub
    unfold indexGraph at hcard
    rw [Finset.card_image_of_injective _ hinj,← maskCount_eq] at hcard
    change maskCount N r.mask≤degree (indexGraph codes F) r.center at hcard
    exact (not_lt_of_ge (hcard.trans (hF.2.2 r.center))) (of_decide_eq_true hc)
  | some w =>
    have hcheck : w.check (maskCodes codes r.mask) none r.center=true := by simpa [Rule.check,hw] using hr
    obtain ⟨hl,he,hh⟩ := w.checked _ none r.center hcheck
    apply hF.2.1
    refine ⟨⟨r.center,w.leaf,fun i => decode (w.edge i)⟩,hl,he,?_⟩
    intro i
    obtain ⟨hne,hmem,hv,hu⟩ := hh i
    refine ⟨hne,?_,hv,hu⟩
    rcases hmem with h | h
    · cases h
    · obtain ⟨j,hj,hj'⟩ := List.mem_map.mp h
      exact Finset.mem_image.mpr ⟨j,hR (List.mem_toFinset.mpr hj),congrArg decode hj'⟩

def rulesCheck {n N : ℕ} (codes : Fin N → Code n) (cap : ℕ) (rules : Array (Rule n)) : Bool :=
  rules.toList.all (fun r => r.check codes cap)

/-- Each removal row is (optional bit, index of a verified forbidden mask). -/
def prune {n : ℕ} (rules : Array (Rule n)) (I : ℕ) : ℕ → List (ℕ × ℕ) → Option ℕ
  | A, [] => some A
  | A, (i,k)::rows =>
    match rules[k]? with
    | none => none
    | some r =>
      if (r.mask &&& (I ||| 2^i)) == r.mask then prune rules I (maskDrop A i) rows else none

theorem prune_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I A B : ℕ) (rows : List (ℕ×ℕ))
    (hI : maskSet N I ⊆ F) (hA : F ⊆ maskSet N (I ||| A))
    (hc : prune rules I A rows=some B) : F ⊆ maskSet N (I ||| B) := by
  induction rows generalizing A with
  | nil =>
    have h : A=B := Option.some.inj hc
    simpa [← h] using hA
  | cons row rows ih =>
    obtain ⟨i,k⟩ := row
    simp only [prune] at hc
    split at hc
    · contradiction
    · rename_i r hr
      split at hc
      · rename_i heq
        have hmask : (r.mask &&& (I ||| 2^i))=r.mask := by simpa using heq
        have hrmem : r ∈ rules.toList := by
          have h := Array.mem_of_getElem? hr
          simpa using h
        have hrc : r.check codes cap=true := List.all_eq_true.mp hrules r hrmem
        have hban : ∀ j ∈ F, j.val≠i := by
          intro j hj he
          apply rule_sound codes hinj F hF r hrc
          intro v hv
          rcases (mem_mask_union v).mp (maskSubset_sound hmask hv) with h | h
          · exact hI h
          · have h' : v=j := Fin.ext ((mem_mask_singleton v).mp h |>.trans he.symm)
            exact h' ▸ hj
        have hA' : F ⊆ maskSet N (I ||| maskDrop A i) := by
          intro j hj
          apply (mem_mask_union j).mpr
          rcases (mem_mask_union j).mp (hA hj) with h | h
          · exact Or.inl h
          · exact Or.inr ((mem_mask_drop j).mpr ⟨h,hban j hj⟩)
        exact ih (maskDrop A i) hA' hc
      · contradiction

inductive Tree where
  | leaf (rows : List (ℕ×ℕ))
  | split (rows : List (ℕ×ℕ)) (i : ℕ) (yes no : Tree)

def treeCheck {n : ℕ} (N m : ℕ) (rules : Array (Rule n)) (I A : ℕ) : Tree → Bool
  | .leaf rows => match prune rules I A rows with
      | none => false
      | some B => decide (maskCount N (I ||| B)<m)
  | .split rows i yes no => match prune rules I A rows with
      | none => false
      | some B => decide (i<N) &&
          (treeCheck N m rules (I ||| 2^i) (maskDrop B i) yes &&
           treeCheck N m rules I (maskDrop B i) no)

/-- Soundness is independent of the external matching and search algorithms. -/
theorem tree_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I A : ℕ) (t : Tree)
    (hI : maskSet N I ⊆ F) (hA : F ⊆ maskSet N (I ||| A))
    (hc : treeCheck N m rules I A t=true) : False := by
  induction t generalizing I A with
  | leaf rows =>
    simp only [treeCheck] at hc
    split at hc
    · contradiction
    · rename_i B hB
      have hsub := prune_sound codes hinj rules hrules F hF I A B rows hI hA hB
      have hcard := Finset.card_le_card hsub
      rw [hF.1,← maskCount_eq] at hcard
      exact (not_lt_of_ge hcard) (of_decide_eq_true hc)
  | split rows i yes no ihy ihn =>
    simp only [treeCheck] at hc
    split at hc
    · contradiction
    · rename_i B hB
      have hsub := prune_sound codes hinj rules hrules F hF I A B rows hI hA hB
      obtain ⟨hi,hc⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp hc
      let j : Fin N := ⟨i,of_decide_eq_true hi⟩
      by_cases hj : j ∈ F
      · apply ihy (I ||| 2^i) (maskDrop B i) _ _ hy
        · intro v hv
          rcases (mem_mask_union v).mp hv with h | h
          · exact hI h
          · have he : v=j := Fin.ext ((mem_mask_singleton v).mp h)
            exact he ▸ hj
        · intro v hv
          apply (mem_mask_union v).mpr
          rcases (mem_mask_union v).mp (hsub hv) with h | h
          · exact Or.inl ((mem_mask_union v).mpr (Or.inl h))
          · by_cases he : v.val=i
            · exact Or.inl ((mem_mask_union v).mpr (Or.inr ((mem_mask_singleton v).mpr he)))
            · exact Or.inr ((mem_mask_drop v).mpr ⟨h,he⟩)
      · apply ihn I (maskDrop B i) hI _ hn
        intro v hv
        apply (mem_mask_union v).mpr
        rcases (mem_mask_union v).mp (hsub hv) with h | h
        · exact Or.inl h
        · exact Or.inr ((mem_mask_drop v).mpr ⟨h,fun he => by
            have h' : v=j := Fin.ext he
            exact hj (h' ▸ hv)⟩)

/-- A literal graph fitting the checked fixed block is impossible.
The index universe is injective; lower and upper inclusion assumptions
are on actual hyperedges, not an independently postulated bit pattern. -/
theorem literal_block_obstruction {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (I A : ℕ) (t : Tree)
    (hc : treeCheck N m rules I A t=true) (E : Hypergraph (Fin n))
    (hE : E.card=m) (hfree : ¬HasBergeSixStar E) (hcap : ∀ v, degree E v≤cap)
    (hI : indexGraph codes (maskSet N I) ⊆ E)
    (hA : E ⊆ indexGraph codes (maskSet N (I ||| A))) : False := by
  classical
  let F := (univ : Finset (Fin N)).filter (fun i => decode (codes i)∈E)
  have heq : indexGraph codes F=E := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (hA he)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.symm ▸ he⟩,heq⟩
  have hcard : F.card=m := by
    rw [← hE,← heq,indexGraph,Finset.card_image_of_injective _ hinj]
  have hf : StarFreeModel codes cap m F := ⟨hcard,heq.symm ▸ hfree,fun v => heq.symm ▸ hcap v⟩
  apply tree_sound codes hinj rules hrules F hf I A t _ _ hc
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hA (Finset.mem_filter.mp hi).2)
    exact hinj he ▸ hj

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.rule_sound
#print axioms CampaignII.Berge.LocalObstruction.prune_sound
#print axioms CampaignII.Berge.LocalObstruction.tree_sound
#print axioms CampaignII.Berge.LocalObstruction.literal_block_obstruction
