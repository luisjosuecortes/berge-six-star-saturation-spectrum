import CampaignII.BergeLocalBlockObstruction

/-! Compositional assembly of checked local-obstruction subtrees.
Each branch may use its own separately checked compact rule array. -/
namespace CampaignII.Berge.LocalObstruction
open Finset BlockNumeric

/-- The precise semantic claim at an arbitrary node, with literal decoded
hypergraphs and the exact included/optional mask invariant. -/
def Excluded {n N : ℕ} (codes : Fin N → Code n) (cap m I A : ℕ) : Prop :=
  ∀ F : Finset (Fin N), StarFreeModel codes cap m F →
    maskSet N I ⊆ F → F ⊆ maskSet N (I ||| A) → False

theorem excluded_of_tree {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (rules : Array (Rule n)) (hrules : rulesCheck codes cap rules = true)
    (I A : ℕ) (t : Tree) (hc : treeCheck N m rules I A t = true) :
    Excluded codes cap m I A := by
  intro F hF hI hA
  exact tree_sound codes hinj rules hrules F hF I A t hI hA hc

/-- Glue two already checked children with a separately checked sequence
of pruning rows and a literal split. No common global rule table is needed. -/
theorem excluded_split {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (rules : Array (Rule n)) (hrules : rulesCheck codes cap rules = true)
    (I A B i : ℕ) (rows : List (ℕ × ℕ))
    (hp : prune rules I A rows = some B) (hi : i < N)
    (hy : Excluded codes cap m (I ||| 2^i) (maskDrop B i))
    (hn : Excluded codes cap m I (maskDrop B i)) :
    Excluded codes cap m I A := by
  intro F hF hI hA
  have hsub := prune_sound codes hinj rules hrules F hF I A B rows hI hA hp
  let j : Fin N := ⟨i,hi⟩
  by_cases hj : j ∈ F
  · apply hy F hF
    · intro v hv
      rcases (mem_mask_union v).mp hv with h | h
      · exact hI h
      · have he : v = j := Fin.ext ((mem_mask_singleton v).mp h)
        exact he ▸ hj
    · intro v hv
      apply (mem_mask_union v).mpr
      rcases (mem_mask_union v).mp (hsub hv) with h | h
      · exact Or.inl ((mem_mask_union v).mpr (Or.inl h))
      · by_cases he : v.val = i
        · exact Or.inl ((mem_mask_union v).mpr (Or.inr ((mem_mask_singleton v).mpr he)))
        · exact Or.inr ((mem_mask_drop v).mpr ⟨h,he⟩)
  · apply hn F hF hI
    intro v hv
    apply (mem_mask_union v).mpr
    rcases (mem_mask_union v).mp (hsub hv) with h | h
    · exact Or.inl h
    · exact Or.inr ((mem_mask_drop v).mpr ⟨h,fun he => by
        have h' : v = j := Fin.ext he
        exact hj (h' ▸ hv)⟩)

/-- Convert the assembled node exclusion to a statement about actual
hyperedges, without assuming a bit encoding as an additional hypothesis. -/
theorem excluded_literal {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (I A : ℕ) (hx : Excluded codes cap m I A) (E : Hypergraph (Fin n))
    (hE : E.card = m) (hfree : ¬HasBergeSixStar E)
    (hcap : ∀ v, degree E v ≤ cap)
    (hI : indexGraph codes (maskSet N I) ⊆ E)
    (hA : E ⊆ indexGraph codes (maskSet N (I ||| A))) : False := by
  classical
  let F := (univ : Finset (Fin N)).filter (fun i => decode (codes i) ∈ E)
  have heq : indexGraph codes F = E := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (hA he)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.symm ▸ he⟩,heq⟩
  have hcard : F.card = m := by
    rw [← hE,← heq,indexGraph,Finset.card_image_of_injective _ hinj]
  have hf : StarFreeModel codes cap m F := ⟨hcard,heq.symm ▸ hfree,fun v => heq.symm ▸ hcap v⟩
  apply hx F hf
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hA (Finset.mem_filter.mp hi).2)
    exact hinj he ▸ hj

#print axioms excluded_of_tree
#print axioms excluded_split
#print axioms excluded_literal
end CampaignII.Berge.LocalObstruction
