import CampaignII.BergeUnionIndexed
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Local saturation tests for arbitrary finite families. A subunion has
only the vertices of its selected components, including when none are selected. -/

namespace CampaignII.Berge.Padding

open Finset
open scoped BigOperators

variable {I : Type*} [DecidableEq I] {V : I → Type*}
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

/-- Literal disjoint union of the selected components. Its vertex type
is the dependent sum over the subtype of selected indices. -/
def indexedSubunion (E : ∀ i, Hypergraph (V i)) (s : Finset I) :
    Hypergraph (Σ i : ↥s, V i.val) :=
  indexedUnion (fun i : ↥s => E i.val)

theorem indexedSubunion_deficientCount (E : ∀ i, Hypergraph (V i)) (s : Finset I) :
    deficientCount (indexedSubunion E s) = ∑ i ∈ s, deficientCount (E i) := by
  unfold indexedSubunion
  rw [deficientCount_indexedUnion]
  exact Finset.sum_coe_sort s (fun i => deficientCount (E i))

theorem indexedSubunion_saturated_iff_components_counts
    (E : ∀ i, Hypergraph (V i)) (s : Finset I) :
    BergeSixStarSaturated (indexedSubunion E s) ↔
      (∀ i ∈ s, BergeSixStarSaturated (E i)) ∧
      ((∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        deficientCount (E i) = 0 ∨ deficientCount (E j) = 0) ∨
        (∑ i ∈ s, deficientCount (E i)) ≤ 2) := by
  unfold indexedSubunion
  rw [indexedUnion_saturated_iff_components_counts,
    Finset.sum_coe_sort s (fun i => deficientCount (E i))]
  constructor
  · rintro ⟨hE, h | h⟩
    · refine ⟨fun i hi => hE ⟨i, hi⟩, Or.inl ?_⟩
      intro i hi j hj hij
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (congrArg Subtype.val he))
    · exact ⟨fun i hi => hE ⟨i, hi⟩, Or.inr h⟩
  · rintro ⟨hE, h | h⟩
    · refine ⟨fun i => hE i.val i.property, Or.inl ?_⟩
      intro i j hij
      exact h i.val i.property j.val j.property (fun he => hij (Subtype.ext he))
    · exact ⟨fun i => hE i.val i.property, Or.inr h⟩

/-- Saturation is hereditary when entire summands are removed. -/
theorem indexedSubunion_saturated_of_subset (E : ∀ i, Hypergraph (V i))
    (s t : Finset I) (hst : s ⊆ t) (ht : BergeSixStarSaturated (indexedSubunion E t)) :
    BergeSixStarSaturated (indexedSubunion E s) := by
  obtain ⟨hE, h⟩ := (indexedSubunion_saturated_iff_components_counts E t).mp ht
  apply (indexedSubunion_saturated_iff_components_counts E s).mpr
  refine ⟨fun i hi => hE i (hst hi), ?_⟩
  rcases h with h | h
  · exact Or.inl (fun i hi j hj hij => h i (hst hi) j (hst hj) hij)
  · exact Or.inr ((Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun _ _ _ => Nat.zero_le _)).trans h)

theorem indexedSubunion_empty_saturated (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedSubunion E ∅) := by
  rw [indexedSubunion_saturated_iff_components_counts]
  simp

theorem indexedSubunion_singleton_saturated_iff (E : ∀ i, Hypergraph (V i)) (i : I) :
    BergeSixStarSaturated (indexedSubunion E {i}) ↔ BergeSixStarSaturated (E i) := by
  rw [indexedSubunion_saturated_iff_components_counts]
  simp

theorem indexedSubunion_pair_saturated_iff (E : ∀ i, Hypergraph (V i))
    (i j : I) (hij : i ≠ j) :
    BergeSixStarSaturated (indexedSubunion E {i, j}) ↔
      BergeSixStarSaturated (E i) ∧ BergeSixStarSaturated (E j) ∧
      (deficientCount (E i) = 0 ∨ deficientCount (E j) = 0 ∨
        deficientCount (E i) + deficientCount (E j) ≤ 2) := by
  rw [indexedSubunion_saturated_iff_components_counts, Finset.sum_pair hij]
  constructor
  · rintro ⟨hE, h | h⟩
    · refine ⟨hE i (by simp), hE j (by simp), ?_⟩
      rcases h i (by simp) j (by simp) hij with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact ⟨hE i (by simp), hE j (by simp), Or.inr (Or.inr h)⟩
  · rintro ⟨hi, hj, h⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hi
      · exact hj
    · rcases h with h | h | h
      · apply Or.inl
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hab rfl)
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hab rfl)
      · apply Or.inl
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hab rfl)
        · exact Or.inr h
        · exact Or.inl h
        · exact False.elim (hab rfl)
      · exact Or.inr h

section FiniteIndex
variable [Fintype I]

theorem indexedSubunion_saturated_of_indexedUnion (E : ∀ i, Hypergraph (V i))
    (s : Finset I) (hs : BergeSixStarSaturated (indexedUnion E)) :
    BergeSixStarSaturated (indexedSubunion E s) := by
  obtain ⟨hE, h⟩ := (indexedUnion_saturated_iff_components_counts E).mp hs
  apply (indexedSubunion_saturated_iff_components_counts E s).mpr
  refine ⟨fun i _ => hE i, ?_⟩
  rcases h with h | h
  · exact Or.inl (fun i _ j _ hij => h i j hij)
  · exact Or.inr ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ => Nat.zero_le _)).trans h)

/-- Relabel the vertices of any finite set by the subtype of its occurring
component indices. No vertex is identified or lost. -/
private def tripleSupportEmbedding (e : Finset (Sigma V)) :
    ↥e ↪ (Σ i : ↥(e.image Sigma.fst), V i.val) where
  toFun x := ⟨⟨x.val.1, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩, x.val.2⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z => (⟨z.1.val, z.2⟩ : Sigma V)) h

/-- A mixed deficient triple is already a mixed deficient triple of a
literal subunion on at most three component indices. -/
theorem mixed_deficient_triple_localizes (E : ∀ i, Hypergraph (V i))
    (e : Finset (Sigma V)) (hc : e.card = 3)
    (hdef : e ⊆ deficientVertices (indexedUnion E)) (hmix : IndexedMixed e) :
    ∃ s : Finset I, s.card ≤ 3 ∧
      ∃ t : Finset (Σ i : ↥s, V i.val),
        t.card = 3 ∧ t ⊆ deficientVertices (indexedSubunion E s) ∧ IndexedMixed t := by
  let s := e.image Sigma.fst
  let f := tripleSupportEmbedding e
  let t := e.attach.map f
  have hs : s.card ≤ 3 := (Finset.card_image_le (s := e) (f := Sigma.fst)).trans_eq hc
  have ht : t.card = 3 := by
    simp [t, hc]
  refine ⟨s, hs, t, ht, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    apply (mem_deficientVertices _ _).mpr
    intro hfull
    apply (mem_deficientVertices _ _).mp (hdef y.property)
    have hlocal : FullRankAt (E y.val.1) y.val.2 :=
      (fullRankAt_indexedUnion_iff (fun i : ↥s => E i.val)
        (⟨y.val.1, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩ : ↥s)
        y.val.2).mp hfull
    exact (fullRankAt_indexedUnion_iff E y.val.1 y.val.2).mpr hlocal
  · obtain ⟨x, hx, y, hy, hxy⟩ := hmix
    refine ⟨f ⟨x, hx⟩, Finset.mem_map_of_mem _ (Finset.mem_attach _ _),
      f ⟨y, hy⟩, Finset.mem_map_of_mem _ (Finset.mem_attach _ _), ?_⟩
    intro he
    exact hxy (congrArg Subtype.val he)

/-- Exact local-to-global saturation theorem. Testing all subunions with
at most three components is necessary and sufficient, even for an empty
family. The reverse direction localizes a literal missing triple. -/
theorem indexedUnion_saturated_iff_subunions_card_le_three
    (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      ∀ s : Finset I, s.card ≤ 3 → BergeSixStarSaturated (indexedSubunion E s) := by
  classical
  constructor
  · intro hs s _
    exact indexedSubunion_saturated_of_indexedUnion E s hs
  · intro hs
    have hE (i : I) : BergeSixStarSaturated (E i) :=
      (indexedSubunion_singleton_saturated_iff E i).mp (hs {i} (by simp))
    apply (indexedUnion_saturated_iff_mixed E hE).mpr
    intro e he hm
    by_contra hn
    have hd : e ⊆ deficientVertices (indexedUnion E) := by
      intro v hv
      exact (mem_deficientVertices _ v).mpr (fun hf => hn ⟨v, hv, hf⟩)
    obtain ⟨s, hsCard, t, ht, hd', hm'⟩ := mixed_deficient_triple_localizes E e he hd hm
    have hsat := hs s hsCard
    obtain ⟨x, hx, hf⟩ :=
      (indexedUnion_saturated_iff_mixed (fun i : ↥s => E i.val) (fun i => hE i.val)).mp
        hsat t ht hm'
    exact (mem_deficientVertices _ x).mp (hd' hx) hf

/-- A second exact criterion: every individual component and every two-component
subunion must be saturated, and three distinct components cannot all be deficient. -/
theorem indexedUnion_saturated_iff_pairs_no_three_positive
    (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      (∀ i, BergeSixStarSaturated (E i)) ∧
      (∀ i j, i ≠ j → BergeSixStarSaturated (indexedSubunion E {i, j})) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        deficientCount (E i) = 0 ∨ deficientCount (E j) = 0 ∨ deficientCount (E k) = 0) := by
  classical
  constructor
  · intro hs
    obtain ⟨hE, h⟩ := (indexedUnion_saturated_iff_components_counts E).mp hs
    refine ⟨hE, fun i j _ => indexedSubunion_saturated_of_indexedUnion E {i, j} hs, ?_⟩
    intro i j k hij hik hjk
    rcases h with h | h
    · rcases h i j hij with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
    · have hle : (∑ a ∈ ({i, j, k} : Finset I), deficientCount (E a)) ≤
          ∑ a, deficientCount (E a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle
      omega
  · rintro ⟨hE, hpairs, hthree⟩
    apply (indexedUnion_saturated_iff_components_counts E).mpr
    refine ⟨hE, ?_⟩
    by_cases hone : ∀ i j, i ≠ j → deficientCount (E i) = 0 ∨ deficientCount (E j) = 0
    · exact Or.inl hone
    · apply Or.inr
      push_neg at hone
      obtain ⟨i, j, hij, hi, hj⟩ := hone
      have hpair := ((indexedSubunion_pair_saturated_iff E i j hij).mp
        (hpairs i j hij)).2.2
      have hsum : deficientCount (E i) + deficientCount (E j) ≤ 2 := by omega
      have hzero (k : I) (hk : k ∉ ({i, j} : Finset I)) : deficientCount (E k) = 0 := by
        have hik : i ≠ k := fun he => hk (by simp [← he])
        have hjk : j ≠ k := fun he => hk (by simp [← he])
        have h := hthree i j k hij hik hjk
        omega
      have hall : (∑ k ∈ ({i, j} : Finset I), deficientCount (E k)) =
          ∑ k, deficientCount (E k) :=
        Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hzero k hk)
      rw [Finset.sum_pair hij] at hall
      omega

end FiniteIndex

#print axioms indexedSubunion_deficientCount
#print axioms indexedSubunion_saturated_iff_components_counts
#print axioms indexedSubunion_saturated_of_subset
#print axioms indexedSubunion_empty_saturated
#print axioms indexedSubunion_singleton_saturated_iff
#print axioms indexedSubunion_pair_saturated_iff
#print axioms indexedSubunion_saturated_of_indexedUnion
#print axioms mixed_deficient_triple_localizes
#print axioms indexedUnion_saturated_iff_subunions_card_le_three
#print axioms indexedUnion_saturated_iff_pairs_no_three_positive

end CampaignII.Berge.Padding
