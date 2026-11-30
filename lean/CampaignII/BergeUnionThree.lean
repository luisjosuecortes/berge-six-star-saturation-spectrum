import CampaignII.BergeUnionCounts

/-! Exact saturation counts for three disjoint finite components.
The counts are those of actual vertices without a five-witness. -/

namespace CampaignII.Berge.Padding

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  [Fintype V] [Fintype W] [Fintype U]

/-- The deficiency count of a left-associated ternary disjoint union is additive. -/
theorem deficientCount_disjointUnion_three (E : Hypergraph V) (F : Hypergraph W)
    (G : Hypergraph U) :
    deficientCount (disjointUnion (disjointUnion E F) G) =
      deficientCount E + deficientCount F + deficientCount G := by
  rw [deficientCount_disjointUnion, deficientCount_disjointUnion]

/-- The same count for the right-associated ternary union. -/
theorem deficientCount_disjointUnion_three_right (E : Hypergraph V) (F : Hypergraph W)
    (G : Hypergraph U) :
    deficientCount (disjointUnion E (disjointUnion F G)) =
      deficientCount E + deficientCount F + deficientCount G := by
  rw [deficientCount_disjointUnion, deficientCount_disjointUnion, Nat.add_assoc]

/-- All three components must be saturated, and either the total deficiency
is at most two or at most one component has any deficient vertices. -/
theorem disjointUnion_three_saturated_iff_components_counts
    (E : Hypergraph V) (F : Hypergraph W) (G : Hypergraph U) :
    BergeSixStarSaturated (disjointUnion (disjointUnion E F) G) ↔
      BergeSixStarSaturated E ∧ BergeSixStarSaturated F ∧ BergeSixStarSaturated G ∧
        (deficientCount E + deficientCount F + deficientCount G ≤ 2 ∨
          (deficientCount E = 0 ∧ deficientCount F = 0) ∨
          (deficientCount E = 0 ∧ deficientCount G = 0) ∨
          (deficientCount F = 0 ∧ deficientCount G = 0)) := by
  rw [disjointUnion_saturated_iff_components_counts (disjointUnion E F) G,
    disjointUnion_saturated_iff_components_counts E F, deficientCount_disjointUnion]
  constructor
  · rintro ⟨⟨hE, hF, hEF⟩, hG, h⟩
    refine ⟨hE, hF, hG, ?_⟩
    omega
  · rintro ⟨hE, hF, hG, h⟩
    refine ⟨⟨hE, hF, ?_⟩, hG, ?_⟩ <;> omega

/-- The criterion does not depend on the parenthesization of the union. -/
theorem disjointUnion_three_right_saturated_iff_components_counts
    (E : Hypergraph V) (F : Hypergraph W) (G : Hypergraph U) :
    BergeSixStarSaturated (disjointUnion E (disjointUnion F G)) ↔
      BergeSixStarSaturated E ∧ BergeSixStarSaturated F ∧ BergeSixStarSaturated G ∧
        (deficientCount E + deficientCount F + deficientCount G ≤ 2 ∨
          (deficientCount E = 0 ∧ deficientCount F = 0) ∨
          (deficientCount E = 0 ∧ deficientCount G = 0) ∨
          (deficientCount F = 0 ∧ deficientCount G = 0)) := by
  rw [disjointUnion_saturated_iff_components_counts E (disjointUnion F G),
    disjointUnion_saturated_iff_components_counts F G, deficientCount_disjointUnion]
  constructor
  · rintro ⟨hE, ⟨hF, hG, hFG⟩, h⟩
    refine ⟨hE, hF, hG, ?_⟩
    omega
  · rintro ⟨hE, hF, hG, h⟩
    refine ⟨hE, ⟨hF, hG, ?_⟩, ?_⟩ <;> omega

/-- If two components contain deficient vertices, each has precisely one and
the remaining component has none. A lone deficient component is unrestricted. -/
theorem disjointUnion_three_saturated_iff_count_cases
    (E : Hypergraph V) (F : Hypergraph W) (G : Hypergraph U)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F)
    (hG : BergeSixStarSaturated G) :
    BergeSixStarSaturated (disjointUnion (disjointUnion E F) G) ↔
      (deficientCount E = 0 ∧ deficientCount F = 0) ∨
      (deficientCount E = 0 ∧ deficientCount G = 0) ∨
      (deficientCount F = 0 ∧ deficientCount G = 0) ∨
      (deficientCount E = 1 ∧ deficientCount F = 1 ∧ deficientCount G = 0) ∨
      (deficientCount E = 1 ∧ deficientCount F = 0 ∧ deficientCount G = 1) ∨
      (deficientCount E = 0 ∧ deficientCount F = 1 ∧ deficientCount G = 1) := by
  rw [disjointUnion_three_saturated_iff_components_counts, and_iff_right hE,
    and_iff_right hF, and_iff_right hG]
  omega

/-- A saturated ternary union cannot have deficient vertices in all three
components, even if each of its binary unions is saturated. -/
theorem disjointUnion_three_saturated_some_count_zero
    (E : Hypergraph V) (F : Hypergraph W) (G : Hypergraph U)
    (hs : BergeSixStarSaturated (disjointUnion (disjointUnion E F) G)) :
    deficientCount E = 0 ∨ deficientCount F = 0 ∨ deficientCount G = 0 := by
  have h := ((disjointUnion_three_saturated_iff_components_counts E F G).mp hs).2.2.2
  omega

#print axioms deficientCount_disjointUnion_three
#print axioms deficientCount_disjointUnion_three_right
#print axioms disjointUnion_three_saturated_iff_components_counts
#print axioms disjointUnion_three_right_saturated_iff_components_counts
#print axioms disjointUnion_three_saturated_iff_count_cases
#print axioms disjointUnion_three_saturated_some_count_zero

end CampaignII.Berge.Padding
