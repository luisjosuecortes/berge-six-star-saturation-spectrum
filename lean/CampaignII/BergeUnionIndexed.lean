import CampaignII.BergeUnionThree
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Literal disjoint unions over an arbitrary finite index type. The vertex
type is the dependent sum, so different components have disjoint tags. -/

namespace CampaignII.Berge.Padding

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
  {V : I → Type*} [∀ i, DecidableEq (V i)]

/-- The union contains precisely the component edges with their vertex tags. -/
def indexedUnion (E : ∀ i, Hypergraph (V i)) : Hypergraph (Sigma V) :=
  univ.biUnion fun i => mapGraph (Function.Embedding.sigmaMk i) (E i)

theorem mem_indexedUnion (E : ∀ i, Hypergraph (V i)) (g : Finset (Sigma V)) :
    g ∈ indexedUnion E ↔
      ∃ i, ∃ e ∈ E i, e.map (Function.Embedding.sigmaMk i) = g := by
  simp [indexedUnion, mem_mapGraph]

theorem indexed_edge_mem (E : ∀ i, Hypergraph (V i)) (i : I)
    (e : Finset (V i)) (he : e ∈ E i) :
    e.map (Function.Embedding.sigmaMk i) ∈ indexedUnion E :=
  (mem_indexedUnion E _).mpr ⟨i, e, he, rfl⟩

theorem indexed_edge_of_center (E : ∀ i, Hypergraph (V i)) (i : I)
    (v : V i) (g : Finset (Sigma V)) (hg : g ∈ indexedUnion E)
    (hv : Sigma.mk i v ∈ g) :
    g ∈ mapGraph (Function.Embedding.sigmaMk i) (E i) := by
  obtain ⟨j, d, hd, rfl⟩ := (mem_indexedUnion E g).mp hg
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hv
  have hji : j = i := congrArg Sigma.fst hu
  subst j
  exact mapGraph_mem_of_mem _ _ _ hd

theorem indexed_edge_same_index (E : ∀ i, Hypergraph (V i)) (g : Finset (Sigma V))
    (hg : g ∈ indexedUnion E) (x y : Sigma V) (hx : x ∈ g) (hy : y ∈ g) :
    x.1 = y.1 := by
  obtain ⟨i, d, _, rfl⟩ := (mem_indexedUnion E g).mp hg
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hy
  have hix : i = x.1 := congrArg Sigma.fst hu
  have hiy : i = y.1 := congrArg Sigma.fst hv
  exact hix.symm.trans hiy

/-- The rank of a center is exactly its rank in its own component. -/
theorem fullRankAt_indexedUnion_iff (E : ∀ i, Hypergraph (V i)) (i : I) (v : V i) :
    FullRankAt (indexedUnion E) (Sigma.mk i v) ↔ FullRankAt (E i) v := by
  constructor
  · rintro ⟨w, hw⟩
    apply FiveWitness.valid_pull (Function.Embedding.sigmaMk i) (E i) v w
    refine ⟨hw.1, hw.2.1, ?_⟩
    intro j
    obtain ⟨hn, hm, hc, hl⟩ := hw.2.2 j
    exact ⟨hn, indexed_edge_of_center E i v _ hm hc, hc, hl⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.map (Function.Embedding.sigmaMk i),
      w.valid_map _ _ _ (indexed_edge_mem E i) v hw⟩

/-- Reflect a literal six-witness on tagged edges to its source component. -/
private theorem indexed_star_pull (E : ∀ i, Hypergraph (V i)) (i : I) (v : V i)
    (w : StarWitness (Sigma V)) (hc : w.center = Sigma.mk i v)
    (hw : w.Valid (indexedUnion E)) : HasBergeSixStar (E i) := by
  classical
  have hed (j : Fin 6) : ∃ d ∈ E i, d.map (Function.Embedding.sigmaMk i) = w.edge j := by
    apply (mem_mapGraph _ _ _).mp
    apply indexed_edge_of_center E i v _ (hw.2.2 j).2.1
    rw [← hc]
    exact (hw.2.2 j).2.2.1
  let edge : Fin 6 → Finset (V i) := fun j => Classical.choose (hed j)
  have hedge (j : Fin 6) : edge j ∈ E i ∧
      (edge j).map (Function.Embedding.sigmaMk i) = w.edge j :=
    Classical.choose_spec (hed j)
  have hlf (j : Fin 6) : ∃ u ∈ edge j, Sigma.mk i u = w.leaf j := by
    have hmem : w.leaf j ∈ (edge j).map (Function.Embedding.sigmaMk i) := by
      rw [(hedge j).2]
      exact (hw.2.2 j).2.2.2
    exact Finset.mem_map.mp hmem
  let leaf : Fin 6 → V i := fun j => Classical.choose (hlf j)
  have hleaf (j : Fin 6) : leaf j ∈ edge j ∧ Sigma.mk i (leaf j) = w.leaf j :=
    Classical.choose_spec (hlf j)
  refine ⟨⟨v, leaf, edge⟩, ?_, ?_, ?_⟩
  · intro j k h
    apply hw.1
    rw [← (hleaf j).2, ← (hleaf k).2]
    exact congrArg (Sigma.mk i) h
  · intro j k h
    apply hw.2.1
    rw [← (hedge j).2, ← (hedge k).2]
    exact congrArg (Finset.map (Function.Embedding.sigmaMk i)) h
  · intro j
    refine ⟨?_, (hedge j).1, ?_, (hleaf j).1⟩
    · intro h
      change leaf j = v at h
      apply (hw.2.2 j).1
      rw [← (hleaf j).2, hc, h]
    · apply (Finset.mem_map' (Function.Embedding.sigmaMk i)).mp
      rw [(hedge j).2]
      change Sigma.mk i v ∈ w.edge j
      rw [← hc]
      exact (hw.2.2 j).2.2.1

theorem hasStar_indexedUnion_iff (E : ∀ i, Hypergraph (V i)) :
    HasBergeSixStar (indexedUnion E) ↔ ∃ i, HasBergeSixStar (E i) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.center.1, indexed_star_pull E w.center.1 w.center.2 w (by cases w.center; rfl) hw⟩
  · rintro ⟨i, hi⟩
    exact hasStar_map (Function.Embedding.sigmaMk i) _ _ (indexed_edge_mem E i) hi

theorem indexedUnion_uniform (E : ∀ i, Hypergraph (V i))
    (h : ∀ i, ThreeUniform (E i)) : ThreeUniform (indexedUnion E) := by
  intro g hg
  obtain ⟨i, d, hd, rfl⟩ := (mem_indexedUnion E _).mp hg
  rw [Finset.card_map, h i d hd]

theorem indexedUnion_insert (E : ∀ i, Hypergraph (V i)) (i : I) (e : Finset (V i)) :
    indexedUnion (Function.update E i (insert e (E i))) =
      insert (e.map (Function.Embedding.sigmaMk i)) (indexedUnion E) := by
  ext g
  rw [mem_indexedUnion, Finset.mem_insert, mem_indexedUnion]
  constructor
  · rintro ⟨j, d, hd, rfl⟩
    by_cases h : j = i
    · subst j
      rw [Function.update_self, Finset.mem_insert] at hd
      rcases hd with rfl | hd
      · exact Or.inl rfl
      · exact Or.inr ⟨i, d, hd, rfl⟩
    · rw [Function.update_of_ne h] at hd
      exact Or.inr ⟨j, d, hd, rfl⟩
  · rintro (rfl | ⟨j, d, hd, rfl⟩)
    · exact ⟨i, e, by simp, rfl⟩
    · refine ⟨j, d, ?_, rfl⟩
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
        exact Finset.mem_insert_of_mem hd
      · rwa [Function.update_of_ne h]

theorem indexedUnion_saturated_components (E : ∀ i, Hypergraph (V i))
    (hs : BergeSixStarSaturated (indexedUnion E)) (i : I) :
    BergeSixStarSaturated (E i) := by
  have hfree (j : I) : ¬ HasBergeSixStar (E j) :=
    fun h => hs.2.1 ((hasStar_indexedUnion_iff E).mpr ⟨j, h⟩)
  refine ⟨?_, hfree i, ?_⟩
  · intro e he
    have h := hs.1 _ (indexed_edge_mem E i e he)
    rwa [Finset.card_map] at h
  · intro e hc hm
    have hmissing : e.map (Function.Embedding.sigmaMk i) ∉ indexedUnion E := by
      intro h
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      have hmem := indexed_edge_of_center E i v _ h
        (Finset.mem_map_of_mem (Function.Embedding.sigmaMk i) hv)
      obtain ⟨d, hd, heq⟩ := (mem_mapGraph _ _ _).mp hmem
      exact hm ((Finset.map_injective _ heq) ▸ hd)
    have hstar := hs.2.2 _ (by rwa [Finset.card_map]) hmissing
    rw [← indexedUnion_insert] at hstar
    obtain ⟨j, hj⟩ := (hasStar_indexedUnion_iff _).mp hstar
    by_cases h : j = i
    · subst j
      rwa [Function.update_self] at hj
    · rw [Function.update_of_ne h] at hj
      exact False.elim (hfree j hj)

/-- A set is mixed if it contains vertices of two different components. -/
def IndexedMixed (e : Finset (Sigma V)) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, x.1 ≠ y.1

theorem indexedUnion_saturated_iff_mixed [∀ i, Fintype (V i)]
    (E : ∀ i, Hypergraph (V i)) (hE : ∀ i, BergeSixStarSaturated (E i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      ∀ e : Finset (Sigma V), e.card = 3 → IndexedMixed e →
        ∃ x ∈ e, FullRankAt (indexedUnion E) x := by
  classical
  constructor
  · intro hs e hc ⟨x, hx, y, hy, hxy⟩
    have hm : e ∉ indexedUnion E :=
      fun he => hxy (indexed_edge_same_index E e he x y hx hy)
    exact insertion_has_full_center _ e hs.2.1 (hs.2.2 e hc hm)
  · intro h
    refine ⟨indexedUnion_uniform E (fun i => (hE i).1), ?_, ?_⟩
    · rintro hs
      obtain ⟨i, hi⟩ := (hasStar_indexedUnion_iff E).mp hs
      exact (hE i).2.1 hi
    · intro e hc hm
      by_cases hmix : IndexedMixed e
      · obtain ⟨v, hv, w, hw⟩ := h e hc hmix
        have hex : ∃ u ∈ e, v.1 ≠ u.1 := by
          obtain ⟨x, hx, y, hy, hxy⟩ := hmix
          by_cases hvi : v.1 = x.1
          · exact ⟨y, hy, fun hh => hxy (hvi.symm.trans hh)⟩
          · exact ⟨x, hx, hvi⟩
        obtain ⟨u, hu, hvu⟩ := hex
        apply extend_five _ v u e w hw
        · intro heq
          exact hvu (congrArg Sigma.fst heq.symm)
        · intro j hj
          exact hvu (indexed_edge_same_index E (w.edge j) (hw.2.2 j).2.1
            v u (hw.2.2 j).2.2.1 (hj ▸ (hw.2.2 j).2.2.2))
        · exact hm
        · exact hv
        · exact hu
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
        let d : Finset (V x.1) := univ.filter fun v => Sigma.mk x.1 v ∈ e
        have heq : d.map (Function.Embedding.sigmaMk x.1) = e := by
          ext y
          constructor
          · intro hy
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
            exact (Finset.mem_filter.mp hv).2
          · intro hy
            have hij : y.1 = x.1 := by
              by_contra hn
              exact hmix ⟨y, hy, x, hx, hn⟩
            obtain ⟨j, u⟩ := y
            change j = x.1 at hij
            subst j
            exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
        have hcard : d.card = 3 := by rw [← Finset.card_map (Function.Embedding.sigmaMk x.1), heq, hc]
        have hmissing : d ∉ E x.1 := by
          intro hd
          exact hm (heq ▸ indexed_edge_mem E x.1 d hd)
        have hs := (hE x.1).2.2 d hcard hmissing
        have hu := (hasStar_indexedUnion_iff (Function.update E x.1 (insert d (E x.1)))).mpr
          ⟨x.1, by simpa only [Function.update_self] using hs⟩
        rwa [indexedUnion_insert, heq] at hu

section Finite
variable [∀ i, Fintype (V i)]

theorem deficientVertices_indexedUnion (E : ∀ i, Hypergraph (V i)) :
    deficientVertices (indexedUnion E) = univ.sigma (fun i => deficientVertices (E i)) := by
  ext x
  obtain ⟨i, v⟩ := x
  simp [fullRankAt_indexedUnion_iff]

theorem deficientCount_indexedUnion (E : ∀ i, Hypergraph (V i)) :
    deficientCount (indexedUnion E) = ∑ i, deficientCount (E i) := by
  unfold deficientCount
  rw [deficientVertices_indexedUnion, Finset.card_sigma]

/-- A mixed triple of deficient vertices exists precisely when there are at
least three deficient vertices overall and two components with positive counts. -/
theorem indexed_no_mixed_deficient_triple_iff_counts (E : ∀ i, Hypergraph (V i)) :
    (¬ ∃ e : Finset (Sigma V), e.card = 3 ∧
      e ⊆ deficientVertices (indexedUnion E) ∧ IndexedMixed e) ↔
      (∀ i j, i ≠ j → deficientCount (E i) = 0 ∨ deficientCount (E j) = 0) ∨
      (∑ i, deficientCount (E i)) ≤ 2 := by
  classical
  let D := deficientVertices (indexedUnion E)
  have hD : D = univ.sigma (fun i => deficientVertices (E i)) :=
    deficientVertices_indexedUnion E
  have hcard : D.card = ∑ i, deficientCount (E i) := deficientCount_indexedUnion E
  constructor
  · intro hn
    by_contra h
    push_neg at h
    obtain ⟨⟨i, j, hij, hi, hj⟩, hsum⟩ := h
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (deficientVertices (E i)).card by
      change 0 < deficientCount (E i); omega)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (deficientVertices (E j)).card by
      change 0 < deficientCount (E j); omega)
    let x : Sigma V := ⟨i, v⟩
    let y : Sigma V := ⟨j, u⟩
    have hxy : x ≠ y := fun heq => hij (congrArg Sigma.fst heq)
    have hx : x ∈ D := by rw [hD]; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hv⟩
    have hy : y ∈ D := by rw [hD]; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hu⟩
    have hlt : ({x, y} : Finset (Sigma V)).card < D.card := by
      rw [Finset.card_pair hxy, hcard]
      omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
    have hxz : x ≠ z := fun heq => hzn (heq ▸ Finset.mem_insert_self x {y})
    have hyz : y ≠ z := fun heq => hzn (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    apply hn
    exact ⟨{x, y, z}, Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩,
      Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)),
      ⟨x, by simp, y, by simp, hij⟩⟩
  · rintro (h | h) ⟨e, he, hsub, x, hx, y, hy, hxy⟩
    · have hx' := hsub hx
      have hy' := hsub hy
      change x ∈ D at hx'
      change y ∈ D at hy'
      rw [hD] at hx' hy'
      rcases h x.1 y.1 hxy with hzero | hzero
      · have hx'' := (Finset.mem_sigma.mp hx').2
        rw [Finset.card_eq_zero.mp hzero] at hx''
        exact Finset.not_mem_empty _ hx''
      · have hy'' := (Finset.mem_sigma.mp hy').2
        rw [Finset.card_eq_zero.mp hzero] at hy''
        exact Finset.not_mem_empty _ hy''
    · have hle := Finset.card_le_card hsub
      change e.card ≤ D.card at hle
      rw [he, hcard] at hle
      omega

/-- Exact saturation for every finite indexed family of literal hypergraphs.
The family can be empty, and the component vertex types can be heterogeneous. -/
theorem indexedUnion_saturated_iff_components_counts (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      (∀ i, BergeSixStarSaturated (E i)) ∧
      ((∀ i j, i ≠ j → deficientCount (E i) = 0 ∨ deficientCount (E j) = 0) ∨
        (∑ i, deficientCount (E i)) ≤ 2) := by
  classical
  constructor
  · intro hs
    have hE := indexedUnion_saturated_components E hs
    refine ⟨hE, (indexed_no_mixed_deficient_triple_iff_counts E).mp ?_⟩
    rintro ⟨e, hc, hsub, hmix⟩
    obtain ⟨x, hx, hfull⟩ := (indexedUnion_saturated_iff_mixed E hE).mp hs e hc hmix
    exact (mem_deficientVertices _ x).mp (hsub hx) hfull
  · rintro ⟨hE, hcount⟩
    apply (indexedUnion_saturated_iff_mixed E hE).mpr
    intro e hc hmix
    by_contra hn
    apply (indexed_no_mixed_deficient_triple_iff_counts E).mpr hcount
    refine ⟨e, hc, ?_, hmix⟩
    intro x hx
    exact (mem_deficientVertices _ x).mpr (fun hfull => hn ⟨x, hx, hfull⟩)

end Finite

#print axioms fullRankAt_indexedUnion_iff
#print axioms hasStar_indexedUnion_iff
#print axioms indexedUnion_saturated_components
#print axioms indexedUnion_saturated_iff_mixed
#print axioms deficientVertices_indexedUnion
#print axioms deficientCount_indexedUnion
#print axioms indexed_no_mixed_deficient_triple_iff_counts
#print axioms indexedUnion_saturated_iff_components_counts

end CampaignII.Berge.Padding
