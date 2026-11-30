import CampaignII.BergeCertificate

/-! Semantic disjoint-union padding for Berge six-stars.
The statements use literal hyperedges, not codes or enumeration. -/

namespace CampaignII.Berge.Padding

open Finset

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Embed every hyperedge by an injection of vertices. -/
def mapGraph (f : V ↪ W) (E : Hypergraph V) : Hypergraph W :=
  E.map (Finset.mapEmbedding f).toEmbedding

theorem mem_mapGraph (f : V ↪ W) (E : Hypergraph V) (e : Finset W) :
    e ∈ mapGraph f E ↔ ∃ d ∈ E, d.map f = e := by
  exact Finset.mem_map

theorem mapGraph_card (f : V ↪ W) (E : Hypergraph V) :
    (mapGraph f E).card = E.card := Finset.card_map _

theorem mapGraph_uniform (f : V ↪ W) (E : Hypergraph V)
    (hE : ThreeUniform E) : ThreeUniform (mapGraph f E) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := (mem_mapGraph f E e).mp he
  rw [Finset.card_map]
  exact hE d hd

/-- Disjoint union on a disjoint sum of vertex types. -/
def disjointUnion (E : Hypergraph V) (F : Hypergraph W) : Hypergraph (V ⊕ W) :=
  mapGraph Function.Embedding.inl E ∪ mapGraph Function.Embedding.inr F

theorem left_edge_mem (E : Hypergraph V) (F : Hypergraph W)
    (e : Finset V) (he : e ∈ E) :
    e.map Function.Embedding.inl ∈ disjointUnion E F := by
  apply Finset.mem_union_left
  exact (mem_mapGraph _ _ _).mpr ⟨e, he, rfl⟩

theorem right_edge_mem (E : Hypergraph V) (F : Hypergraph W)
    (e : Finset W) (he : e ∈ F) :
    e.map Function.Embedding.inr ∈ disjointUnion E F := by
  apply Finset.mem_union_right
  exact (mem_mapGraph _ _ _).mpr ⟨e, he, rfl⟩

private theorem inl_not_mem_map_inr (v : V) (e : Finset W) :
    Sum.inl v ∉ e.map (Function.Embedding.inr : W ↪ V ⊕ W) := by
  intro h
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h
  cases hu

private theorem inr_not_mem_map_inl (v : W) (e : Finset V) :
    Sum.inr v ∉ e.map (Function.Embedding.inl : V ↪ V ⊕ W) := by
  intro h
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h
  cases hu

theorem disjointUnion_uniform (E : Hypergraph V) (F : Hypergraph W)
    (hE : ThreeUniform E) (hF : ThreeUniform F) :
    ThreeUniform (disjointUnion E F) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact mapGraph_uniform _ E hE e he
  · exact mapGraph_uniform _ F hF e he

/-- For three-uniform components, the two embedded edge sets are disjoint,
and their cardinalities add. (The empty hyperedge could otherwise coincide.) -/
theorem disjointUnion_card (E : Hypergraph V) (F : Hypergraph W)
    (hE : ThreeUniform E) : (disjointUnion E F).card = E.card + F.card := by
  have hd : Disjoint (mapGraph (Function.Embedding.inl : V ↪ V ⊕ W) E)
      (mapGraph (Function.Embedding.inr : W ↪ V ⊕ W) F) := by
    apply Finset.disjoint_left.mpr
    intro g hg hf
    obtain ⟨e, he, hge⟩ := (mem_mapGraph _ E g).mp hg
    obtain ⟨d, _, hgd⟩ := (mem_mapGraph _ F g).mp hf
    have hn : e.Nonempty := Finset.card_pos.mp (by rw [hE e he]; decide)
    obtain ⟨v, hv⟩ := hn
    have hm : Sum.inl v ∈ e.map (Function.Embedding.inl : V ↪ V ⊕ W) :=
      Finset.mem_map_of_mem _ hv
    rw [hge, ← hgd] at hm
    exact inl_not_mem_map_inr v d hm
  unfold disjointUnion
  rw [Finset.card_union_of_disjoint hd, mapGraph_card, mapGraph_card]

/-- A Berge star transports along a vertex embedding into any hypergraph
containing all the mapped edges. -/
theorem hasStar_map (f : V ↪ W) (E : Hypergraph V) (F : Hypergraph W)
    (hmap : ∀ e ∈ E, e.map f ∈ F)
    (hstar : HasBergeSixStar E) : HasBergeSixStar F := by
  obtain ⟨w, hl, he, hw⟩ := hstar
  refine ⟨⟨f w.center, fun i => f (w.leaf i), fun i => (w.edge i).map f⟩,
    ?_, ?_, ?_⟩
  · intro i j hij
    exact hl i j (f.injective hij)
  · intro i j hij
    exact he i j (Finset.map_injective f hij)
  · intro i
    obtain ⟨hne, hm, hc, hu⟩ := hw i
    exact ⟨fun h => hne (f.injective h), hmap _ hm,
      Finset.mem_map_of_mem f hc, Finset.mem_map_of_mem f hu⟩

/-- If a witness has center in the image of an embedding and all its
edges are mapped edges, it reflects to a witness in the source graph. -/
private theorem hasStar_pull (f : V ↪ W) (E : Hypergraph V)
    (w : StarWitness W) (v : V) (hc : w.center = f v)
    (hl : ∀ i j, w.leaf i = w.leaf j → i = j)
    (he : ∀ i j, w.edge i = w.edge j → i = j)
    (hw : ∀ i, w.leaf i ≠ w.center ∧ w.center ∈ w.edge i ∧ w.leaf i ∈ w.edge i)
    (hm : ∀ i, w.edge i ∈ mapGraph f E) :
    HasBergeSixStar E := by
  classical
  have hed (i : Fin 6) : ∃ e ∈ E, e.map f = w.edge i :=
    (mem_mapGraph f E _).mp (hm i)
  let edge : Fin 6 → Finset V := fun i => Classical.choose (hed i)
  have hedge (i : Fin 6) : edge i ∈ E ∧ (edge i).map f = w.edge i :=
    Classical.choose_spec (hed i)
  have hlf (i : Fin 6) : ∃ u ∈ edge i, f u = w.leaf i := by
    apply Finset.mem_map.mp
    rw [(hedge i).2]
    exact (hw i).2.2
  let leaf : Fin 6 → V := fun i => Classical.choose (hlf i)
  have hleaf (i : Fin 6) : leaf i ∈ edge i ∧ f (leaf i) = w.leaf i :=
    Classical.choose_spec (hlf i)
  refine ⟨⟨v, leaf, edge⟩, ?_, ?_, ?_⟩
  · intro i j h
    apply hl i j
    rw [← (hleaf i).2, ← (hleaf j).2]
    exact congrArg f h
  · intro i j h
    apply he i j
    rw [← (hedge i).2, ← (hedge j).2]
    exact congrArg (Finset.map f) h
  · intro i
    refine ⟨?_, (hedge i).1, ?_, (hleaf i).1⟩
    · intro h
      change leaf i = v at h
      apply (hw i).1
      rw [hc, ← (hleaf i).2, h]
    · apply (Finset.mem_map' f).mp
      rw [(hedge i).2, ← hc]
      exact (hw i).2.1

/-- Every Berge star in a disjoint union already occurs in one component. -/
theorem hasStar_disjointUnion_iff (E : Hypergraph V) (F : Hypergraph W) :
    HasBergeSixStar (disjointUnion E F) ↔
      HasBergeSixStar E ∨ HasBergeSixStar F := by
  constructor
  · rintro ⟨w, hl, he, hw⟩
    have hi (i : Fin 6) : w.leaf i ≠ w.center ∧
        w.center ∈ w.edge i ∧ w.leaf i ∈ w.edge i :=
      ⟨(hw i).1, (hw i).2.2⟩
    cases hc : w.center with
    | inl v =>
      apply Or.inl
      apply hasStar_pull Function.Embedding.inl E w v hc hl he hi
      intro i
      rcases Finset.mem_union.mp (hw i).2.1 with hm | hm
      · exact hm
      · obtain ⟨e, _, heq⟩ := (mem_mapGraph Function.Embedding.inr F _).mp hm
        have h : Sum.inl v ∈ e.map (Function.Embedding.inr : W ↪ V ⊕ W) := by
          rw [heq, ← hc]
          exact (hw i).2.2.1
        exact False.elim (inl_not_mem_map_inr v e h)
    | inr v =>
      apply Or.inr
      apply hasStar_pull Function.Embedding.inr F w v hc hl he hi
      intro i
      rcases Finset.mem_union.mp (hw i).2.1 with hm | hm
      · obtain ⟨e, _, heq⟩ := (mem_mapGraph Function.Embedding.inl E _).mp hm
        have h : Sum.inr v ∈ e.map (Function.Embedding.inl : V ↪ V ⊕ W) := by
          rw [heq, ← hc]
          exact (hw i).2.2.1
        exact False.elim (inr_not_mem_map_inl v e h)
      · exact hm
  · rintro (h | h)
    · exact hasStar_map Function.Embedding.inl E (disjointUnion E F)
        (left_edge_mem E F) h
    · exact hasStar_map Function.Embedding.inr F (disjointUnion E F)
        (right_edge_mem E F) h

theorem disjointUnion_free (E : Hypergraph V) (F : Hypergraph W)
    (hE : ¬ HasBergeSixStar E) (hF : ¬ HasBergeSixStar F) :
    ¬ HasBergeSixStar (disjointUnion E F) := by
  intro h
  rcases (hasStar_disjointUnion_iff E F).mp h with h | h
  · exact hE h
  · exact hF h

/-- A five-matching at a specified center, with distinct leaves and distinct
representative incident hyperedges. -/
structure FiveWitness (V : Type*) where
  leaf : Fin 5 → V
  edge : Fin 5 → Finset V

def FiveWitness.Valid (E : Hypergraph V) (v : V) (w : FiveWitness V) : Prop :=
  Function.Injective w.leaf ∧ Function.Injective w.edge ∧
    ∀ i, w.leaf i ≠ v ∧ w.edge i ∈ E ∧ v ∈ w.edge i ∧ w.leaf i ∈ w.edge i

def FullRankAt (E : Hypergraph V) (v : V) : Prop :=
  ∃ w : FiveWitness V, w.Valid E v

def FullRank (E : Hypergraph V) : Prop := ∀ v, FullRankAt E v

def FiveWitness.map (f : V ↪ W) (w : FiveWitness V) : FiveWitness W :=
  ⟨fun i => f (w.leaf i), fun i => (w.edge i).map f⟩

theorem FiveWitness.valid_map (f : V ↪ W) (E : Hypergraph V) (F : Hypergraph W)
    (hmap : ∀ e ∈ E, e.map f ∈ F) (v : V) (w : FiveWitness V)
    (hw : w.Valid E v) : (w.map f).Valid F (f v) := by
  obtain ⟨hl, he, hi⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hl (f.injective hij)
  · intro i j hij
    exact he (Finset.map_injective f hij)
  · intro i
    obtain ⟨hn, hm, hc, hu⟩ := hi i
    exact ⟨fun h => hn (f.injective h), hmap _ hm,
      Finset.mem_map_of_mem f hc, Finset.mem_map_of_mem f hu⟩

/-- Extend a five-matching by one new edge and one previously unused leaf. -/
theorem extend_five (E : Hypergraph V) (v u : V) (e : Finset V)
    (w : FiveWitness V) (hw : w.Valid E v) (huv : u ≠ v)
    (hu : ∀ i, u ≠ w.leaf i) (hne : e ∉ E)
    (hv : v ∈ e) (hleaf : u ∈ e) :
    HasBergeSixStar (insert e E) := by
  obtain ⟨hl, he, hi⟩ := hw
  let leaves : Fin 6 → V := Fin.cases u w.leaf
  let edges : Fin 6 → Finset V := Fin.cases e w.edge
  have hnew (i : Fin 5) : e ≠ w.edge i := by
    intro h
    exact hne (h ▸ (hi i).2.1)
  refine ⟨⟨v, leaves, edges⟩, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        rfl
      · intro h
        exact False.elim (hu j' (by simpa [leaves] using h))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        exact False.elim (hu i' (by simpa [leaves] using h.symm))
      · intro h
        have h' : i' = j' := hl (by simpa [leaves] using h)
        exact congrArg Fin.succ h'
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        rfl
      · intro h
        exact False.elim (hnew j' (by simpa [edges] using h))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        exact False.elim (hnew i' (by simpa [edges] using h.symm))
      · intro h
        have h' : i' = j' := he (by simpa [edges] using h)
        exact congrArg Fin.succ h'
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact ⟨huv, Finset.mem_insert_self _ _, hv, hleaf⟩
    · obtain ⟨hn, hm, hc, hl'⟩ := hi i'
      exact ⟨hn, Finset.mem_insert_of_mem hm, hc, hl'⟩

theorem disjointUnion_fullRank (E : Hypergraph V) (F : Hypergraph W)
    (hE : FullRank E) (hF : FullRank F) :
    FullRank (disjointUnion E F) := by
  intro v
  cases v with
  | inl v =>
    obtain ⟨w, hw⟩ := hE v
    exact ⟨w.map Function.Embedding.inl,
      w.valid_map Function.Embedding.inl E _ (left_edge_mem E F) v hw⟩
  | inr v =>
    obtain ⟨w, hw⟩ := hF v
    exact ⟨w.map Function.Embedding.inr,
      w.valid_map Function.Embedding.inr F _ (right_edge_mem E F) v hw⟩

/-- A missing edge entirely in the left component is saturated there;
the resulting six-star transports to the union with that edge inserted. -/
private theorem insert_left_star (E : Hypergraph V) (F : Hypergraph W)
    (hs : BergeSixStarSaturated E) (e : Finset V)
    (hc : e.card = 3) (hm : e.map Function.Embedding.inl ∉ disjointUnion E F) :
    HasBergeSixStar (insert (e.map Function.Embedding.inl) (disjointUnion E F)) := by
  have hmissing : e ∉ E := fun he => hm (left_edge_mem E F e he)
  apply hasStar_map Function.Embedding.inl (insert e E) _
    (fun d hd => ?_) (hs.2.2 e hc hmissing)
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (left_edge_mem E F d hd)

private theorem insert_right_star (E : Hypergraph V) (F : Hypergraph W)
    (hs : BergeSixStarSaturated F) (e : Finset W)
    (hc : e.card = 3) (hm : e.map Function.Embedding.inr ∉ disjointUnion E F) :
    HasBergeSixStar (insert (e.map Function.Embedding.inr) (disjointUnion E F)) := by
  have hmissing : e ∉ F := fun he => hm (right_edge_mem E F e he)
  apply hasStar_map Function.Embedding.inr (insert e F) _
    (fun d hd => ?_) (hs.2.2 e hc hmissing)
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (right_edge_mem E F d hd)

/-- Cross-component insertion uses a five-matching on the right and
a new leaf on the left. -/
theorem insert_cross_star (E : Hypergraph V) (F : Hypergraph W)
    (v : V) (u : W) (e : Finset (V ⊕ W))
    (hu : FullRankAt F u) (hv : Sum.inl v ∈ e) (hu' : Sum.inr u ∈ e)
    (hm : e ∉ disjointUnion E F) :
    HasBergeSixStar (insert e (disjointUnion E F)) := by
  obtain ⟨w, hw⟩ := hu
  have hvalid := w.valid_map Function.Embedding.inr F (disjointUnion E F)
    (right_edge_mem E F) u hw
  apply extend_five (disjointUnion E F) (Sum.inr u) (Sum.inl v) e
    (w.map Function.Embedding.inr) hvalid
  · intro h
    cases h
  · intro i h
    change Sum.inl v = Sum.inr (w.leaf i) at h
    cases h
  · exact hm
  · exact hu'
  · exact hv

/-- One saturated base and one full-rank saturated summand suffice for
saturation of the literal disjoint union. No full-rank assumption on the
base is required. -/
theorem disjointUnion_saturated (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F)
    (hrank : FullRank F) : BergeSixStarSaturated (disjointUnion E F) := by
  refine ⟨disjointUnion_uniform E F hE.1 hF.1,
    disjointUnion_free E F hE.2.1 hF.2.1, ?_⟩
  intro e hc hm
  classical
  by_cases hl : ∃ v : V, Sum.inl v ∈ e
  · by_cases hr : ∃ u : W, Sum.inr u ∈ e
    · obtain ⟨v, hv⟩ := hl
      obtain ⟨u, hu⟩ := hr
      exact insert_cross_star E F v u e (hrank u) hv hu hm
    · have heq : e.toLeft.map (Function.Embedding.inl : V ↪ V ⊕ W) = e := by
        ext x
        cases x with
        | inl v => exact (Finset.mem_map' _).trans Finset.mem_toLeft
        | inr u =>
          exact iff_of_false (inr_not_mem_map_inl u e.toLeft) (fun hu => hr ⟨u,hu⟩)
      have hcard : e.toLeft.card = 3 := by
        rw [← Finset.card_map (Function.Embedding.inl : V ↪ V ⊕ W), heq, hc]
      rw [← heq] at hm ⊢
      exact insert_left_star E F hE e.toLeft hcard hm
  · have heq : e.toRight.map (Function.Embedding.inr : W ↪ V ⊕ W) = e := by
      ext x
      cases x with
      | inl v =>
        exact iff_of_false (inl_not_mem_map_inr v e.toRight) (fun hv => hl ⟨v,hv⟩)
      | inr u => exact (Finset.mem_map' _).trans Finset.mem_toRight
    have hcard : e.toRight.card = 3 := by
      rw [← Finset.card_map (Function.Embedding.inr : W ↪ V ⊕ W), heq, hc]
    rw [← heq] at hm ⊢
    exact insert_right_star E F hF e.toRight hcard hm

#print axioms hasStar_disjointUnion_iff
#print axioms disjointUnion_card
#print axioms extend_five
#print axioms disjointUnion_fullRank
#print axioms disjointUnion_saturated

end CampaignII.Berge.Padding
