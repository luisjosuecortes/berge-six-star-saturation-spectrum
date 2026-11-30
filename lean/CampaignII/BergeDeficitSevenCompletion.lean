import CampaignII.BergeDeficitSevenAmbient
import CampaignII.BergeUnionObstructionCount
import CampaignII.BergeDeficit7
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Saturated completions of unions of deficient degree-six components.
Every new edge must be a deficient triple, and these triples must form
a matching. No search over extensions is needed. -/
namespace CampaignII.Berge.Padding
open Finset CampaignII.Berge

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem star_mono_completion {E G : Hypergraph V}
    (h : E ⊆ G) : HasBergeSixStar E → HasBergeSixStar G := by
  rintro ⟨w,hl,he,hw⟩
  exact ⟨w,hl,he,fun i => ⟨(hw i).1,h (hw i).2.1,(hw i).2.2⟩⟩

omit [Fintype V] in
private theorem shadow_mono_completion {E G : Hypergraph V}
    (h : E ⊆ G) (v : V) : shadowNeighbors E v ⊆ shadowNeighbors G v := by
  intro u hu
  obtain ⟨e,he,hv,hu,hne⟩ := (mem_shadowNeighbors E v u).mp hu
  exact (mem_shadowNeighbors G v u).mpr ⟨e,h he,hv,hu,hne⟩

/-- A matching of actual triples of deficient vertices. -/
def DeficientTripleMatching (E M : Hypergraph V) : Prop :=
  M ⊆ (deficientVertices E).powersetCard 3 ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- A base system in which exactly the deficient triples can be inserted
without a star, and deficient centers have degree six and no deficient
shadow neighbors. -/
structure DeficientCompletionBase (E : Hypergraph V) : Prop where
  uniform : ThreeUniform E
  free : ¬ HasBergeSixStar E
  allowed : ∀ e : Finset V, e.card = 3 → e ∉ E →
    (¬ HasBergeSixStar (insert e E) ↔ e ⊆ deficientVertices E)
  six : ∀ v ∈ deficientVertices E, degree E v = 6
  separate : ∀ v ∈ deficientVertices E, ∀ x ∈ deficientVertices E,
    x ∉ shadowNeighbors E v

/-- No old edge can be a triple of deficient vertices. -/
theorem DeficientCompletionBase.triple_missing (E : Hypergraph V)
    (h : DeficientCompletionBase E) (e : Finset V)
    (he : e ∈ (deficientVertices E).powersetCard 3) : e ∉ E := by
  intro hm
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨v,hv,w,hw,hne⟩ := Finset.one_lt_card.mp (show 1 < e.card by omega)
  exact h.separate v (hsub hv) w (hsub hw)
    ((mem_shadowNeighbors E v w).mpr ⟨e,hm,hv,hw,Ne.symm hne⟩)

/-- A matching of deficient triples always gives a star-free extension. -/
theorem deficient_matching_free (E M : Hypergraph V)
    (hf : ¬ HasBergeSixStar E) (h : DeficientTripleMatching E M) :
    ¬ HasBergeSixStar (E ∪ M) := by
  classical
  rintro ⟨w,hl,he,hw⟩
  by_cases hnew : ∃ i, w.edge i ∈ M
  · obtain ⟨i,hi⟩ := hnew
    let e := w.edge i
    have heD := (Finset.mem_powersetCard.mp (h.1 hi)).1
    have hs : HasBergeSixStar (insert e E) := by
      refine ⟨w,hl,he,fun j => ⟨(hw j).1,?_,(hw j).2.2⟩⟩
      rcases Finset.mem_union.mp (hw j).2.1 with hj | hj
      · exact Finset.mem_insert_of_mem hj
      · apply Finset.mem_insert.mpr
        left
        by_contra hn
        exact (Finset.disjoint_left.mp (h.2 _ hj _ hi hn))
          (hw j).2.2.1 (hw i).2.2.1
    obtain ⟨v,hv,hfull⟩ := insertion_has_full_center E e hf hs
    exact (mem_deficientVertices E v).mp (heD hv) hfull
  · apply hf
    refine ⟨w,hl,he,fun i => ⟨(hw i).1,?_,(hw i).2.2⟩⟩
    exact (Finset.mem_union.mp (hw i).2.1).resolve_right (fun hi => hnew ⟨i,hi⟩)

/-- Two distinct new deficient triples sharing a vertex force a star:
degree at least eight and at least six shadow neighbors contradict the
certified degree-eight shadow theorem. -/
theorem overlapping_deficient_triples_star (E M : Hypergraph V)
    (h : DeficientCompletionBase E) (hU : ThreeUniform (E ∪ M))
    (hM : M ⊆ (deficientVertices E).powersetCard 3)
    (e f : Finset V) (he : e ∈ M) (hf : f ∈ M) (hef : e ≠ f)
    (v : V) (hv : v ∈ e) (hv' : v ∈ f) :
    HasBergeSixStar (E ∪ M) := by
  classical
  by_contra hn
  let G := E ∪ M
  have hsub : E ⊆ G := Finset.subset_union_left
  have heD := (Finset.mem_powersetCard.mp (hM he)).1
  have hfD := (Finset.mem_powersetCard.mp (hM hf)).1
  have hvD := heD hv
  have heE := h.triple_missing E e (hM he)
  have hfE := h.triple_missing E f (hM hf)
  have h6 := h.six v hvD
  have hinc : insert e (insert f (incident E v)) ⊆ incident G v := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ he,hv⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf,hv'⟩
      · obtain ⟨ha,hav⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hsub ha,hav⟩
  have hefinc : e ∉ insert f (incident E v) := by
    intro ha
    rcases Finset.mem_insert.mp ha with h | ha
    · exact hef h
    · exact heE (Finset.mem_filter.mp ha).1
  have hfinc : f ∉ incident E v := fun ha => hfE (Finset.mem_filter.mp ha).1
  have h8 := Finset.card_le_card hinc
  rw [Finset.card_insert_of_not_mem hefinc,Finset.card_insert_of_not_mem hfinc] at h8
  change degree E v + 1 + 1 ≤ degree G v at h8
  have hold4 := deficient_high_degree_shadow_four E h.uniform v
    ((mem_deficientVertices E v).mp hvD) (by omega)
  have hnew2 : (e.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv,(Finset.mem_powersetCard.mp (hM he)).2]
  have hdis : Disjoint (shadowNeighbors E v) (e.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact h.separate v hvD x (heD (Finset.mem_erase.mp hx').2) hx
  have hNsub : shadowNeighbors E v ∪ e.erase v ⊆ shadowNeighbors G v := by
    apply Finset.union_subset (shadow_mono_completion hsub v)
    intro x hx
    exact (mem_shadowNeighbors G v x).mpr
      ⟨e,Finset.mem_union_right _ he,hv,(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1⟩
  have hN6 := Finset.card_le_card hNsub
  rw [Finset.card_union_of_disjoint hdis,hold4,hnew2] at hN6
  have hN5 := high_degree_shadow_five G hU hn v (by omega)
  omega

/-- Complete classification of star-free extensions by triples that
are not already edges of the base. -/
theorem deficient_completion_free_iff (E M : Hypergraph V)
    (h : DeficientCompletionBase E) (hU : ThreeUniform (E ∪ M))
    (hd : Disjoint E M) :
    ¬ HasBergeSixStar (E ∪ M) ↔ DeficientTripleMatching E M := by
  classical
  constructor
  · intro hf
    have hM : M ⊆ (deficientVertices E).powersetCard 3 := by
      intro e he
      have he3 := hU e (Finset.mem_union_right _ he)
      have hem : e ∉ E := fun hh => (Finset.disjoint_left.mp hd) hh he
      have hsub : insert e E ⊆ E ∪ M :=
        Finset.insert_subset (Finset.mem_union_right _ he) Finset.subset_union_left
      have hn : ¬ HasBergeSixStar (insert e E) := fun hh => hf (star_mono_completion hsub hh)
      exact Finset.mem_powersetCard.mpr ⟨(h.allowed e he3 hem).mp hn,he3⟩
    refine ⟨hM,?_⟩
    intro e he f hf' hef
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hf (overlapping_deficient_triples_star E M h hU hM e f he hf' hef v hv hv')
  · exact deficient_matching_free E M h.free

/-- The matching covers exactly three vertices per new edge. -/
theorem deficient_matching_covered_card (E M : Hypergraph V)
    (h : DeficientTripleMatching E M) :
    (M.biUnion id).card = 3*M.card := by
  classical
  have hd : (↑M : Set (Finset V)).PairwiseDisjoint id := by
    intro e he f hf hef
    exact h.2 e he f hf hef
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _e ∈ M, (3:ℕ) := Finset.sum_congr rfl
      (fun e he => (Finset.mem_powersetCard.mp (h.1 he)).2)
    _ = _ := by simp [Nat.mul_comm]

theorem deficient_matching_covered_subset (E M : Hypergraph V)
    (h : DeficientTripleMatching E M) :
    M.biUnion id ⊆ deficientVertices E := by
  intro v hv
  obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_powersetCard.mp (h.1 he)).1 hv

private theorem matching_insert_uncovered (E M : Hypergraph V)
    (h : DeficientTripleMatching E M) (e : Finset V)
    (he : e ∈ (deficientVertices E \ M.biUnion id).powersetCard 3) :
    DeficientTripleMatching E (insert e M) := by
  have heD := Finset.mem_powersetCard.mp he
  have heP : e ∈ (deficientVertices E).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨fun v hv => (Finset.mem_sdiff.mp (heD.1 hv)).1,heD.2⟩
  have hedis (f : Finset V) (hf : f ∈ M) : Disjoint e f := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp (heD.1 hv)).2 (Finset.mem_biUnion.mpr ⟨f,hf,hv'⟩)
  refine ⟨Finset.insert_subset heP h.1,?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with hae | ha'
  · rcases Finset.mem_insert.mp hb with hbe | hb'
    · exact False.elim (hab (hae.trans hbe.symm))
    · rw [hae]
      exact hedis b hb'
  · rcases Finset.mem_insert.mp hb with hbe | hb'
    · rw [hbe]
      exact (hedis a ha').symm
    · exact h.2 a ha' b hb' hab

/-- A star-free matching extension is saturated exactly when at most
two original deficient vertices remain uncovered. -/
theorem deficient_completion_saturated_iff (E M : Hypergraph V)
    (h : DeficientCompletionBase E) (hU : ThreeUniform (E ∪ M))
    (hd : Disjoint E M) :
    BergeSixStarSaturated (E ∪ M) ↔
      DeficientTripleMatching E M ∧ (deficientVertices E \ M.biUnion id).card ≤ 2 := by
  classical
  constructor
  · intro hs
    have hm := (deficient_completion_free_iff E M h hU hd).mp hs.2.1
    refine ⟨hm,?_⟩
    by_contra hn
    have h3 : 3 ≤ (deficientVertices E \ M.biUnion id).card := by omega
    obtain ⟨e,he⟩ := Finset.powersetCard_nonempty.mpr h3
    have heD := Finset.mem_powersetCard.mp he
    have heE := h.triple_missing E e
      (Finset.mem_powersetCard.mpr ⟨fun v hv => (Finset.mem_sdiff.mp (heD.1 hv)).1,heD.2⟩)
    have heM : e ∉ M := by
      intro hh
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact (Finset.mem_sdiff.mp (heD.1 hv)).2 (Finset.mem_biUnion.mpr ⟨e,hh,hv⟩)
    have hmiss : e ∉ E ∪ M := fun hh => (Finset.mem_union.mp hh).elim heE heM
    have hf := deficient_matching_free E (insert e M) h.free (matching_insert_uncovered E M hm e he)
    have hstar := hs.2.2 e heD.2 hmiss
    have hEq : insert e (E ∪ M) = E ∪ insert e M := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_union]
      tauto
    rw [hEq] at hstar
    exact hf hstar
  · rintro ⟨hm,hleft⟩
    refine ⟨hU,deficient_matching_free E M h.free hm,?_⟩
    intro e he3 hmiss
    have heE : e ∉ E := fun he => hmiss (Finset.mem_union_left _ he)
    have heM : e ∉ M := fun he => hmiss (Finset.mem_union_right _ he)
    by_contra hn
    have heD : e ⊆ deficientVertices E := by
      apply (h.allowed e he3 heE).mp
      intro hs
      apply hn
      apply star_mono_completion (E := insert e E) (G := insert e (E ∪ M)) _ hs
      exact Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    have hEq : insert e (E ∪ M) = E ∪ insert e M := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_union]
      tauto
    rw [hEq] at hn
    have hU' : ThreeUniform (E ∪ insert e M) := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact h.uniform f hf
      · rcases Finset.mem_insert.mp hf with rfl | hf
        · exact he3
        · exact hU f (Finset.mem_union_right _ hf)
    have hd' : Disjoint E (insert e M) := by
      apply Finset.disjoint_left.mpr
      intro f hf hf'
      rcases Finset.mem_insert.mp hf' with rfl | hf'
      · exact heE hf
      · exact (Finset.disjoint_left.mp hd) hf hf'
    have hm' := (deficient_completion_free_iff E (insert e M) h hU' hd').mp hn
    have hsub : e ⊆ deficientVertices E \ M.biUnion id := by
      intro v hv
      apply Finset.mem_sdiff.mpr
      refine ⟨heD hv,?_⟩
      intro hv'
      obtain ⟨f,hf,hv'⟩ := Finset.mem_biUnion.mp hv'
      have hef : e ≠ f := fun hh => heM (hh.symm ▸ hf)
      exact (Finset.disjoint_left.mp (hm'.2 e (Finset.mem_insert_self _ _) f
        (Finset.mem_insert_of_mem hf) hef)) hv hv'
    have hcard := Finset.card_le_card hsub
    omega

/-- Consequently every saturated extension adds exactly floor(d/3)
triples, where d is the original number of deficient vertices. -/
theorem deficient_completion_added_count (E M : Hypergraph V)
    (h : DeficientCompletionBase E) (hU : BergeSixStarSaturated (E ∪ M))
    (hd : Disjoint E M) : M.card = deficientCount E / 3 := by
  obtain ⟨hm,hleft⟩ := (deficient_completion_saturated_iff E M h hU.1 hd).mp hU
  have hcard := Finset.card_sdiff_add_card_eq_card (deficient_matching_covered_subset E M hm)
  rw [deficient_matching_covered_card E M hm] at hcard
  change _ + _ = deficientCount E at hcard
  omega


/-- Every base admits a saturated completion by greedily maximal deficient
triple matching. Choosing a maximal cardinality among the finite families
is an existence proof, not an enumeration. -/
theorem deficient_completion_exists (E : Hypergraph V) (h : DeficientCompletionBase E) :
    ∃ M : Hypergraph V, Disjoint E M ∧ BergeSixStarSaturated (E ∪ M) := by
  classical
  let X := ((deficientVertices E).powersetCard 3).powerset.filter
    (fun M => DeficientTripleMatching E M)
  have hX : X.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    exact ⟨Finset.empty_subset _,fun e he => False.elim (Finset.not_mem_empty _ he)⟩
  obtain ⟨M,hMX,hmax⟩ := Finset.exists_max_image X Finset.card hX
  have hm := (Finset.mem_filter.mp hMX).2
  have hd : Disjoint E M := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact h.triple_missing E e (hm.1 he') he
  have hu : ThreeUniform (E ∪ M) := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact h.uniform e he
    · exact (Finset.mem_powersetCard.mp (hm.1 he)).2
  refine ⟨M,hd,(deficient_completion_saturated_iff E M h hu hd).mpr ⟨hm,?_⟩⟩
  by_contra hn
  obtain ⟨e,he⟩ := Finset.powersetCard_nonempty.mpr
    (show 3 ≤ (deficientVertices E \ M.biUnion id).card by omega)
  have heM : e ∉ M := by
    intro hh
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact (Finset.mem_sdiff.mp (hsub hv)).2 (Finset.mem_biUnion.mpr ⟨e,hh,hv⟩)
  have hm' := matching_insert_uncovered E M hm e he
  have hMX' : insert e M ∈ X := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hm'.1,hm'⟩
  have hle := hmax _ hMX'
  rw [Finset.card_insert_of_not_mem heM] at hle
  omega

section Family
variable {I : Type*} [DecidableEq I] [Fintype I]
  {W : I → Type*} [∀ i, DecidableEq (W i)] [∀ i, Fintype (W i)]

omit [∀ i, Fintype (W i)] in
/-- Incident edges in a tagged component are exactly its original
incident edges mapped into the whole union. -/
theorem degree_indexedUnion_completion (E : ∀ i, Hypergraph (W i))
    (i : I) (v : W i) :
    degree (indexedUnion E) (Sigma.mk i v) = degree (E i) v := by
  have heq : incident (indexedUnion E) (Sigma.mk i v) =
      mapGraph (Function.Embedding.sigmaMk i) (incident (E i) v) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
      obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp (indexed_edge_of_center E i v e he hv)
      have hv' : v ∈ d := by
        apply (Finset.mem_map' (Function.Embedding.sigmaMk i)).mp
        rwa [heq]
      exact (mem_mapGraph _ _ _).mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hv'⟩,heq⟩
    · intro he
      obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp he
      obtain ⟨hd,hv⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨indexed_edge_mem E i d hd,Finset.mem_map_of_mem _ hv⟩
  change (incident (indexedUnion E) (Sigma.mk i v)).card = (incident (E i) v).card
  rw [heq,mapGraph_card]

/-- Families of saturated summands with at most one deficient vertex
each, of degree six whenever present, are matching-completion bases. -/
theorem indexedUnion_completion_base (E : ∀ i, Hypergraph (W i))
    (hs : ∀ i, BergeSixStarSaturated (E i))
    (hOne : ∀ i, deficientCount (E i) ≤ 1)
    (hSix : ∀ i, ∀ v ∈ deficientVertices (E i), degree (E i) v = 6) :
    DeficientCompletionBase (indexedUnion E) := by
  classical
  let U := indexedUnion E
  have hempty (i : I) : insideDeficientTriples E i = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [insideDeficientTriples_card]
    exact Nat.choose_eq_zero_of_lt (by have := hOne i; omega)
  have hbi : univ.biUnion (insideDeficientTriples E) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
    rw [hempty i] at he
    exact Finset.not_mem_empty _ he
  have hfailed : failedInsertions U = (deficientVertices U).powersetCard 3 := by
    change failedInsertions (indexedUnion E) = _
    rw [failedInsertions_indexedUnion E hs,hbi,Finset.sdiff_empty]
  refine ⟨indexedUnion_uniform E (fun i => (hs i).1),?_,?_,?_,?_⟩
  · intro hf
    obtain ⟨i,hi⟩ := (hasStar_indexedUnion_iff E).mp hf
    exact (hs i).2.1 hi
  · intro e he3 he
    constructor
    · intro hn
      have hm : e ∈ failedInsertions U := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he3⟩,he,hn⟩
      rw [hfailed] at hm
      exact (Finset.mem_powersetCard.mp hm).1
    · intro hsub
      have hm : e ∈ failedInsertions U := hfailed.symm ▸
        Finset.mem_powersetCard.mpr ⟨hsub,he3⟩
      exact (Finset.mem_filter.mp hm).2.2
  · rintro ⟨i,v⟩ hv
    have hv' : v ∈ deficientVertices (E i) := (mem_deficientVertices _ _).mpr
      (fun hh => (mem_deficientVertices _ _).mp hv ((fullRankAt_indexedUnion_iff E i v).mpr hh))
    exact (degree_indexedUnion_completion E i v).trans (hSix i v hv')
  · rintro ⟨i,v⟩ hv ⟨j,w⟩ hw hn
    obtain ⟨e,he,hve,hwe,hne⟩ := (mem_shadowNeighbors U _ _).mp hn
    have hij : i = j := indexed_edge_same_index E e he _ _ hve hwe
    subst j
    have hv' : v ∈ deficientVertices (E i) := (mem_deficientVertices _ _).mpr
      (fun hh => (mem_deficientVertices _ _).mp hv ((fullRankAt_indexedUnion_iff E i v).mpr hh))
    have hw' : w ∈ deficientVertices (E i) := (mem_deficientVertices _ _).mpr
      (fun hh => (mem_deficientVertices _ _).mp hw ((fullRankAt_indexedUnion_iff E i w).mpr hh))
    have hEq : v = w := Finset.card_le_one.mp (hOne i) v hv' w hw'
    exact hne (congrArg (Sigma.mk i) hEq.symm)

/-- Exact initial obstruction count: one deficient vertex per deficient
summand means every triple of them is a missing failed insertion. -/
theorem indexedUnion_completion_obstruction_count (E : ∀ i, Hypergraph (W i))
    (hs : ∀ i, BergeSixStarSaturated (E i))
    (hOne : ∀ i, deficientCount (E i) ≤ 1) :
    (failedInsertions (indexedUnion E)).card = (∑ i, deficientCount (E i)).choose 3 := by
  rw [failedInsertions_indexedUnion_card E hs]
  have hsum : (∑ i, (deficientCount (E i)).choose 3) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Nat.choose_eq_zero_of_lt (by have := hOne i; omega)
  rw [hsum,Nat.sub_zero]

omit [∀ i, Fintype (W i)] in
/-- Tagged edge counts add for triple systems, since no edge is empty. -/
theorem indexedUnion_card_completion (E : ∀ i, Hypergraph (W i))
    (hu : ∀ i, ThreeUniform (E i)) : (indexedUnion E).card = ∑ i, (E i).card := by
  classical
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => mapGraph (Function.Embedding.sigmaMk i) (E i)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp he
    obtain ⟨a,ha,heq'⟩ := (mem_mapGraph _ _ _).mp he'
    have h3 := hu i d hd
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < d.card by omega)
    have hv' : Sigma.mk i v ∈ e := heq ▸ Finset.mem_map_of_mem _ hv
    rw [← heq'] at hv'
    obtain ⟨w,hw,h⟩ := Finset.mem_map.mp hv'
    exact hij (congrArg Sigma.fst h.symm)
  unfold indexedUnion
  rw [Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun i _ => mapGraph_card _ _)

/-- Any saturated deficit-seven summand has one deficient vertex, and
that vertex has degree six. -/
theorem deficit_seven_deficient_degree_exact (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (he : E.card+7=20*q) :
    deficientCount E = 1 ∧ ∀ v ∈ deficientVertices E, degree E v = 6 := by
  have hh := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hh
  have hp := deficit_seven_exact_profile E hs q hn (by omega)
  refine ⟨hp.2.2.2.2.1,?_⟩
  intro v hv
  have hle := mem_deficientVertices_degree_le_six E hs.1 v hv
  rcases hp.1 v with h | h | h | h <;> omega

/-- Components of deficit seven may have arbitrary multiples-of-six
orders. Full-rank summands of deficit zero may be included freely.
Every saturated extension adds exactly floor(t/3) edges and has the
specified total deficit, and at least one such extension exists. -/
theorem indexed_deficit_seven_completion (E : ∀ i, Hypergraph (W i))
    (q : I → ℕ) (hs : ∀ i, BergeSixStarSaturated (E i))
    (hn : ∀ i, Fintype.card (W i) = 6*q i)
    (hcase : ∀ i, (E i).card+7=20*q i ∨ ((E i).card=20*q i ∧ FullRank (E i))) :
    let U := indexedUnion E
    let t := ∑ i, deficientCount (E i)
    DeficientCompletionBase U ∧
    (failedInsertions U).card = t.choose 3 ∧
    (∃ M : Hypergraph (Sigma W), Disjoint U M ∧ BergeSixStarSaturated (U ∪ M)) ∧
    ∀ M : Hypergraph (Sigma W), Disjoint U M → BergeSixStarSaturated (U ∪ M) →
      M.card = t/3 ∧ (U ∪ M).card+7*t=20*(∑ i,q i)+t/3 := by
  classical
  let U := indexedUnion E
  let t := ∑ i, deficientCount (E i)
  have hOne : ∀ i, deficientCount (E i) ≤ 1 := by
    intro i
    rcases hcase i with he | he
    · rw [(deficit_seven_deficient_degree_exact (E i) (hs i) (q i) (hn i) he).1]
    · rw [(fullRank_iff_deficientCount_zero (E i)).mp he.2]
      omega
  have hSix : ∀ i, ∀ v ∈ deficientVertices (E i), degree (E i) v = 6 := by
    intro i v hv
    rcases hcase i with he | he
    · exact (deficit_seven_deficient_degree_exact (E i) (hs i) (q i) (hn i) he).2 v hv
    · exact False.elim ((mem_deficientVertices _ _).mp hv (he.2 v))
  have hBase := indexedUnion_completion_base E hs hOne hSix
  have hcount : U.card+7*t=20*(∑ i,q i) := by
    change (indexedUnion E).card+7*(∑ i, deficientCount (E i))=_
    rw [indexedUnion_card_completion E (fun i => (hs i).1),
      Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases hcase i with he | he
    · rw [(deficit_seven_deficient_degree_exact (E i) (hs i) (q i) (hn i) he).1]
      simpa using he
    · rw [(fullRank_iff_deficientCount_zero (E i)).mp he.2,he.1]
      simp
  refine ⟨hBase,indexedUnion_completion_obstruction_count E hs hOne,
    deficient_completion_exists U hBase,?_⟩
  intro M hd hm
  have hadded := deficient_completion_added_count U M hBase hm hd
  change M.card = t/3 ∧ _
  have hdef : deficientCount U = t := deficientCount_indexedUnion E
  rw [hdef] at hadded
  change M.card = t/3 at hadded
  refine ⟨hadded,?_⟩
  change (U ∪ M).card+7*t=20*(∑ i,q i)+t/3
  rw [Finset.card_union_of_disjoint hd,hadded]
  calc
    U.card+t/3+7*t = (U.card+7*t)+t/3 := by ac_rfl
    _ = 20*(∑ i,q i)+t/3 := congrArg (fun a : ℕ => a+t/3) hcount

end Family

#print axioms DeficientCompletionBase.triple_missing
#print axioms deficient_matching_free
#print axioms overlapping_deficient_triples_star
#print axioms deficient_completion_free_iff
#print axioms deficient_matching_covered_card
#print axioms deficient_matching_covered_subset
#print axioms deficient_completion_saturated_iff
#print axioms deficient_completion_added_count
#print axioms deficient_completion_exists
#print axioms degree_indexedUnion_completion
#print axioms indexedUnion_completion_base
#print axioms indexedUnion_completion_obstruction_count
#print axioms indexedUnion_card_completion
#print axioms deficit_seven_deficient_degree_exact
#print axioms indexed_deficit_seven_completion
#check indexed_deficit_seven_completion
#check deficient_completion_saturated_iff

/-- The fixed ambient canonical models really exist for every q>=2;
transport the already certified seed and its full-rank pads back through
the ambient classification. No seed certificate is regenerated. -/
theorem sevenAmbientModel_realized (q : ℕ) (hq : 2 ≤ q) :
    Fintype.card (SevenAmbient q) = 6*q ∧
      BergeSixStarSaturated (sevenAmbientModel q) ∧
      (sevenAmbientModel q).card+7=20*q := by
  obtain ⟨E,hs,hcard⟩ := Coded.Deficit7.exists_saturated_deficit
  obtain ⟨F,hF,hFc,_⟩ := exists_saturated_padding (q0 := 2) (q := q) E hq hs
  have hF7 : F.card+7=20*q := by omega
  obtain ⟨_,f,hEq⟩ := deficit_seven_ambient_iso F hF q (Fintype.card_fin _) hF7
  have hc := mapGraph_card f.toEmbedding (sevenAmbientModel q)
  rw [hEq] at hc
  have hV : Fintype.card (SevenAmbient q) = 6*q := by
    rw [Fintype.card_congr f,Fintype.card_fin]
  refine ⟨hV,(mapGraph_equiv_saturated_iff f _).mp (hEq.symm ▸ hF),?_⟩
  omega

/-- Repeated canonical residuals with independently chosen complete
padding. The initial obstruction count is exactly choose(t,3), and
every saturated completion has the same edge count. -/
theorem repeated_sevenAmbient_completion (t : ℕ) (q : Fin t → ℕ)
    (hq : ∀ i, 2 ≤ q i) :
    let U := indexedUnion (fun i => sevenAmbientModel (q i))
    (failedInsertions U).card = t.choose 3 ∧
    (∃ M : Hypergraph (Σ i, SevenAmbient (q i)), Disjoint U M ∧ BergeSixStarSaturated (U ∪ M)) ∧
    ∀ M : Hypergraph (Σ i, SevenAmbient (q i)), Disjoint U M →
      BergeSixStarSaturated (U ∪ M) →
      M.card = t/3 ∧ (U ∪ M).card+7*t=20*(∑ i,q i)+t/3 := by
  let E := fun i : Fin t => sevenAmbientModel (q i)
  have hn (i : Fin t) : Fintype.card (SevenAmbient (q i)) = 6*q i :=
    (sevenAmbientModel_realized (q i) (hq i)).1
  have hs (i : Fin t) : BergeSixStarSaturated (E i) :=
    (sevenAmbientModel_realized (q i) (hq i)).2.1
  have he (i : Fin t) : (E i).card+7=20*q i :=
    (sevenAmbientModel_realized (q i) (hq i)).2.2
  have h := indexed_deficit_seven_completion E q hs hn (fun i => Or.inl (he i))
  have hcnt : (∑ i, deficientCount (E i)) = t := by
    calc
      _ = ∑ _i : Fin t, (1:ℕ) := Finset.sum_congr rfl (fun i _ =>
        (deficit_seven_deficient_degree_exact (E i) (hs i) (q i) (hn i) (he i)).1)
      _ = _ := by simp
  change DeficientCompletionBase (indexedUnion E) ∧
    (failedInsertions (indexedUnion E)).card = (∑ i, deficientCount (E i)).choose 3 ∧
    (∃ M : Hypergraph (Σ i, SevenAmbient (q i)), Disjoint (indexedUnion E) M ∧
      BergeSixStarSaturated (indexedUnion E ∪ M)) ∧
    ∀ M : Hypergraph (Σ i, SevenAmbient (q i)), Disjoint (indexedUnion E) M →
      BergeSixStarSaturated (indexedUnion E ∪ M) →
      M.card = (∑ i, deficientCount (E i))/3 ∧
      (indexedUnion E ∪ M).card+7*(∑ i, deficientCount (E i))=20*(∑ i,q i)+(∑ i, deficientCount (E i))/3 at h
  rw [hcnt] at h
  exact h.2

#print axioms sevenAmbientModel_realized
#print axioms repeated_sevenAmbient_completion
#check repeated_sevenAmbient_completion
end CampaignII.Berge.Padding
