import CampaignII.BergeDeficitSevenProfile

/-! Literal edge rigidity at deficit seven. Each regular block consists of
four core triples and twelve port/core triples. The only further residual
edge consists of the three wide ports. -/
namespace CampaignII.Berge.Padding
open Finset CampaignII.Berge
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- All triples on the core, together with the triples formed by adjoining
one port to a pair of core vertices. -/
def regularBlockEdges (C P : Finset V) : Hypergraph V :=
  C.powersetCard 3 ∪ P.biUnion (fun a => (C.powersetCard 2).image (insert a))

theorem regularBlockEdges_subset (E : Hypergraph V) (C P : Finset V)
    (h : RegularNineBlock E C P) : regularBlockEdges C P ⊆ E := by
  intro e he
  rcases Finset.mem_union.mp he with hc | hp
  · exact h.core_edges hc
  · obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r,hr,heq⟩ := Finset.mem_image.mp he
    rw [← heq]
    exact (h.regular_port a ha).complete E C a r hr

theorem regularBlockEdges_vertices (C P : Finset V) (e : Finset V)
    (he : e ∈ regularBlockEdges C P) : e ⊆ C ∪ P := by
  rcases Finset.mem_union.mp he with hc | hp
  · exact (Finset.mem_powersetCard.mp hc).1.trans Finset.subset_union_left
  · obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    exact Finset.insert_subset (Finset.mem_union_right C ha)
      ((Finset.mem_powersetCard.mp hr).1.trans Finset.subset_union_left)

theorem regularBlockEdges_has_core (C P : Finset V) (e : Finset V)
    (he : e ∈ regularBlockEdges C P) : ∃ v ∈ e, v ∈ C := by
  rcases Finset.mem_union.mp he with hc | hp
  · obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hc
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact ⟨v,hv,hsub hv⟩
  · obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hr
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
    exact ⟨v,Finset.mem_insert_of_mem hv,hsub hv⟩

/-- A literal edge containing a core vertex is one of the block triples. -/
theorem edge_touching_regular_core (E : Hypergraph V) (hu : ThreeUniform E)
    (C P : Finset V) (h : RegularNineBlock E C P) (e : Finset V) (he : e ∈ E)
    (v : V) (hv : v ∈ e) (hvC : v ∈ C) : e ∈ regularBlockEdges C P := by
  classical
  have hsub := edge_subset_closed E v e he hv
  rw [h.core_closed v hvC] at hsub
  have hcard := hu e he
  by_cases hC : e ⊆ C
  · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hC,hcard⟩)
  · have hex : ∃ a ∈ e, a ∉ C := by
      by_contra hh
      apply hC
      intro a ha
      by_contra haC
      exact hh ⟨a,ha,haC⟩
    obtain ⟨a,ha,haC⟩ := hex
    have haP := (Finset.mem_union.mp (hsub ha)).resolve_left haC
    have hva : v ≠ a := fun h' => haC (h' ▸ hvC)
    have hpair : e.erase a ⊆ C := by
      intro x hx
      by_contra hxC
      exact (h.regular_port a haP).no_mixed_pair E C a e he ha v x hvC hxC hva
        (Finset.mem_erase.mp hx).1 hv (Finset.mem_erase.mp hx).2
    have h2 : (e.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hcard]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,haP,
      Finset.mem_image.mpr ⟨e.erase a,Finset.mem_powersetCard.mpr ⟨hpair,h2⟩,
        Finset.insert_erase ha⟩⟩)

/-- An edge through a regular port, disjoint from its core, forces the
port to have degree seven. -/
theorem port_exterior_edge_degree_seven (E : Hypergraph V)
    (C : Finset V) (a : V) (h : RegularCorePort E C a)
    (e : Finset V) (he : e ∈ E) (ha : a ∈ e) (hd : Disjoint e C) : degree E a = 7 := by
  rcases h with ⟨h6,hN,hl⟩ | h7
  · exfalso
    have hm := edge_erased_mem_link E a e he ha
    rw [hl] at hm
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (e.erase a).card by omega)
    exact (Finset.disjoint_left.mp hd) (Finset.mem_erase.mp hx).2 (hsub hx)
  · exact h7.1

theorem regularBlockEdges_card (C P : Finset V) (hC : C.card = 4)
    (hP : P.card = 2) (hd : Disjoint C P) : (regularBlockEdges C P).card = 16 := by
  classical
  let F : V → Finset (Finset V) := fun a => (C.powersetCard 2).image (insert a)
  have hF (a : V) (ha : a ∈ P) : (F a).card = 6 := by
    have haC : a ∉ C := fun hh => (Finset.disjoint_left.mp hd) hh ha
    have hinj : Set.InjOn (insert a : Finset V → Finset V) (↑(C.powersetCard 2) : Set (Finset V)) := by
      intro r hr s hs heq
      have har : a ∉ r := fun hh => haC ((Finset.mem_powersetCard.mp hr).1 hh)
      have has : a ∉ s := fun hh => haC ((Finset.mem_powersetCard.mp hs).1 hh)
      have h' := congrArg (fun t : Finset V => t.erase a) heq
      simpa [Finset.erase_insert har,Finset.erase_insert has] using h'
    change ((C.powersetCard 2).image (insert a)).card = 6
    rw [Finset.card_image_of_injOn hinj,Finset.card_powersetCard,hC]
    decide
  have hpair : (↑P : Set V).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨r,hr,heq⟩ := Finset.mem_image.mp he
    obtain ⟨s,hs,heq'⟩ := Finset.mem_image.mp he'
    have haE : a ∈ e := by rw [← heq]; simp
    rw [← heq'] at haE
    have haS := (Finset.mem_insert.mp haE).resolve_left hab
    exact (Finset.disjoint_left.mp hd) ((Finset.mem_powersetCard.mp hs).1 haS) ha
  have hsep : Disjoint (C.powersetCard 3) (P.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a,ha,he'⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨r,hr,heq⟩ := Finset.mem_image.mp he'
    have haE : a ∈ e := by rw [← heq]; simp
    exact (Finset.disjoint_left.mp hd) ((Finset.mem_powersetCard.mp he).1 haE) ha
  change (C.powersetCard 3 ∪ P.biUnion F).card = 16
  rw [Finset.card_union_of_disjoint hsep,Finset.card_powersetCard,hC,
    Finset.card_biUnion hpair]
  have hsum : (∑ a ∈ P, (F a).card) = 12 := by
    calc
      _ = ∑ _a ∈ P, (6:ℕ) := Finset.sum_congr rfl hF
      _ = _ := by simp [hP]
  rw [hsum]
  decide

variable [Fintype V]

/-- The full literal residual edge set at deficit seven. The set of
degree-seven vertices itself is its only triple outside the two blocks. -/
theorem deficit_seven_exact_residual_edges (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hD : totalDefect E = 21) :
    ∃ C P D Q : Finset V, RegularNineBlock E C P ∧ RegularNineBlock E D Q ∧
      Disjoint (C ∪ P) (D ∪ Q) ∧ (C ∪ P) ∪ (D ∪ Q) = Finset.univ \ highVertices E ∧
      let W := Finset.univ.filter (fun v => degree E v = 7)
      W.card = 3 ∧ W ⊆ P ∪ Q ∧
      E.filter (fun e => e ⊆ Finset.univ \ highVertices E) =
        regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W} := by
  classical
  obtain ⟨C,P,D,Q,h,h',hd,hZ⟩ := deficit_seven_two_regular_blocks E hs q hn hD
  obtain ⟨hprofile,_,hW,_,_,_⟩ := deficit_seven_exact_profile E hs q hn hD
  let Z := Finset.univ \ highVertices E
  let W := Finset.univ.filter (fun v => degree E v = 7)
  change (C ∪ P) ∪ (D ∪ Q) = Z at hZ
  change W.card = 3 at hW
  have hWsub : W ⊆ P ∪ Q := by
    intro v hv
    have hv7 := (Finset.mem_filter.mp hv).2
    have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => by
      have := (Finset.mem_filter.mp hh).2
      omega⟩
    rw [← hZ] at hvZ
    rcases Finset.mem_union.mp hvZ with hl | hr
    · rcases Finset.mem_union.mp hl with hc | hp
      · have := h.core_nine v hc; omega
      · exact Finset.mem_union_left _ hp
    · rcases Finset.mem_union.mp hr with hc | hp
      · have := h'.core_nine v hc; omega
      · exact Finset.mem_union_right _ hp
  have classify (e : Finset V) (he : e ∈ E) (heZ : e ⊆ Z) :
      e ∈ regularBlockEdges C P ∨ e ∈ regularBlockEdges D Q ∨ e = W := by
    by_cases hc : ∃ v ∈ e, v ∈ C
    · obtain ⟨v,hv,hvc⟩ := hc
      exact Or.inl (edge_touching_regular_core E hs.1 C P h e he v hv hvc)
    by_cases hc' : ∃ v ∈ e, v ∈ D
    · obtain ⟨v,hv,hvc⟩ := hc'
      exact Or.inr (Or.inl (edge_touching_regular_core E hs.1 D Q h' e he v hv hvc))
    have heC : Disjoint e C := Finset.disjoint_left.mpr (fun v hv hvc => hc ⟨v,hv,hvc⟩)
    have heD : Disjoint e D := Finset.disjoint_left.mpr (fun v hv hvc => hc' ⟨v,hv,hvc⟩)
    have hsub : e ⊆ W := by
      intro v hv
      have hvZ := heZ hv
      rw [← hZ] at hvZ
      have hv7 : degree E v = 7 := by
        rcases Finset.mem_union.mp hvZ with hl | hr
        · have hp := (Finset.mem_union.mp hl).resolve_left (fun hh => hc ⟨v,hv,hh⟩)
          exact port_exterior_edge_degree_seven E C v (h.regular_port v hp) e he hv heC
        · have hp := (Finset.mem_union.mp hr).resolve_left (fun hh => hc' ⟨v,hv,hh⟩)
          exact port_exterior_edge_degree_seven E D v (h'.regular_port v hp) e he hv heD
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv7⟩
    exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hW,hs.1 e he])))
  have hWedge : W ∈ E := by
    obtain ⟨a,ha,ha7⟩ := h.some_wide
    have haZ : a ∈ Z := by rw [← hZ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    have hreg := h.regular_port a ha
    rcases hreg with ⟨ha6,_,_⟩ | ⟨_,p,hp,hCp,hN,hl⟩
    · omega
    have he : insert a p ∈ E := link_pair_lifts E a p (by rw [hl]; simp)
    have heZ : insert a p ⊆ Z :=
      (deficit_seven_residual_twelve E hs q hn hD).2.1 a haZ _
        (Finset.mem_filter.mpr ⟨he,by simp⟩)
    have hlow (v : V) (hv : v ∈ insert a p) : degree E v ≤ 7 := by
      rcases Finset.mem_insert.mp hv with rfl | hvp
      · omega
      · have hvN : v ∈ shadowNeighbors E a := by rw [hN]; exact Finset.mem_union_right _ hvp
        have hvC : v ∉ C := fun hh => (Finset.disjoint_left.mp hCp) hh hvp
        have hc := (h.regular_port a ha).outside_codegree_one E C a v hvN hvC
        exact codegree_one_neighbor_low E hs.1 hs.2.1 a v hvN hc
    rcases classify (insert a p) he heZ with hB | hB' | heq
    · obtain ⟨v,hv,hvC⟩ := regularBlockEdges_has_core C P _ hB
      have := h.core_nine v hvC
      have := hlow v hv
      omega
    · obtain ⟨v,hv,hvC⟩ := regularBlockEdges_has_core D Q _ hB'
      have := h'.core_nine v hvC
      have := hlow v hv
      omega
    · rwa [heq] at he
  have hWZ : W ⊆ Z := by
    intro v hv
    rw [← hZ]
    rcases Finset.mem_union.mp (hWsub hv) with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hq)
  refine ⟨C,P,D,Q,h,h',hd,hZ,hW,hWsub,?_⟩
  change E.filter (fun e => e ⊆ Z) = regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W}
  ext e
  constructor
  · intro he
    obtain ⟨he,heZ⟩ := Finset.mem_filter.mp he
    rcases classify e he heZ with hl | hr | hw
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hw)
  · intro he
    rcases Finset.mem_union.mp he with hB | hw
    · rcases Finset.mem_union.mp hB with hl | hr
      · exact Finset.mem_filter.mpr ⟨regularBlockEdges_subset E C P h hl,
          (regularBlockEdges_vertices C P e hl).trans (hZ ▸ Finset.subset_union_left)⟩
      · exact Finset.mem_filter.mpr ⟨regularBlockEdges_subset E D Q h' hr,
          (regularBlockEdges_vertices D Q e hr).trans (hZ ▸ Finset.subset_union_right)⟩
    · have heq := Finset.mem_singleton.mp hw
      subst e
      exact Finset.mem_filter.mpr ⟨hWedge,hWZ⟩

/-- The three edge families in the residual description are disjoint,
and the literal induced edge count is thirty-three. -/
theorem deficit_seven_residual_edge_count (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hD : totalDefect E = 21) :
    (E.filter (fun e => e ⊆ Finset.univ \ highVertices E)).card = 33 := by
  classical
  obtain ⟨C,P,D,Q,h,h',hd,_,hW,_,hE⟩ :=
    deficit_seven_exact_residual_edges E hs q hn hD
  let W := Finset.univ.filter (fun v => degree E v = 7)
  change E.filter (fun e => e ⊆ Finset.univ \ highVertices E) =
    regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W} at hE
  have hdis : Disjoint (regularBlockEdges C P) (regularBlockEdges D Q) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨v,hv,hvC⟩ := regularBlockEdges_has_core C P e he
    exact (Finset.disjoint_left.mp hd) (Finset.mem_union_left _ hvC)
      (regularBlockEdges_vertices D Q e he' hv)
  have hnW : W ∉ regularBlockEdges C P ∪ regularBlockEdges D Q := by
    intro hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨v,hv,hvC⟩ := regularBlockEdges_has_core C P W hw
      have hv7 := (Finset.mem_filter.mp hv).2
      have hv9 := h.core_nine v hvC
      omega
    · obtain ⟨v,hv,hvD⟩ := regularBlockEdges_has_core D Q W hw
      have hv7 := (Finset.mem_filter.mp hv).2
      have hv9 := h'.core_nine v hvD
      omega
  have hdW : Disjoint (regularBlockEdges C P ∪ regularBlockEdges D Q) {W} := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hnW ((Finset.mem_singleton.mp he') ▸ he)
  rw [hE,Finset.card_union_of_disjoint hdW,Finset.card_union_of_disjoint hdis,
    regularBlockEdges_card C P h.core_card h.ports_card h.disjoint,
    regularBlockEdges_card D Q h'.core_card h'.ports_card h'.disjoint,
    Finset.card_singleton]

/-- Direct edge-deficit formulation of the literal rigidity result. -/
theorem edge_deficit_seven_exact_residual_edges (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hE : E.card + 7 = 20*q) :
    ∃ C P D Q : Finset V, RegularNineBlock E C P ∧ RegularNineBlock E D Q ∧
      Disjoint (C ∪ P) (D ∪ Q) ∧ (C ∪ P) ∪ (D ∪ Q) = Finset.univ \ highVertices E ∧
      let W := Finset.univ.filter (fun v => degree E v = 7)
      W.card = 3 ∧ W ⊆ P ∪ Q ∧
      E.filter (fun e => e ⊆ Finset.univ \ highVertices E) =
        regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W} := by
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  exact deficit_seven_exact_residual_edges E hs q hn (by omega)

end CampaignII.Berge.Padding

#print axioms CampaignII.Berge.Padding.regularBlockEdges_subset
#print axioms CampaignII.Berge.Padding.regularBlockEdges_vertices
#print axioms CampaignII.Berge.Padding.regularBlockEdges_has_core
#print axioms CampaignII.Berge.Padding.edge_touching_regular_core
#print axioms CampaignII.Berge.Padding.port_exterior_edge_degree_seven
#print axioms CampaignII.Berge.Padding.regularBlockEdges_card
#print axioms CampaignII.Berge.Padding.deficit_seven_exact_residual_edges
#print axioms CampaignII.Berge.Padding.deficit_seven_residual_edge_count
#print axioms CampaignII.Berge.Padding.edge_deficit_seven_exact_residual_edges
#check CampaignII.Berge.Padding.edge_deficit_seven_exact_residual_edges
#check CampaignII.Berge.Padding.deficit_seven_residual_edge_count
