import CampaignII.BergeNextDefectExclusions

/-! Structural exclusions for the fifteen-vertex, total-defect-thirty residual. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An exterior vertex of two disjoint regular blocks can use only
an exterior pair or one of the at most four port triples. -/
theorem two_regular_blocks_exterior_degree_bound (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (C P A B : Finset V)
    (h : RegularNineBlock E C P) (h' : RegularNineBlock E A B)
    (hd : Disjoint (C ∪ P) (A ∪ B))
    (x : V) (hx : x ∉ (C ∪ P) ∪ (A ∪ B)) :
    degree E x ≤ (Fintype.card V-13).choose 2+4 := by
  classical
  let R := univ \ ((C ∪ P) ∪ (A ∪ B))
  let T := (incident E x).filter (fun e => e ⊆ R)
  let F (a : V) := (incident E a).filter (fun e => ¬ e.erase a ⊆ C)
  let G (a : V) := (incident E a).filter (fun e => ¬ e.erase a ⊆ A)
  have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
  have hR : R.card = Fintype.card V-12 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,
      Finset.card_union_of_disjoint hd,h.block_card_six E C P,h'.block_card_six E A B]
  have hTsub : T.image (fun e => e.erase x) ⊆ (R.erase x).powersetCard 2 := by
    apply link_image_subset E x hs.1 T (Finset.filter_subset _ _)
    intro e he y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
      (Finset.mem_filter.mp he).2 (Finset.mem_erase.mp hy).2⟩
  have hT := Finset.card_le_card hTsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_powersetCard,
    Finset.card_erase_of_mem hxR,hR] at hT
  have hT' : T.card ≤ (Fintype.card V-13).choose 2 := by
    simpa only [Nat.sub_sub,show 12+1=13 by decide] using hT
  have hcover : incident E x ⊆ T ∪ (P.biUnion F ∪ B.biUnion G) := by
    intro e he
    by_cases hsub : e ⊆ R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hsub⟩)
    · have hmeet : ∃ a ∈ e, a ∈ (C ∪ P) ∪ (A ∪ B) := by
        apply Classical.byContradiction
        intro hn
        exact hsub (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => hn ⟨a,ha,hh⟩⟩)
      obtain ⟨a,ha,haAll⟩ := hmeet
      rcases Finset.mem_union.mp haAll with haCP|haAB
      · have haP : a ∈ P := by
          rcases Finset.mem_union.mp haCP with haC | haP
          · have hclosed := edge_subset_closed E a e (Finset.mem_filter.mp he).1 ha
            rw [h.core_closed a haC] at hclosed
            exact False.elim (hx (Finset.mem_union_left _ (hclosed (Finset.mem_filter.mp he).2)))
          · exact haP
        have hxa : x ≠ a := fun hh => hx (hh.symm ▸ haAll)
        have hnx : x ∉ C := fun hh => hx (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
        have heF : e ∈ F a := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,ha⟩,
            fun hh => hnx (hh (Finset.mem_erase.mpr ⟨hxa,(Finset.mem_filter.mp he).2⟩))⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a,haP,heF⟩))
      · have haB : a ∈ B := by
          rcases Finset.mem_union.mp haAB with haA | haB
          · have hclosed := edge_subset_closed E a e (Finset.mem_filter.mp he).1 ha
            rw [h'.core_closed a haA] at hclosed
            exact False.elim (hx (Finset.mem_union_right _ (hclosed (Finset.mem_filter.mp he).2)))
          · exact haB
        have hxa : x ≠ a := fun hh => hx (hh.symm ▸ haAll)
        have hnx : x ∉ A := fun hh => hx (Finset.mem_union_right _ (Finset.mem_union_left _ hh))
        have heG : e ∈ G a := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,ha⟩,
            fun hh => hnx (hh (Finset.mem_erase.mpr ⟨hxa,(Finset.mem_filter.mp he).2⟩))⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,haB,heG⟩))
  have hF : (P.biUnion F).card ≤ 2 := by
    calc
      _ ≤ ∑ a ∈ P, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, (1:ℕ) := Finset.sum_le_sum (fun a ha =>
        regular_port_crossing_card_le E C a (h.regular_port a ha))
      _ = _ := by simp [h.ports_card]
  have hG : (B.biUnion G).card ≤ 2 := by
    calc
      _ ≤ ∑ a ∈ B, (G a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, (1:ℕ) := Finset.sum_le_sum (fun a ha =>
        regular_port_crossing_card_le E A a (h'.regular_port a ha))
      _ = _ := by simp [h'.ports_card]
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hFG := Finset.card_union_le (P.biUnion F) (B.biUnion G)
  change degree E x ≤ T.card+(P.biUnion F ∪ B.biUnion G).card at hc
  omega

/-- Two disjoint regular blocks are impossible at order fifteen and
total defect at most thirty. -/
theorem fifteen_two_regular_blocks_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V = 15)
    (hD : totalDefect E ≤ 30) (C P A B : Finset V)
    (h : RegularNineBlock E C P) (h' : RegularNineBlock E A B)
    (hd : Disjoint (C ∪ P) (A ∪ B)) : False := by
  classical
  let R := univ \ ((C ∪ P) ∪ (A ∪ B))
  have hR : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      Finset.card_union_of_disjoint hd,h.block_card_six E C P,h'.block_card_six E A B]
  have hA := (h.defect_bounds E C P).1
  have hB := (h'.defect_bounds E A B).1
  have hsum : 15 ≤ ∑ x ∈ R, (10-degree E x) := by
    calc
      _ = ∑ _x ∈ R, (5:ℕ) := by simp [hR]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have hh := two_regular_blocks_exterior_degree_bound E hs C P A B h h' hd x
          (Finset.mem_sdiff.mp hx).2
        rw [hn] at hh
        norm_num [Nat.choose] at hh
        omega)
  have hsplit : (∑ x ∈ R, (10-degree E x)) +
      (∑ x ∈ C ∪ P, (10-degree E x)) + (∑ x ∈ A ∪ B, (10-degree E x)) = totalDefect E := by
    rw [add_assoc,← Finset.sum_union hd,← Finset.sum_union
      (Finset.disjoint_sdiff : Disjoint ((C ∪ P) ∪ (A ∪ B)) (univ \ ((C ∪ P) ∪ (A ∪ B)))).symm,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rfl
  omega

end CampaignII.Berge
#print axioms CampaignII.Berge.two_regular_blocks_exterior_degree_bound
#print axioms CampaignII.Berge.fifteen_two_regular_blocks_impossible
