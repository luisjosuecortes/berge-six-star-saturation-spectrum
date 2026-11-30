import CampaignII.BergeNineEightExteriorBudget

/-! Literal crossing coverage for a high root with five shadow neighbors.
No assumption on the order, number of edges, or maximum degree is needed. -/
namespace CampaignII.Berge
open Finset
namespace NineEight
variable {V : Type*} [DecidableEq V] [Fintype V]

def chargeA (E : Hypergraph V) (v : V) : Finset V :=
  (shadowNeighbors E v).filter (fun x =>
    3 ≤ codegree E v x ∧ (degree E x ≤ 5 ∨ 6 ≤ (shadowNeighbors E x).card))

def chargeB (E : Hypergraph V) (v : V) : Finset V :=
  (shadowNeighbors E v).filter (fun x => codegree E v x = 2)

def chargeL (E : Hypergraph V) (v : V) : Finset V :=
  (shadowNeighbors E v).filter (fun x =>
    codegree E v x = 3 ∧ 6 ≤ degree E x ∧ (shadowNeighbors E x).card ≤ 5)

/-- A narrow codegree-three neighbor has at most one exterior shadow
neighbor, since its four inner shadow neighbors are all inside the root. -/
theorem chargeL_exterior_shadow (E : Hypergraph V) (v : V)
    (hinner : ∀ x ∈ shadowNeighbors E v,
      (innerShadow E v x).card = codegree E v x + 1) :
    ∀ x ∈ chargeL E v,
      (shadowNeighbors E x ∩ (univ \ closedNeighbors E v)).card ≤ 1 := by
  classical
  intro x hx
  obtain ⟨hxN,hcd,hd,hn⟩ := Finset.mem_filter.mp hx
  have hI := innerShadow_subset E v x
  have hIP := hI.trans Finset.inter_subset_right
  have hIS := hI.trans Finset.inter_subset_left
  have hdis : Disjoint (innerShadow E v x)
      (shadowNeighbors E x ∩ (univ \ closedNeighbors E v)) :=
    Finset.disjoint_sdiff.mono hIP Finset.inter_subset_right
  have hcard := Finset.card_le_card
    (Finset.union_subset hIS Finset.inter_subset_left :
      innerShadow E v x ∪ (shadowNeighbors E x ∩ (univ \ closedNeighbors E v))
        ⊆ shadowNeighbors E x)
  rw [Finset.card_union_of_disjoint hdis,hinner x hxN,hcd] at hcard
  omega

/-- If a crossing omits the full-charge vertices, its internal endpoints
are either codegree-two vertices or narrow codegree-three vertices.
A codegree-four narrow neighbor is locked inside the root's six-set. -/
private theorem crossing_endpoint_BL (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V)
    (hN : (shadowNeighbors E v).card = 5)
    (hcd : ∀ x ∈ shadowNeighbors E v, 2 ≤ codegree E v x ∧ codegree E v x ≤ 4)
    (e : Finset V) (he : e ∈ E) (heP : ¬e ⊆ closedNeighbors E v)
    (x : V) (hx : x ∈ e ∩ closedNeighbors E v)
    (hnA : x ∉ chargeA E v) :
    x ∈ chargeB E v ∨ x ∈ chargeL E v := by
  obtain ⟨hxe,hxP⟩ := Finset.mem_inter.mp hx
  have hv : v ∉ e := fun h => heP (edge_subset_closed E v e he h)
  have hxN : x ∈ shadowNeighbors E v := by
    rcases Finset.mem_insert.mp hxP with h | h
    · exact False.elim (hv (h ▸ hxe))
    · exact h
  obtain ⟨h2,h4⟩ := hcd x hxN
  by_cases h : codegree E v x = 2
  · exact Or.inl (Finset.mem_filter.mpr ⟨hxN,h⟩)
  have h3 : 3 ≤ codegree E v x := by omega
  have hna : ¬ (degree E x ≤ 5 ∨ 6 ≤ (shadowNeighbors E x).card) := by
    intro ha
    exact hnA (Finset.mem_filter.mpr ⟨hxN,h3,ha⟩)
  have h6 : 6 ≤ degree E x := by omega
  have h5 : (shadowNeighbors E x).card ≤ 5 := by
    have hn : ¬ 6 ≤ (shadowNeighbors E x).card := fun hh => hna (Or.inr hh)
    omega
  by_cases h' : codegree E v x = 4
  · have hlock := narrow_codegree_four_closed_eq E hs.1 v x hN hxN h' h5
    exact False.elim (heP (hlock ▸ edge_subset_closed E x e he hxe))
  · exact Or.inr (Finset.mem_filter.mpr ⟨hxN,by omega,h6,h5⟩)

/-- A codegree-two vertex missing from the inner shadow of a narrow
codegree-three vertex cannot share a crossing edge with that vertex.
Indeed the latter would have four inner neighbors, the missing internal
neighbor, and an exterior neighbor, all distinct. -/
private theorem chargeB_chargeL_no_crossing (E : Hypergraph V) (v : V)
    (hinner : ∀ x ∈ shadowNeighbors E v,
      (innerShadow E v x).card = codegree E v x + 1)
    (hmissing : ∀ w ∈ chargeB E v, ∀ x ∈ shadowNeighbors E v,
      codegree E v x = 3 → w ∉ innerShadow E v x)
    (e : Finset V) (he : e ∈ E) (heP : ¬e ⊆ closedNeighbors E v)
    (w x : V) (hw : w ∈ chargeB E v) (hx : x ∈ chargeL E v)
    (hwe : w ∈ e) (hxe : x ∈ e) : False := by
  classical
  obtain ⟨hwN,hw2⟩ := Finset.mem_filter.mp hw
  obtain ⟨hxN,hx3,hx6,hx5⟩ := Finset.mem_filter.mp hx
  have hne : w ≠ x := by
    intro hh
    rw [hh] at hw2
    omega
  have hwP : w ∈ closedNeighbors E v := Finset.mem_insert_of_mem hwN
  have hxP : x ∈ closedNeighbors E v := Finset.mem_insert_of_mem hxN
  have hout : ∃ z ∈ e, z ∉ closedNeighbors E v := by
    by_contra h
    apply heP
    intro z hz
    by_contra hn
    exact h ⟨z,hz,hn⟩
  obtain ⟨z,hze,hzP⟩ := hout
  have hwS : w ∈ shadowNeighbors E x :=
    (mem_shadowNeighbors E x w).mpr ⟨e,he,hxe,hwe,hne⟩
  have hzS : z ∈ shadowNeighbors E x :=
    (mem_shadowNeighbors E x z).mpr ⟨e,he,hxe,hze,
      fun hh => hzP (hh.symm ▸ hxP)⟩
  have hwI : w ∉ innerShadow E v x := hmissing w hw x hxN hx3
  have hzI : z ∉ innerShadow E v x :=
    fun hz => hzP ((innerShadow_subset E v x).trans Finset.inter_subset_right hz)
  have hzw : z ≠ w := fun hh => hzP (hh.symm ▸ hwP)
  have hsub : insert z (insert w (innerShadow E v x)) ⊆ shadowNeighbors E x :=
    Finset.insert_subset hzS (Finset.insert_subset hwS
      ((innerShadow_subset E v x).trans Finset.inter_subset_left))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem (by simp [hzw,hzI]),
    Finset.card_insert_of_not_mem hwI,hinner x hxN,hx3] at hc
  omega

/-- Every crossing is covered by the full-charge family, by a special
codegree-two vertex with two exterior endpoints, or by an internal pair
of narrow codegree-three vertices. This is a literal coverage theorem,
independent of any degree-sum or regional count estimate. -/
theorem crossing_cover (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hN : (shadowNeighbors E v).card = 5)
    (hcd : ∀ x ∈ shadowNeighbors E v, 2 ≤ codegree E v x ∧ codegree E v x ≤ 4)
    (hinner : ∀ x ∈ shadowNeighbors E v,
      (innerShadow E v x).card = codegree E v x + 1)
    (hB : (chargeB E v).card ≤ 1)
    (hmissing : ∀ w ∈ chargeB E v, ∀ x ∈ shadowNeighbors E v,
      codegree E v x = 3 → w ∉ innerShadow E v x) :
    (∀ x ∈ chargeL E v,
      (shadowNeighbors E x ∩ (univ \ closedNeighbors E v)).card ≤ 1) ∧
    (∀ e ∈ E, ¬ e ⊆ closedNeighbors E v → ¬ e ⊆ (univ \ closedNeighbors E v) →
      (∃ x ∈ chargeA E v, x ∈ e) ∨
      (∃ x ∈ chargeB E v, x ∈ e ∧ e.erase x ⊆ univ \ closedNeighbors E v) ∨
      ((e ∩ closedNeighbors E v).card = 2 ∧ e ∩ closedNeighbors E v ⊆ chargeL E v)) := by
  classical
  let P := closedNeighbors E v
  let Q := (univ : Finset V) \ P
  have hL := chargeL_exterior_shadow E v hinner
  refine ⟨hL,?_⟩
  intro e he heP heQ
  by_cases hA : ∃ x ∈ chargeA E v, x ∈ e
  · exact Or.inl hA
  right
  have hclass : ∀ x ∈ e ∩ P, x ∈ chargeB E v ∨ x ∈ chargeL E v := by
    intro x hx
    exact crossing_endpoint_BL E hs v hN hcd e he heP x hx
      (fun ha => hA ⟨x,ha,(Finset.mem_inter.mp hx).1⟩)
  by_cases hBe : ∃ w ∈ chargeB E v, w ∈ e
  · obtain ⟨w,hw,hwe⟩ := hBe
    left
    refine ⟨w,hw,hwe,?_⟩
    intro x hx
    obtain ⟨hne,hxe⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hxP
    rcases hclass x (Finset.mem_inter.mpr ⟨hxe,hxP⟩) with hxB | hxL
    · exact hne (Finset.card_le_one.mp hB x hxB w hw)
    · exact chargeB_chargeL_no_crossing E v hinner hmissing e he heP w x hw hxL hwe hxe
  · right
    have hsub : e ∩ P ⊆ chargeL E v := by
      intro x hx
      exact (hclass x hx).resolve_left (fun hb => hBe ⟨x,hb,(Finset.mem_inter.mp hx).1⟩)
    have hex : ∃ x ∈ e, x ∈ P := by
      by_contra hn
      apply heQ
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hp => hn ⟨x,hx,hp⟩⟩
    obtain ⟨x,hxe,hxP⟩ := hex
    have hxL : x ∈ chargeL E v := hsub (Finset.mem_inter.mpr ⟨hxe,hxP⟩)
    have heout : e \ P ⊆ shadowNeighbors E x ∩ Q := by
      intro z hz
      obtain ⟨hze,hzP⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_inter.mpr ⟨(mem_shadowNeighbors E x z).mpr
        ⟨e,he,hxe,hze,fun hh => hzP (hh.symm ▸ hxP)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hzP⟩⟩
    have hcard := (Finset.card_le_card heout).trans (hL x hxL)
    have hpos : 0 < (e \ P).card := by
      apply Finset.card_pos.mpr
      by_contra h
      apply heP
      intro z hz
      by_contra hn
      exact h ⟨z,Finset.mem_sdiff.mpr ⟨hz,hn⟩⟩
    have hsum := Finset.card_sdiff_add_card_inter e P
    rw [hs.1 e he] at hsum
    change (e ∩ P).card = 2 ∧ e ∩ P ⊆ chargeL E v
    exact ⟨by omega,hsub⟩

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.chargeL_exterior_shadow
#print axioms CampaignII.Berge.NineEight.crossing_cover
