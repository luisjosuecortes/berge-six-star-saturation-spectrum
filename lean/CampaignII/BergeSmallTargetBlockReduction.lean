import CampaignII.BergeSmallOrderConstraints

/-! Exact reduction of the two small target systems to high-centered
link blocks. This does not assume the finite obstruction certificates. -/
namespace CampaignII.Berge.LocalObstruction
open Finset CampaignII.Berge
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

def SmallTarget (E : Hypergraph V) : Prop :=
  (Fintype.card V = 8 ∧ E.card = 19) ∨
  (Fintype.card V = 9 ∧ E.card = 22)

/-- The crossing-ten edge bound eliminates degree ten for either target.
An isolated ten-center instead forces exactly twenty or twenty-one edges. -/
theorem small_target_degree_le_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (ht : SmallTarget E) (v : V) :
    degree E v ≤ 9 := by
  have hle := degree_le_ten E hs.1 hs.2.1 v
  by_contra hn
  have h10 : degree E v = 10 := by omega
  have hn11 : Fintype.card V ≤ 11 := by
    rcases ht with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  by_cases hi : IsolatedSet E (closedNeighbors E v)
  · have hc := small_isolated_ten_edges E hs hn11 v h10 hi
    rcases ht with ⟨hn8,hm⟩ | ⟨hn9,hm⟩
    · rw [hn8,hm] at hc
      norm_num [Nat.choose] at hc
    · rw [hn9,hm] at hc
      norm_num [Nat.choose] at hc
  · have hc := crossing_ten_edge_bound E hs v h10 hi
    rcases ht with ⟨hn8,hm⟩ | ⟨hn9,hm⟩
    · rw [hn8,hm] at hc
      norm_num [Nat.choose] at hc
    · rw [hn9,hm] at hc
      norm_num [Nat.choose] at hc

/-- In either target a maximum-degree vertex has degree eight or nine. -/
theorem small_target_max_high (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (ht : SmallTarget E) :
    ∃ v, (degree E v = 8 ∨ degree E v = 9) ∧
      ∀ u, degree E u ≤ degree E v := by
  have hcap := small_target_degree_le_nine E hs ht
  by_cases h9 : ∃ v : V, degree E v = 9
  · obtain ⟨v,hv⟩ := h9
    exact ⟨v,Or.inr hv,fun u => hv ▸ hcap u⟩
  · have h8 (u : V) : degree E u ≤ 8 := by
      have h := hcap u
      have hn : degree E u ≠ 9 := fun he => h9 ⟨u,he⟩
      omega
    have hex : ∃ v : V, degree E v = 8 := by
      by_contra hn
      have h7 (u : V) : degree E u ≤ 7 := by
        have h := h8 u
        have hne : degree E u ≠ 8 := fun hh => hn ⟨u,hh⟩
        omega
      have hsum := degree_sum_eq_three_mul E hs.1
      have hle : (∑ u : V, degree E u) ≤ ∑ _u : V, (7:ℕ) :=
        Finset.sum_le_sum (fun u _ => h7 u)
      rw [hsum] at hle
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ] at hle
      rcases ht with ⟨hn,hm⟩ | ⟨hn,hm⟩ <;> omega
    obtain ⟨v,hv⟩ := hex
    exact ⟨v,Or.inl hv,fun u => hv ▸ h8 u⟩

omit [Fintype V] in
/-- The missing pairs of a degree-eight or degree-nine center are literal
pairs of its five shadow neighbors, and determine all incident edges. -/
theorem high_center_exact_spokes (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E) (v : V)
    (hv : degree E v = 8 ∨ degree E v = 9) :
    let N := shadowNeighbors E v
    ∃ M : Finset (Finset V), N.card = 5 ∧ M ⊆ N.powersetCard 2 ∧
      M.card = 10-degree E v ∧
      incident E v = ((N.powersetCard 2 \ M).image (insert v)) := by
  classical
  let N := shadowNeighbors E v
  let L := (incident E v).image (fun e => e.erase v)
  let P := N.powersetCard 2
  let M := P \ L
  have hN : N.card = 5 := high_degree_shadow_five E hu hf v (by omega)
  have hsub : L ⊆ P := link_image_subset E v hu _ subset_rfl N
    (fun e he u h => Finset.mem_biUnion.mpr ⟨e,he,h⟩)
  have hL : L.card = degree E v := link_image_card E v _ subset_rfl
  have hP : P.card = 10 := by
    dsimp [P]
    rw [Finset.card_powersetCard,hN]
    decide
  have hM : M.card = 10-degree E v := by
    dsimp [M]
    rw [Finset.card_sdiff hsub,hP,hL]
  have hPL : P \ M = L := Finset.sdiff_sdiff_eq_self hsub
  have heq : incident E v = L.image (insert v) := by
    ext e
    constructor
    · intro he
      exact Finset.mem_image.mpr ⟨e.erase v,Finset.mem_image.mpr ⟨e,he,rfl⟩,
        Finset.insert_erase (Finset.mem_filter.mp he).2⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.insert_erase (Finset.mem_filter.mp hf').2]
      exact hf'
  change ∃ M : Finset (Finset V), N.card = 5 ∧ M ⊆ P ∧
    M.card = 10-degree E v ∧ incident E v = (P \ M).image (insert v)
  refine ⟨M,hN,Finset.sdiff_subset,hM,?_⟩
  rw [hPL]
  exact heq

omit [Fintype V] in
/-- Classification of the missing pair family, before relabeling.
Two distinct pairs intersect in zero or one vertex. -/
theorem high_missing_types (N : Finset V) (M : Finset (Finset V))
    (hsub : M ⊆ N.powersetCard 2) (hm : M.card = 1 ∨ M.card = 2) :
    (∃ p : Finset V, p.card = 2 ∧ p ⊆ N ∧ M = {p}) ∨
    (∃ p q : Finset V, p.card = 2 ∧ q.card = 2 ∧
      p ⊆ N ∧ q ⊆ N ∧ p ≠ q ∧ M = {p,q} ∧
      ((p ∩ q).card = 1 ∨ Disjoint p q)) := by
  classical
  rcases hm with h | h
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
    have hp := Finset.mem_powersetCard.mp (hsub (Finset.mem_singleton_self p))
    exact Or.inl ⟨p,hp.2,hp.1,rfl⟩
  · obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp h
    have hp := Finset.mem_powersetCard.mp (hsub (show p ∈ ({p,q}:Finset (Finset V)) by simp))
    have hq := Finset.mem_powersetCard.mp (hsub (show q ∈ ({p,q}:Finset (Finset V)) by simp))
    refine Or.inr ⟨p,q,hp.2,hq.2,hp.1,hq.1,hne,rfl,?_⟩
    have hle := Finset.card_le_card (Finset.inter_subset_left : p ∩ q ⊆ p)
    have hne2 : (p ∩ q).card ≠ 2 := by
      intro hc
      have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : p ∩ q ⊆ p)
        (by omega)
      have hsub' : p ⊆ q := by rw [← he]; exact Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le hsub' (by omega))
    by_cases h1 : (p ∩ q).card = 1
    · exact Or.inl h1
    · right
      have he : p ∩ q = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Finset.disjoint_iff_inter_eq_empty.mpr he

/-- Exact finite reduction: fix all spokes of the maximum center and
only choose triples among the other vertices. The optional universe
has size 35 or 56 in the respective target. -/
theorem small_target_fixed_block (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (ht : SmallTarget E) :
    ∃ v : V, ∃ M : Finset (Finset V),
      let N := shadowNeighbors E v
      let I := (N.powersetCard 2 \ M).image (insert v)
      let A := ((Finset.univ : Finset V).erase v).powersetCard 3
      (degree E v = 8 ∨ degree E v = 9) ∧
      (∀ u, degree E u ≤ degree E v) ∧
      N.card = 5 ∧ M ⊆ N.powersetCard 2 ∧
      M.card = 10-degree E v ∧ I = incident E v ∧
      I ⊆ E ∧ E ⊆ I ∪ A ∧ Disjoint I A ∧
      (A.card = 35 ∨ A.card = 56) := by
  classical
  obtain ⟨v,hv,hcap⟩ := small_target_max_high E hs ht
  obtain ⟨M,hN,hM,hMc,hI⟩ := high_center_exact_spokes E hs.1 hs.2.1 v hv
  let N := shadowNeighbors E v
  let I := (N.powersetCard 2 \ M).image (insert v)
  let A := ((Finset.univ : Finset V).erase v).powersetCard 3
  change incident E v = I at hI
  refine ⟨v,M,hv,hcap,hN,hM,hMc,hI.symm,?_,?_,?_,?_⟩
  · change I ⊆ E
    rw [← hI]
    exact Finset.filter_subset _ _
  · intro e he
    by_cases hve : v ∈ e
    · apply Finset.mem_union_left
      change e ∈ I
      rw [← hI]
      exact Finset.mem_filter.mpr ⟨he,hve⟩
    · apply Finset.mem_union_right
      apply Finset.mem_powersetCard.mpr
      exact ⟨fun u hu => Finset.mem_erase.mpr ⟨fun h => hve (h ▸ hu),Finset.mem_univ _⟩,
        hs.1 e he⟩
  · apply Finset.disjoint_left.mpr
    intro e he ha
    change e ∈ I at he
    rw [← hI] at he
    have hvE := (Finset.mem_filter.mp he).2
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ha).1 hvE)).1 rfl
  · have ha : A.card = (Fintype.card V-1).choose 3 := by
      dsimp [A]
      rw [Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    rcases ht with ⟨hn,_⟩ | ⟨hn,_⟩
    · left
      rw [ha,hn]
      decide
    · right
      rw [ha,hn]
      decide

#print axioms small_target_degree_le_nine
#print axioms small_target_max_high
#print axioms high_center_exact_spokes
#print axioms high_missing_types
#print axioms small_target_fixed_block
end CampaignII.Berge.LocalObstruction
