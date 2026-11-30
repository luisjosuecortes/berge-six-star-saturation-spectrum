import CampaignII.BergeFifteenDefectThirty

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A nine-point region with restricted shadow degrees between four and
five cannot contain an internally supported degree-eight center. -/
theorem nine_region_eight_cut_impossible (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E) (Q : Finset V)
    (hQ : Q.card = 9) (v : V) (hvQ : v ∈ Q) (hv : degree E v = 8)
    (hvsub : shadowNeighbors E v ⊆ Q)
    (hlo : ∀ x ∈ Q, 4 ≤ (shadowNeighbors E x ∩ Q).card)
    (hhi : ∀ x ∈ Q, (shadowNeighbors E x ∩ Q).card ≤ 5) : False := by
  classical
  let N := shadowNeighbors E v
  let R := Q \ insert v N
  have hN : N.card = 5 := high_degree_shadow_five E hu hf v (by omega)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hNR : Disjoint N R := by
    apply Finset.disjoint_left.mpr
    intro x hx hxr
    exact (Finset.mem_sdiff.mp hxr).2 (Finset.mem_insert_of_mem hx)
  have hR : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.insert_subset hvQ hvsub),
      Finset.card_insert_of_not_mem hvN,hN,hQ]
  have hterm (x : V) (hx : x ∈ N) :
      codegree E v x + (shadowNeighbors E x ∩ R).card ≤ 4 := by
    let A := shadowNeighbors E x ∩ N
    let B := shadowNeighbors E x ∩ R
    have hd : Disjoint A B := hNR.mono Finset.inter_subset_right Finset.inter_subset_right
    have hnv : v ∉ A ∪ B := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hvN (Finset.mem_inter.mp h).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
          (Finset.mem_insert_self _ _)
    have hsub : insert v (A ∪ B) ⊆ shadowNeighbors E x ∩ Q := by
      apply Finset.insert_subset
      · exact Finset.mem_inter.mpr ⟨(shadow_symmetric E v x).mp hx,hvQ⟩
      · apply Finset.union_subset
        · intro y hy
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
            hvsub (Finset.mem_inter.mp hy).2⟩
        · intro y hy
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hnv,Finset.card_union_of_disjoint hd] at hc
    have hcode := codegree_le_shadow_inter E hu v x hx
    have hn' := hhi x (hvsub hx)
    change codegree E v x ≤ A.card at hcode
    change codegree E v x+B.card ≤ 4
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,codegree_sum_shadow E hu v,hv] at hsum
  change 16 + (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) ≤ _ at hsum
  simp [hN] at hsum
  have hcap : (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) ≤ 4 := by omega
  rw [shadow_cut_count] at hcap
  have hout (y : V) (hy : y ∈ R) :
      2 ≤ (shadowNeighbors E y ∩ N).card := by
    have hyP := (Finset.mem_sdiff.mp hy).2
    have hyN : y ∉ N := fun h => hyP (Finset.mem_insert_of_mem h)
    have hsub : shadowNeighbors E y ∩ Q ⊆ R.erase y ∪ (shadowNeighbors E y ∩ N) := by
      intro z hz
      obtain ⟨hz,hzQ⟩ := Finset.mem_inter.mp hz
      by_cases hzN : z ∈ N
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hzN⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_erase.mpr
        refine ⟨fun h => not_mem_own_shadow E y (h ▸ hz),Finset.mem_sdiff.mpr ⟨hzQ,?_⟩⟩
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · subst z
          exact hyN ((shadow_symmetric E y v).mp hz)
        · exact hzN h
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hy,hR] at hcard
    have h := hlo y (Finset.mem_sdiff.mp hy).1
    omega
  have hlower : 6 ≤ ∑ y ∈ R, (shadowNeighbors E y ∩ N).card := by
    calc
      _ = ∑ _y ∈ R, (2:ℕ) := by simp [hR]
      _ ≤ _ := Finset.sum_le_sum hout
  omega

/-- The regular block exterior degree bound using the actual restricted
shadow rather than the full exterior set. -/
theorem regular_block_exterior_restricted_degree (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (C P : Finset V) (h : RegularNineBlock E C P)
    (x : V) (hx : x ∉ C ∪ P) :
    degree E x ≤ ((shadowNeighbors E x ∩ (univ \ (C ∪ P))).card).choose 2 + 2 := by
  classical
  let R := univ \ (C ∪ P)
  let T := (incident E x).filter (fun e => e ⊆ R)
  let F (a : V) := (incident E a).filter (fun e => ¬ e.erase a ⊆ C)
  have hTsub : T.image (fun e => e.erase x) ⊆ (shadowNeighbors E x ∩ R).powersetCard 2 := by
    apply link_image_subset E x hs.1 T (Finset.filter_subset _ _)
    intro e he y hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨e,(Finset.mem_filter.mp he).1,hy⟩,
      (Finset.mem_filter.mp he).2 (Finset.mem_erase.mp hy).2⟩
  have hT := Finset.card_le_card hTsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_powersetCard] at hT
  have hcover : incident E x ⊆ T ∪ P.biUnion F := by
    intro e he
    by_cases hsub : e ⊆ R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hsub⟩)
    · have hmeet : ∃ a ∈ e, a ∈ C ∪ P := by
        apply Classical.byContradiction
        intro hn
        exact hsub (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => hn ⟨a,ha,hh⟩⟩)
      obtain ⟨a,ha,haCP⟩ := hmeet
      have haP : a ∈ P := by
        rcases Finset.mem_union.mp haCP with haC | haP
        · have hclosed := edge_subset_closed E a e (Finset.mem_filter.mp he).1 ha
          rw [h.core_closed a haC] at hclosed
          exact False.elim (hx (hclosed (Finset.mem_filter.mp he).2))
        · exact haP
      have hxa : x ≠ a := fun hh => hx (hh.symm ▸ Finset.mem_union_right C haP)
      have hnx : x ∉ C := fun hh => hx (Finset.mem_union_left _ hh)
      have heF : e ∈ F a := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,ha⟩,
          fun hh => hnx (hh (Finset.mem_erase.mpr ⟨hxa,(Finset.mem_filter.mp he).2⟩))⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,haP,heF⟩)
  have hF : (P.biUnion F).card ≤ 2 := by
    calc
      _ ≤ ∑ a ∈ P, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, (1:ℕ) := Finset.sum_le_sum (fun a ha =>
        regular_port_crossing_card_le E C a (h.regular_port a ha))
      _ = _ := by simp [h.ports_card]
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  change degree E x ≤ T.card+(P.biUnion F).card at hc
  change degree E x ≤ ((shadowNeighbors E x ∩ R).card).choose 2 + 2
  omega

/-- At order fifteen, a single regular block with no exterior nine
vertices leaves a nine-point region whose restricted shadow contradicts
the degree-eight cut bound. -/
theorem fifteen_regular_block_no_exterior_nine_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V = 15)
    (hD : totalDefect E ≤ 30) (C P : Finset V)
    (h : RegularNineBlock E C P)
    (hext : ∀ x ∉ C ∪ P, degree E x ≤ 8) : False := by
  classical
  let Q := univ \ (C ∪ P)
  let L := Q.filter (fun x => degree E x ≤ 7)
  have hQ : Q.card = 9 := by
    dsimp [Q]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      h.block_card_six E C P]
  have hDsplit : (∑ x ∈ Q, (10-degree E x)) +
      (∑ x ∈ C ∪ P, (10-degree E x)) = totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff :
      Disjoint (C ∪ P) (univ \ (C ∪ P))).symm,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rfl
  have hB := (h.defect_bounds E C P).1
  have hQdef : (∑ x ∈ Q, (10-degree E x)) ≤ 20 := by omega
  have hcap (x : V) (hx : x ∈ Q) : degree E x ≤ 8 :=
    hext x (Finset.mem_sdiff.mp hx).2
  have hmin (x : V) (hx : x ∈ Q) : 6 ≤ degree E x := by
    have he : (∑ y ∈ Q.erase x, (10-degree E y)) + (10-degree E x) =
        ∑ y ∈ Q, (10-degree E y) := Finset.sum_erase_add _ _ hx
    have hlow : 16 ≤ ∑ y ∈ Q.erase x, (10-degree E y) := by
      calc
        _ = ∑ _y ∈ Q.erase x, (2:ℕ) := by simp [Finset.card_erase_of_mem hx,hQ]
        _ ≤ _ := Finset.sum_le_sum (fun y hy => by
          have := hcap y (Finset.mem_erase.mp hy).2
          omega)
    omega
  have hLbudget : 18 + L.card ≤ ∑ x ∈ Q, (10-degree E x) := by
    calc
      _ = ∑ x ∈ Q, (2+(if degree E x ≤ 7 then 1 else 0):ℕ) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp [hQ,L]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have := hcap x hx
        split <;> omega)
  have hL : L.card ≤ 2 := by omega
  have hlo (x : V) (hx : x ∈ Q) : 4 ≤ (shadowNeighbors E x ∩ Q).card := by
    by_contra hh
    have hb := regular_block_exterior_restricted_degree E hs C P h x
      (Finset.mem_sdiff.mp hx).2
    change degree E x ≤ ((shadowNeighbors E x ∩ Q).card).choose 2 + 2 at hb
    have hc := Nat.choose_le_choose 2 (show (shadowNeighbors E x ∩ Q).card ≤ 3 by omega)
    have hc3 : (3:ℕ).choose 2 = 3 := by decide
    rw [hc3] at hc
    have := hmin x hx
    omega
  have hhi (x : V) (hx : x ∈ Q) : (shadowNeighbors E x ∩ Q).card ≤ 5 := by
    by_contra hh
    have hwide : 6 ≤ (shadowNeighbors E x).card := by
      have := Finset.card_le_card (Finset.inter_subset_left :
        shadowNeighbors E x ∩ Q ⊆ shadowNeighbors E x)
      omega
    obtain ⟨S,p,K,hS,hp,hd,hN,hKs,hKc,hlink⟩ :=
      wide_link_six_seven E hs.1 hs.2.1 x (hmin x hx) hwide
    have hc : (shadowNeighbors E x).card = 6 := by rw [hN,Finset.card_union_of_disjoint hd,hS,hp]
    have hsub : shadowNeighbors E x ⊆ Q := by
      have heq : shadowNeighbors E x ∩ Q = shadowNeighbors E x :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have hx7 : degree E x ≤ 7 := by
      by_contra h8
      have h5 := high_degree_shadow_five E hs.1 hs.2.1 x (by omega)
      omega
    have hpL : p ⊆ L := by
      intro y hy
      have hyN : y ∈ shadowNeighbors E x := by rw [hN]; exact Finset.mem_union_right _ hy
      have hy1 := wide_link_pair_codegree_one E x S p K hd hN hKs hlink y hy
      exact Finset.mem_filter.mpr ⟨hsub hyN,
        codegree_one_neighbor_low E hs.1 hs.2.1 x y hyN hy1⟩
    have hxp : x ∉ p := by
      intro hm
      apply not_mem_own_shadow E x
      rw [hN]
      exact Finset.mem_union_right _ hm
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx,hx7⟩
    have hcard := Finset.card_le_card (Finset.insert_subset hxL hpL)
    rw [Finset.card_insert_of_not_mem hxp,hp] at hcard
    omega
  have hex : ∃ v ∈ Q, degree E v = 8 := by
    apply Classical.byContradiction
    intro hh
    have hsub : Q ⊆ L := by
      intro x hx
      have hne : degree E x ≠ 8 := fun he => hh ⟨x,hx,he⟩
      exact Finset.mem_filter.mpr ⟨hx,by have := hcap x hx; omega⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v,hvQ,hv⟩ := hex
  have hvsub : shadowNeighbors E v ⊆ Q := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hmem
    exact h.outside_high_not_adjacent E hs.1 hs.2.1 C P v
      (Finset.mem_sdiff.mp hvQ).2 (by omega) x hmem hx
  exact nine_region_eight_cut_impossible E hs.1 hs.2.1 Q hQ v hvQ hv hvsub hlo hhi

end CampaignII.Berge
#print axioms CampaignII.Berge.nine_region_eight_cut_impossible
#print axioms CampaignII.Berge.regular_block_exterior_restricted_degree
#print axioms CampaignII.Berge.fifteen_regular_block_no_exterior_nine_impossible

