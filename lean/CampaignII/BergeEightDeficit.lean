import CampaignII.BergeSixDeficit

/-! Toward the exclusion of edge deficit eight.
The reduction here is semantic: it removes isolated complete components
by counting fibers, without enumerating any witness tables. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- An existing shadow triangle of narrow vertices cannot be a missing
triple in a saturated hypergraph: insertion adds no new possible leaf
at any of its centers. -/
theorem narrow_triangle_mem (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (e : Finset V) (he : e.card = 3)
    (hn : ∀ v ∈ e, (shadowNeighbors E v).card ≤ 5)
    (hp : ∀ v ∈ e, ∀ u ∈ e, u ≠ v → u ∈ shadowNeighbors E v) :
    e ∈ E := by
  classical
  by_contra hm
  obtain ⟨w,hl,hed,hw⟩ := hs.2.2 e he hm
  have hnew : ∃ i : Fin 6, w.edge i = e := by
    by_contra h
    apply hs.2.1
    refine ⟨w,hl,hed,?_⟩
    intro i
    obtain ⟨hne,hmem,hc,hu⟩ := hw i
    exact ⟨hne,(Finset.mem_insert.mp hmem).resolve_left
      (fun hh => h ⟨i,hh⟩),hc,hu⟩
  obtain ⟨i,hi⟩ := hnew
  have hcenter : w.center ∈ e := hi ▸ (hw i).2.2.1
  have hleaf : ∀ i : Fin 6, w.leaf i ∈ shadowNeighbors E w.center := by
    intro j
    obtain ⟨hne,hmem,hc,hu⟩ := hw j
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hp w.center hcenter (w.leaf j) (h ▸ hu) hne
    · exact shadow_of_edge E (w.edge j) h w.center (w.leaf j) hc hu hne
  have hcount := Finset.card_le_card_of_injOn w.leaf
    (s := (Finset.univ : Finset (Fin 6))) (t := shadowNeighbors E w.center)
    (fun j _ => hleaf j) (fun j _ k _ hh => hl j k hh)
  simp only [Finset.card_univ,Fintype.card_fin] at hcount
  have h5 := hn w.center hcenter
  omega

/-- A wide link of degree at least six has a four-element core and
one disjoint two-element pair, with all remaining link pairs in the core.
The core link has five or six pairs. -/
theorem wide_link_six_seven (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h6 : 6 ≤ degree E v)
    (hw : 6 ≤ (shadowNeighbors E v).card) :
    ∃ S p : Finset V, ∃ L : Finset (Finset V),
      S.card = 4 ∧ p.card = 2 ∧ Disjoint S p ∧
      shadowNeighbors E v = S ∪ p ∧ L ⊆ S.powersetCard 2 ∧
      L.card + 1 = degree E v ∧
      ((incident E v).image fun e => e.erase v) = L ∪ {p} := by
  classical
  obtain ⟨S,T,hc⟩ := incidence_cover_exists E v hf
  have hd := degree_le_cover_bound E v hu S T hc
  have hcost := hc.2.2.1
  have hs4 : 4 ≤ S.card := by
    by_contra h
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at hd hcost <;>
      norm_num [Nat.choose] at hd <;> omega
  have hTne : T ≠ ∅ := by
    intro hz
    have hsub : shadowNeighbors E v ⊆ S := by
      intro u hu'
      obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hu'
      exact hc.2.2.2 e he (by simp [hz]) hm
    have h := Finset.card_le_card hsub
    omega
  have htpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
  have hs : S.card = 4 := by omega
  have ht : T.card = 1 := by omega
  obtain ⟨e,heq⟩ := Finset.card_eq_one.mp ht
  let p := e.erase v
  have he : e ∈ incident E v := hc.2.1 (by rw [heq]; simp)
  have hp2 : p.card = 2 := by
    dsimp [p]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
      hu e (Finset.mem_filter.mp he).1]
  have hsub : shadowNeighbors E v ⊆ S ∪ p := by
    intro u hu'
    obtain ⟨f,hf',hm⟩ := Finset.mem_biUnion.mp hu'
    by_cases hfe : f = e
    · subst f
      exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (hc.2.2.2 f hf' (by simp [heq,hfe]) hm)
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_add_card_inter S p
  rw [hs,hp2] at hunion
  have hi : (S ∩ p).card = 0 := by omega
  have hdisj : Disjoint S p := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp hi)
  have hN : shadowNeighbors E v = S ∪ p :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  let Q := incident E v \ T
  have hQsub : Q ⊆ incident E v := Finset.sdiff_subset
  let L := Q.image (fun e => e.erase v)
  have hLsub : L ⊆ S.powersetCard 2 :=
    link_image_subset E v hu Q hQsub S
      (fun f hf' => hc.2.2.2 f (Finset.mem_sdiff.mp hf').1 (Finset.mem_sdiff.mp hf').2)
  have hLcard : L.card + 1 = degree E v := by
    have h := Finset.card_sdiff_add_card_eq_card hc.2.1
    change Q.card + T.card = degree E v at h
    dsimp [L]
    rw [link_image_card E v Q hQsub]
    omega
  refine ⟨S,p,L,hs,hp2,hdisj,hN,hLsub,hLcard,?_⟩
  have heI : Q ∪ T = incident E v := Finset.sdiff_union_of_subset hc.2.1
  rw [← heI,Finset.image_union,heq,Finset.image_singleton]

/-- Each member of the exceptional pair has codegree one. -/
theorem wide_link_pair_codegree_one (E : Hypergraph V) (v : V)
    (S p : Finset V) (L : Finset (Finset V))
    (hd : Disjoint S p) (hN : shadowNeighbors E v = S ∪ p)
    (hLsub : L ⊆ S.powersetCard 2)
    (hL : ((incident E v).image fun e => e.erase v) = L ∪ {p})
    (u : V) (hu : u ∈ p) : codegree E v u = 1 := by
  have huN : u ∈ shadowNeighbors E v := by rw [hN]; exact Finset.mem_union_right _ hu
  have hne : u ≠ v := fun h => not_mem_own_shadow E v (h ▸ huN)
  have hn : u ∉ S := fun h => (Finset.disjoint_left.mp hd) h hu
  have he : L.filter (fun q => u ∈ q) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro q hq
    exact hn ((Finset.mem_powersetCard.mp (hLsub (Finset.mem_filter.mp hq).1)).1
      (Finset.mem_filter.mp hq).2)
  have hp : ({p} : Finset (Finset V)).filter (fun q => u ∈ q) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h
      subst q
      exact ⟨rfl,hu⟩
  rw [codegree_eq_link_filter E v u hne,hL,Finset.filter_union,he,hp,
    Finset.empty_union,Finset.card_singleton]

/-- When a degree-ten neighborhood has a crossing, every one of its
five shadow-neighbors has degree at most seven. -/
theorem crossing_all_neighbors_low (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v)
    (hc : CrossingAt E (closedNeighbors E v) a)
    (b : V) (hb : b ∈ shadowNeighbors E v) : degree E b ≤ 7 := by
  by_cases h : CrossingAt E (closedNeighbors E v) b
  · obtain ⟨e,he,hbe,u,hue,hout⟩ := h
    have h5 := crossing_neighbor_degree_le_five E hu hf v b h10 hb e he hbe u hue hout
    omega
  · have hne : a ≠ b := by
      intro heq
      exact h (heq ▸ hc)
    exact noncrossing_neighbor_degree_le_seven E hu hf v a b h10 ha hb hne hc h

/-- An exterior vertex of degree ten cannot see any vertex inside a
degree-ten closed neighborhood, even if the neighborhood has crossings. -/
theorem high_outside_not_adjacent_inside (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v w : V) (hv : degree E v = 10)
    (hw : degree E w = 10) (hout : w ∉ closedNeighbors E v)
    (b : V) (hb : b ∈ closedNeighbors E v) :
    b ∉ shadowNeighbors E w := by
  intro h
  obtain ⟨e,he,hwe,hbe,_⟩ := (mem_shadowNeighbors E w b).mp h
  rcases Finset.mem_insert.mp hb with heq | hbN
  · subst b
    exact hout (edge_subset_closed E v e he hbe hwe)
  · have h7 := crossing_exterior_degree_le_seven E hu hf v b hv hbN
      e he hbe w hwe hout
    omega

theorem high_outside_disjoint_closed (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v w : V) (hv : degree E v = 10)
    (hw : degree E w = 10) (hout : w ∉ closedNeighbors E v) :
    Disjoint (closedNeighbors E v) (closedNeighbors E w) := by
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  rcases Finset.mem_insert.mp hb' with heq | h
  · exact hout (heq ▸ hb)
  · exact high_outside_not_adjacent_inside E hu hf v w hv hw hout b hb h

section Finite
variable [Fintype V]

/-- The defect cost of the five neighbors, before adding exterior
contributions. This local form permits disjoint-set counting. -/
theorem crossing_local_defect_seventeen (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v a : V) (h10 : degree E v = 10) (ha : a ∈ shadowNeighbors E v)
    (hc : CrossingAt E (closedNeighbors E v) a) :
    17 ≤ ∑ b ∈ closedNeighbors E v, (10-degree E b) := by
  classical
  obtain ⟨e,he,hae,u,hue,hout⟩ := hc
  have ha5 := crossing_neighbor_degree_le_five E hu hf v a h10 ha e he hae u hue hout
  let N := shadowNeighbors E v
  let K := N.erase a
  have haN : a ∈ N := ha
  have hK : K.card = 4 := by
    dsimp [K,N]
    rw [Finset.card_erase_of_mem ha,high_degree_shadow_five E hu hf v (by omega)]
  have h3 : ∀ b ∈ K, 3 ≤ 10-degree E b := by
    intro b hb
    have hbN := (Finset.mem_erase.mp hb).2
    have h7 := crossing_all_neighbors_low E hu hf v a h10 ha
      ⟨e,he,hae,u,hue,hout⟩ b hbN
    omega
  have hsum : 12 ≤ ∑ b ∈ K, (10-degree E b) := by
    calc
      _ = ∑ _b ∈ K, (3:ℕ) := by simp [hK]
      _ ≤ _ := Finset.sum_le_sum h3
  have hsumA : 17 ≤ ∑ b ∈ insert a K, (10-degree E b) := by
    rw [Finset.sum_insert (Finset.not_mem_erase a N)]
    change 17 ≤ (10-degree E a) + ∑ b ∈ K, (10-degree E b)
    omega
  change 17 ≤ ∑ b ∈ insert a (N.erase a), (10-degree E b) at hsumA
  rw [Finset.insert_erase haN] at hsumA
  exact hsumA.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert _ _) (fun _ _ _ => Nat.zero_le _))

/-- Every nonisolated degree-ten closed neighborhood has a crossing
at one of its shadow-neighbors. -/
theorem degree_ten_nonisolated_cross (E : Hypergraph V) (v : V)
    (hi : ¬ IsolatedSet E (closedNeighbors E v)) :
    ∃ a ∈ shadowNeighbors E v, CrossingAt E (closedNeighbors E v) a := by
  classical
  by_contra hn
  apply hi
  intro a ha e he u hue
  rcases Finset.mem_insert.mp ha with h | h
  · subst a
    exact edge_subset_closed E v e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2 hue
  · by_contra hout
    exact hn ⟨a,h,e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,u,hue,hout⟩

/-- For defect at most 24, if a degree-ten neighborhood crosses then
every other degree-ten vertex is in an isolated complete component. -/
theorem other_high_isolated_of_crossing (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (hD : totalDefect E ≤ 24) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (hc : CrossingAt E (closedNeighbors E v) a)
    (w : V) (hw : degree E w = 10) (hne : w ≠ v) :
    IsolatedSet E (closedNeighbors E w) := by
  have hout : w ∉ closedNeighbors E v := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hne h
    · have h7 := crossing_all_neighbors_low E hu hf v a h10 ha hc w h
      omega
  have hd := high_outside_disjoint_closed E hu hf v w h10 hw hout
  by_contra h
  obtain ⟨b,hb,hbc⟩ := degree_ten_nonisolated_cross E w h
  have h17v := crossing_local_defect_seventeen E hu hf v a h10 ha hc
  have h17w := crossing_local_defect_seventeen E hu hf w b hw hb hbc
  have hs : (∑ b ∈ closedNeighbors E v, (10-degree E b)) +
      (∑ b ∈ closedNeighbors E w, (10-degree E b)) ≤ totalDefect E := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  omega

/-- Isolated degree-ten neighborhoods consist entirely of degree-ten
vertices, with identical closed neighborhoods. -/
theorem isolated_high_component (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (hv : degree E v = 10)
    (hi : IsolatedSet E (closedNeighbors E v)) :
    (closedNeighbors E v).card = 6 ∧
    ∀ a ∈ closedNeighbors E v, degree E a = 10 ∧
      closedNeighbors E a = closedNeighbors E v := by
  have hcard := closed_card_six E hs.1 hs.2.1 v hv
  have hc := isolated_six_complete E hs (closedNeighbors E v) (by omega) hi
  refine ⟨hcard,?_⟩
  intro a ha
  have h10 := isolated_complete_degree_ten E hs.1 hs.2.1
    (closedNeighbors E v) hcard hc a ha
  exact ⟨h10,isolated_closed_eq E hs.1 hs.2.1 (closedNeighbors E v) hcard hi a ha h10⟩

/-- A family containing whole degree-ten components has cardinality a
multiple of six. Abstract fiber count, reusable without a defect bound. -/
theorem closed_fibers_card_multiple_six (E : Hypergraph V) (H : Finset V)
    (hcomp : ∀ v ∈ H, (closedNeighbors E v).card = 6 ∧
      ∀ a ∈ closedNeighbors E v, a ∈ H ∧
        closedNeighbors E a = closedNeighbors E v) :
    ∃ r : ℕ, H.card = 6*r := by
  classical
  let f := closedNeighbors E
  let R := H.image f
  have hfiber : ∀ P ∈ R, (H.filter (fun v => f v = P)).card = 6 := by
    intro P hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hcard,hc⟩ := hcomp v hv
    have heq : H.filter (fun a => f a = f v) = f v := by
      ext a
      constructor
      · intro ha
        have heq := (Finset.mem_filter.mp ha).2
        rw [← heq]
        exact Finset.mem_insert_self _ _
      · intro ha
        exact Finset.mem_filter.mpr (hc a ha)
    rw [heq]
    exact hcard
  refine ⟨R.card,?_⟩
  change H.card = 6*R.card
  rw [Finset.card_eq_sum_card_image (f := f) (s := H)]
  calc
    _ = ∑ _P ∈ R, (6:ℕ) := Finset.sum_congr rfl hfiber
    _ = _ := by simp [Nat.mul_comm]

/-- At orders divisible by six, no degree-ten crossing survives total
defect 24. One exterior low vertex suffices: the residual outside the
exceptional six-neighborhood has at least six vertices. -/
theorem degree_ten_isolated_defect24 (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hD : totalDefect E ≤ 24) (v : V) (h10 : degree E v = 10) :
    IsolatedSet E (closedNeighbors E v) := by
  classical
  by_contra hi
  obtain ⟨a,ha,hc⟩ := degree_ten_nonisolated_cross E v hi
  obtain ⟨e,he,hae,u,hue,hout⟩ := hc
  let P := closedNeighbors E v
  have hP : P.card = 6 := closed_card_six E hs.1 hs.2.1 v h10
  have hu7 := crossing_exterior_degree_le_seven E hs.1 hs.2.1 v a h10 ha e he hae u hue hout
  have h17 := crossing_local_defect_seventeen E hs.1 hs.2.1 v a h10 ha
    ⟨e,he,hae,u,hue,hout⟩
  let H := (highVertices E).erase v
  have hH (w : V) (hw : w ∈ H) : degree E w = 10 ∧ w ≠ v :=
    ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2,
      (Finset.mem_erase.mp hw).1⟩
  have hPH : Disjoint P H := by
    apply Finset.disjoint_left.mpr
    intro b hb h
    obtain ⟨hb10,hbv⟩ := hH b h
    rcases Finset.mem_insert.mp hb with hh | hh
    · exact hbv hh
    · have h7 := crossing_all_neighbors_low E hs.1 hs.2.1 v a h10 ha
        ⟨e,he,hae,u,hue,hout⟩ b hh
      omega
  have hcomp : ∀ w ∈ H, (closedNeighbors E w).card = 6 ∧
      ∀ b ∈ closedNeighbors E w, b ∈ H ∧
        closedNeighbors E b = closedNeighbors E w := by
    intro w hw
    obtain ⟨hw10,hwv⟩ := hH w hw
    have hwout : w ∉ P := fun hm => (Finset.disjoint_left.mp hPH) hm hw
    have hd := high_outside_disjoint_closed E hs.1 hs.2.1 v w h10 hw10 hwout
    have hwi := other_high_isolated_of_crossing E hs.1 hs.2.1 hD v a h10 ha
      ⟨e,he,hae,u,hue,hout⟩ w hw10 hwv
    obtain ⟨hcard,hh⟩ := isolated_high_component E hs w hw10 hwi
    refine ⟨hcard,?_⟩
    intro b hb
    obtain ⟨hb10,hbeq⟩ := hh b hb
    have hbv : b ≠ v := by
      intro heq
      subst b
      exact (Finset.disjoint_left.mp hd) (Finset.mem_insert_self _ _) hb
    exact ⟨Finset.mem_erase.mpr ⟨hbv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb10⟩⟩,hbeq⟩
  obtain ⟨r,hr⟩ := closed_fibers_card_multiple_six E H hcomp
  let Z := Finset.univ \ H
  have hzsum : Z.card + H.card = 6*q := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    simpa [Z,hn] using h
  have hPZ : P ⊆ Z := by
    intro b hb
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.disjoint_left.mp hPH) hb⟩
  have huZ : u ∈ Z := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hm
    have := (hH u hm).1
    omega
  have hz7 : 7 ≤ Z.card := by
    have hh := Finset.card_le_card (Finset.insert_subset huZ hPZ)
    rw [Finset.card_insert_of_not_mem hout,hP] at hh
    omega
  let A := Z \ P
  have hA : 6 ≤ A.card := by
    have hh := Finset.card_sdiff_add_card_eq_card hPZ
    change A.card + P.card = Z.card at hh
    omega
  have huA : u ∈ A := Finset.mem_sdiff.mpr ⟨huZ,hout⟩
  have hlow : ∀ b ∈ A, degree E b ≤ 9 := by
    intro b hb
    have hbP := (Finset.mem_sdiff.mp hb).2
    have hbZ := (Finset.mem_sdiff.mp hb).1
    have hbv : b ≠ v := fun h => hbP (h ▸ Finset.mem_insert_self _ _)
    have hne : degree E b ≠ 10 := fun h =>
      (Finset.mem_sdiff.mp hbZ).2 (Finset.mem_erase.mpr
        ⟨hbv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have hle := degree_le_ten E hs.1 hs.2.1 b
    omega
  have hrest : 5 ≤ ∑ b ∈ A.erase u, (10-degree E b) := by
    have hcard : 5 ≤ (A.erase u).card := by
      rw [Finset.card_erase_of_mem huA]
      omega
    calc
      _ ≤ (A.erase u).card := hcard
      _ = ∑ _b ∈ A.erase u, (1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro b hb
        have hh := hlow b (Finset.mem_erase.mp hb).2
        omega
  have hsumA : 8 ≤ ∑ b ∈ A, (10-degree E b) := by
    have hh : 8 ≤ ∑ b ∈ insert u (A.erase u), (10-degree E b) := by
      rw [Finset.sum_insert (Finset.not_mem_erase u _)]
      omega
    rw [Finset.insert_erase huA] at hh
    exact hh
  have hd : Disjoint P A := by
    apply Finset.disjoint_left.mpr
    intro b hb h
    exact (Finset.mem_sdiff.mp h).2 hb
  have htot : (∑ b ∈ P, (10-degree E b)) +
      (∑ b ∈ A, (10-degree E b)) ≤ totalDefect E := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  change 17 ≤ ∑ b ∈ P, (10-degree E b) at h17
  omega

theorem high_component_24 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E ≤ 24)
    (v : V) (hv : v ∈ highVertices E) :
    (closedNeighbors E v).card = 6 ∧ IsolatedSet E (closedNeighbors E v) ∧
      ∀ a ∈ closedNeighbors E v, a ∈ highVertices E ∧
        closedNeighbors E a = closedNeighbors E v := by
  have h10 := (Finset.mem_filter.mp hv).2
  have hi := degree_ten_isolated_defect24 E hs q hn hD v h10
  obtain ⟨hcard,hc⟩ := isolated_high_component E hs v h10 hi
  refine ⟨hcard,hi,?_⟩
  intro a ha
  obtain ⟨ha10,heq⟩ := hc a ha
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha10⟩,heq⟩

theorem high_card_multiple_six_24 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E ≤ 24) :
    ∃ r : ℕ, (highVertices E).card = 6*r := by
  apply closed_fibers_card_multiple_six E
  intro v hv
  obtain ⟨hcard,_,hc⟩ := high_component_24 E hs q hn hD v hv
  exact ⟨hcard,hc⟩

theorem residual_isolated_24 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E ≤ 24) :
    IsolatedSet E (Finset.univ \ highVertices E) := by
  intro v hv e he u hue
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hu
  obtain ⟨_,hi,hcomp⟩ := high_component_24 E hs q hn hD u hu
  have hvP := hi u (Finset.mem_insert_self _ _) e
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hue⟩)
    (Finset.mem_filter.mp he).2
  exact (Finset.mem_sdiff.mp hv).2 (hcomp v hvP).1

/-- The wide-neighbor bound, on any isolated region of maximum degree nine. -/
theorem residual_nine_le_four_low (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (Z : Finset V) (hi : IsolatedSet E Z) :
    (Z.filter (fun v => degree E v = 9)).card ≤
      4*(Z.filter (fun v => degree E v ≤ 7)).card := by
  let Y := Z.filter (fun v => degree E v = 9)
  let L := Z.filter (fun v => degree E v ≤ 7)
  have hcover : Y ⊆ L.biUnion (fun u =>
      (shadowNeighbors E u).filter (fun v => degree E v = 9)) := by
    intro v hv
    obtain ⟨hvZ,h9⟩ := Finset.mem_filter.mp hv
    obtain ⟨u,hu,hw⟩ := degree_nine_has_wide_neighbor E hs v h9
    obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hu
    have huZ := hi v hvZ e (Finset.mem_filter.mpr ⟨he,hve⟩) hue
    have hu7 : degree E u ≤ 7 := by
      by_contra hh
      have h5 := high_degree_shadow_five E hs.1 hs.2.1 u (by omega)
      omega
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨huZ,hu7⟩,
      Finset.mem_filter.mpr ⟨(shadow_symmetric E v u).mp hu,h9⟩⟩
  change Y.card ≤ 4*L.card
  calc
    _ ≤ (L.biUnion (fun u => (shadowNeighbors E u).filter
          (fun v => degree E v = 9))).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ L, ((shadowNeighbors E u).filter (fun v => degree E v = 9)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ L, (4:ℕ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact low_degree_nine_neighbor_bound E hs.1 hs.2.1 u (Finset.mem_filter.mp hu).2
    _ = _ := by simp [Nat.mul_comm]

/-- Exact deficit eight reduces to an isolated twelve-vertex residual,
all of whose vertices have degree at most nine. -/
theorem deficit_eight_residual_twelve (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hD : totalDefect E = 24) :
    (Finset.univ \ highVertices E).card = 12 ∧
      IsolatedSet E (Finset.univ \ highVertices E) := by
  classical
  let H := highVertices E
  let Z := Finset.univ \ H
  have hi : IsolatedSet E Z := residual_isolated_24 E hs q hn (by omega)
  obtain ⟨r,hr⟩ := high_card_multiple_six_24 E hs q hn (by omega)
  change H.card = 6*r at hr
  have hzsum : Z.card + H.card = 6*q := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    simpa [Z,hn] using h
  have hzle : Z.card ≤ totalDefect E := low_residual_card_le_defect E hs.1 hs.2.1
  have hnine : ∀ v ∈ Z, degree E v ≤ 9 := by
    intro v hv
    have hle := degree_le_ten E hs.1 hs.2.1 v
    have hne : degree E v ≠ 10 := fun heq => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
    omega
  have hz0 : Z.card ≠ 0 := by
    intro hh
    have hzempty := Finset.card_eq_zero.mp hh
    have hdegrees : ∀ v : V, degree E v = 10 := by
      intro v
      by_contra hne
      have hm : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        hne (Finset.mem_filter.mp h).2⟩
      rw [hzempty] at hm
      exact Finset.not_mem_empty _ hm
    have hzero : totalDefect E = 0 := by simp [totalDefect,hdegrees]
    omega
  have hz6 : Z.card ≠ 6 := by
    intro hh
    have hc := isolated_six_complete E hs Z (by omega) hi
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 Z hh hc v hv
    have h9 := hnine v hv
    omega
  let W := Z.filter (fun v => degree E v ≤ 8)
  let L := Z.filter (fun v => degree E v ≤ 7)
  let Y := Z.filter (fun v => degree E v = 9)
  have hYeq : Y = Z \ W := by
    ext v
    by_cases hv : v ∈ Z
    · have hh := hnine v hv
      simp only [Y,W,Finset.mem_filter,Finset.mem_sdiff,hv,true_and]
      omega
    · simp [Y,W,hv]
  have hysum : Y.card + W.card = Z.card := by
    rw [hYeq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hLW : L ⊆ W := by
    intro v hv
    obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
  have hLWcard := Finset.card_le_card hLW
  have hbudget : Z.card+W.card+L.card ≤ totalDefect E := by
    have hh := residual_degree_budget E hs.1 hs.2.1 Z hnine
    change Z.card+W.card+L.card+_ ≤ totalDefect E at hh
    omega
  have hy : Y.card ≤ 4*L.card := residual_nine_le_four_low E hs Z hi
  change Z.card ≤ totalDefect E at hzle
  change Z.card = 12 ∧ IsolatedSet E Z
  exact ⟨by omega,hi⟩

/-! Local structure in the twelve-vertex residual. The next budget lemma
also accounts for degree-five vertices, not merely the first four
thresholds of the earlier deficit-six assembly. -/

theorem residual_degree_budget_five (E : Hypergraph V) (Z : Finset V)
    (hZ : ∀ v ∈ Z, degree E v ≤ 9) :
    Z.card + (Z.filter (fun v => degree E v ≤ 8)).card +
      (Z.filter (fun v => degree E v ≤ 7)).card +
      (Z.filter (fun v => degree E v ≤ 6)).card +
      (Z.filter (fun v => degree E v ≤ 5)).card ≤ totalDefect E := by
  classical
  calc
    _ = ∑ v ∈ Z, (1 + (if degree E v ≤ 8 then 1 else 0) +
        (if degree E v ≤ 7 then 1 else 0) +
        (if degree E v ≤ 6 then 1 else 0) +
        (if degree E v ≤ 5 then 1 else 0) : ℕ) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
        ← Finset.sum_filter,← Finset.sum_filter]
      simp
    _ ≤ ∑ v ∈ Z, (10-degree E v) := by
      apply Finset.sum_le_sum
      intro v hv
      have h := hZ v hv
      split <;> split <;> split <;> split <;> omega
    _ ≤ totalDefect E := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- In a residual of twelve vertices with defect at most 24, five
low-degree vertices including one of degree at most five use up
the complete budget: there can be no degree-eight vertex. -/
theorem five_low_with_degree_five_budget (E : Hypergraph V) (Z : Finset V)
    (hz : Z.card = 12) (hD : totalDefect E ≤ 24)
    (hnine : ∀ v ∈ Z, degree E v ≤ 9)
    (ha : ∃ a ∈ Z, degree E a ≤ 5)
    (hlow : 5 ≤ (Z.filter (fun v => degree E v ≤ 7)).card) :
    (Z.filter (fun v => degree E v ≤ 7)).card = 5 ∧
    ∀ v ∈ Z, degree E v ≤ 8 → degree E v ≤ 7 := by
  let W := Z.filter (fun v => degree E v ≤ 8)
  let L := Z.filter (fun v => degree E v ≤ 7)
  let K := Z.filter (fun v => degree E v ≤ 6)
  let J := Z.filter (fun v => degree E v ≤ 5)
  have hb := residual_degree_budget_five E Z hnine
  change Z.card+W.card+L.card+K.card+J.card ≤ totalDefect E at hb
  have hLW : L ⊆ W := by
    intro v hv
    obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
  have hcard := Finset.card_le_card hLW
  obtain ⟨a,haZ,ha5⟩ := ha
  have hK : 0 < K.card := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨haZ,by omega⟩⟩
  have hJ : 0 < J.card := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨haZ,ha5⟩⟩
  change 5 ≤ L.card at hlow
  have heq : L = W := Finset.eq_of_subset_of_card_le hLW (by omega)
  change L.card = 5 ∧ _
  refine ⟨by omega,?_⟩
  intro v hv hv8
  have hmem : v ∈ W := Finset.mem_filter.mpr ⟨hv,hv8⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- A codegree-four pair uses all four possible third vertices when
the first vertex has a five-vertex shadow. -/
theorem codegree_four_all_spokes (E : Hypergraph V) (hu : ThreeUniform E)
    (v a : V) (hN : (shadowNeighbors E v).card = 5)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4)
    (b : V) (hb : b ∈ (shadowNeighbors E v).erase a) :
    ({v,a,b}:Finset V) ∈ E := by
  let N := shadowNeighbors E v
  let L := (incident E v).image (fun e => e.erase v)
  let P := N.powersetCard 2
  have hav : a ≠ v := fun h => not_mem_own_shadow E v (h ▸ ha)
  have hsub : L ⊆ P := link_image_subset E v hu _ subset_rfl N
    (fun e he u h => Finset.mem_biUnion.mpr ⟨e,he,h⟩)
  have hfsub : L.filter (fun e => a ∈ e) ⊆ P.filter (fun e => a ∈ e) := by
    intro e he
    obtain ⟨heL,hea⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hsub heL,hea⟩
  have hL : (L.filter (fun e => a ∈ e)).card = 4 := by
    rw [← codegree_eq_link_filter E v a hav,h4]
  have hP : (P.filter (fun e => a ∈ e)).card = 4 := by
    dsimp [P,N]
    rw [complete_pairs_filter_card _ a ha,hN]
  have heq := Finset.eq_of_subset_of_card_le hfsub (by rw [hL,hP])
  have hab := Finset.mem_erase.mp hb
  have hp : ({a,b}:Finset V) ∈ P.filter (fun e => a ∈ e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hab.2),
        Finset.card_eq_two.mpr ⟨a,b,Ne.symm hab.1,rfl⟩⟩,by simp⟩
  rw [← heq] at hp
  obtain ⟨e,he,hpair⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  have h := congrArg (insert v) hpair
  rw [Finset.insert_erase (Finset.mem_filter.mp he).2] at h
  rw [← h]
  exact (Finset.mem_filter.mp he).1

theorem shadow_subset_of_incident_closed (E : Hypergraph V)
    (P : Finset V) (hiso : IsolatedSet E P) (v : V) (hv : v ∈ P) :
    shadowNeighbors E v ⊆ P := by
  intro u hu
  obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hu
  exact hiso v hv e (Finset.mem_filter.mpr ⟨he,hve⟩) hue

/-- In a three-uniform hypergraph, an edge containing three distinct
specified vertices is exactly that triple. -/
theorem uniform_edge_eq_triple (E : Hypergraph V) (hu : ThreeUniform E)
    (e : Finset V) (he : e ∈ E) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) :
    e = ({a,b,c}:Finset V) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.singleton_subset_iff.mpr hc))
  · rw [hu e he, Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]

/-- The four common edges of a degree-nine vertex and a codegree-four
neighbor, together with any exterior crossing edge at that neighbor,
are the neighbor's entire incident family. -/
theorem codegree_four_crossing_incident (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v a : V) (h9 : degree E v = 9)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4)
    (e : Finset V) (he : e ∈ E) (hae : a ∈ e)
    (u : V) (hue : u ∈ e) (hout : u ∉ closedNeighbors E v) :
    degree E a = 5 ∧
    incident E a = insert e ((incident E v).filter (fun g => a ∈ g)) := by
  let N := shadowNeighbors E v
  let K := N.erase a
  let T := (incident E v).filter (fun g => a ∈ g)
  have hN : N.card = 5 := high_degree_shadow_five E hu hf v (by omega)
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem ha,hN]
  have hne : a ≠ v := fun h => not_mem_own_shadow E v (h ▸ ha)
  have hspoke : ∀ b ∈ K, ({a,v,b}:Finset V) ∈ E := by
    intro b hb
    have h := codegree_four_all_spokes E hu v a hN ha h4 b hb
    have heq : ({v,a,b}:Finset V) = {a,v,b} := by ext x; simp [or_left_comm]
    rwa [heq] at h
  have huP : u ∉ insert a (insert v K) := by
    intro hm
    apply hout
    change u ∈ insert v (shadowNeighbors E v)
    simp only [Finset.mem_insert] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inr (h.symm ▸ ha)
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.mp h).2
  have ha5 := crossing_spokes_degree_le_five E hu hf a v K hne
    (Finset.not_mem_erase _ _) (fun hm => not_mem_own_shadow E v (Finset.mem_erase.mp hm).2)
    hK hspoke e he hae u hue huP
  have heT : e ∉ T := by
    intro hm
    have hev := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    exact hout (edge_subset_closed E v e he hev hue)
  have hT : T.card = 4 := h4
  have hsub : insert e T ⊆ incident E a := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | h
    · exact Finset.mem_filter.mpr ⟨he,hae⟩
    · obtain ⟨hgI,hga⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgI).1,hga⟩
  have hcard : (insert e T).card = 5 := by
    rw [Finset.card_insert_of_not_mem heT,hT]
  have hl := Finset.card_le_card hsub
  rw [hcard] at hl
  change 5 ≤ degree E a at hl
  have ha5' : degree E a = 5 := by omega
  refine ⟨ha5',?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard]
  exact ha5

/-! The preceding exact incident-family result allows an economical
degree budget argument for the wide codegree-four obstruction. -/

theorem codegree_four_crossing_leaf_bound (E : Hypergraph V)
    (hu : ThreeUniform E) (v a b : V)
    (hav : a ≠ v) (hbv : b ≠ v) (hba : b ≠ a)
    (e : Finset V)
    (hex : incident E a = insert e ((incident E v).filter (fun g => a ∈ g))) :
    codegree E a b ≤ 1 + (if b ∈ e then 1 else 0) := by
  let T := (incident E v).filter (fun g => a ∈ g)
  let F := (incident E a).filter (fun g => b ∈ g)
  have hsub : F ⊆ insert ({v,a,b}:Finset V) (({e}:Finset (Finset V)).filter (fun g => b ∈ g)) := by
    intro g hg
    obtain ⟨hgI,hgb⟩ := Finset.mem_filter.mp hg
    rw [hex] at hgI
    rcases Finset.mem_insert.mp hgI with h | h
    · subst g
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨by simp,hgb⟩))
    · obtain ⟨hgv,hga⟩ := Finset.mem_filter.mp h
      obtain ⟨hgE,hgvm⟩ := Finset.mem_filter.mp hgv
      exact Finset.mem_insert.mpr (Or.inl
        (uniform_edge_eq_triple E hu g hgE v a b (Ne.symm hav) (Ne.symm hbv)
          (Ne.symm hba) hgvm hga hgb))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have heq : (({e}:Finset (Finset V)).filter (fun g => b ∈ g)).card =
      if b ∈ e then 1 else 0 := by
    rw [Finset.filter_singleton]
    by_cases h : b ∈ e <;> simp [h]
  rw [heq] at hc
  change codegree E a b ≤ _ at hc
  omega

theorem codegree_four_crossing_exterior_one (E : Hypergraph V) (v a u : V)
    (e : Finset V) (he : e ∈ E) (hae : a ∈ e) (hue : u ∈ e)
    (hout : u ∉ closedNeighbors E v)
    (hex : incident E a = insert e ((incident E v).filter (fun g => a ∈ g))) :
    codegree E a u = 1 := by
  have heq : (incident E a).filter (fun g => u ∈ g) = {e} := by
    ext g
    constructor
    · intro hg
      obtain ⟨hga,hgu⟩ := Finset.mem_filter.mp hg
      rw [hex] at hga
      rcases Finset.mem_insert.mp hga with h | h
      · exact Finset.mem_singleton.mpr h
      · obtain ⟨hgv,_⟩ := Finset.mem_filter.mp h
        obtain ⟨hgE,hgvm⟩ := Finset.mem_filter.mp hgv
        exact False.elim (hout (edge_subset_closed E v g hgE hgvm hgu))
    · intro hg
      obtain rfl := Finset.mem_singleton.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hae⟩,hue⟩
  unfold codegree
  rw [heq,Finset.card_singleton]

/-- No degree-nine vertex in a twelve-vertex residual of defect at
most 24 can have a wide codegree-four neighbor. A potentially exceptional
fourth spoke leaf need not be analyzed separately: the defect budget
already rules out all degree-eight vertices once five low vertices
including one of degree five have been found. -/
theorem degree_nine_four_neighbor_narrow_residual (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E ≤ 24) (hiso : IsolatedSet E Z)
    (hZ : ∀ b ∈ Z, degree E b ≤ 9)
    (v a : V) (hvZ : v ∈ Z) (h9 : degree E v = 9)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4) :
    (shadowNeighbors E a).card ≤ 5 := by
  classical
  by_contra hw
  let P := closedNeighbors E v
  let K := (shadowNeighbors E v).erase a
  let L := Z.filter (fun b => degree E b ≤ 7)
  have hN : (shadowNeighbors E v).card = 5 :=
    high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have haP : a ∈ P := Finset.mem_insert.mpr (Or.inr ha)
  have haZ := shadow_subset_of_incident_closed E Z hiso v hvZ ha
  have haN : a ≠ v := fun h => not_mem_own_shadow E v (h ▸ ha)
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem ha,hN]
  have hKP : K ⊆ P := fun b hb => Finset.mem_insert.mpr
    (Or.inr (Finset.mem_erase.mp hb).2)
  have hKZ : K ⊆ Z := fun b hb =>
    shadow_subset_of_incident_closed E Z hiso v hvZ (Finset.mem_erase.mp hb).2
  have houtside : ∃ u ∈ shadowNeighbors E a, u ∉ P := by
    by_contra hn
    push_neg at hn
    have hsub : shadowNeighbors E a ⊆ P.erase a := by
      intro u hu
      exact Finset.mem_erase.mpr
        ⟨fun h => not_mem_own_shadow E a (h ▸ hu),hn u hu⟩
    have hcount := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP,hP] at hcount
    omega
  obtain ⟨u,hu,hout⟩ := houtside
  obtain ⟨e,he,hae,hue,hua⟩ := (mem_shadowNeighbors E a u).mp hu
  have huZ := hiso a haZ e (Finset.mem_filter.mpr ⟨he,hae⟩) hue
  obtain ⟨ha5,hex⟩ := codegree_four_crossing_incident E hs.1 hs.2.1 v a h9 ha h4
    e he hae u hue hout
  have hu1 := codegree_four_crossing_exterior_one E v a u e he hae hue hout hex
  have hu7 := codegree_one_neighbor_low E hs.1 hs.2.1 a u hu hu1
  have hbase (b : V) (hb : b ∈ K) :
      b ∈ shadowNeighbors E a ∧ codegree E a b ≤ 1 + (if b ∈ e then 1 else 0) := by
    have hbv : b ≠ v := fun h => not_mem_own_shadow E v (h ▸ (Finset.mem_erase.mp hb).2)
    have hba := (Finset.mem_erase.mp hb).1
    have hsp := codegree_four_all_spokes E hs.1 v a hN ha h4 b hb
    exact ⟨shadow_of_edge E _ hsp a b (by simp) (by simp) hba,
      codegree_four_crossing_leaf_bound E hs.1 v a b haN hbv hba e hex⟩
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨haZ,by omega⟩
  have huL : u ∈ L := Finset.mem_filter.mpr ⟨huZ,hu7⟩
  have heI : (K ∩ e).card ≤ 1 := by
    have hsub : K ∩ e ⊆ (e.erase a).erase u := by
      intro b hb
      obtain ⟨hbK,hbe⟩ := Finset.mem_inter.mp hb
      have hba := (Finset.mem_erase.mp hbK).1
      have hbu : b ≠ u := fun h => hout (h ▸ hKP hbK)
      exact Finset.mem_erase.mpr ⟨hbu,Finset.mem_erase.mpr ⟨hba,hbe⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hua,hue⟩),
      Finset.card_erase_of_mem hae,hs.1 e he] at hc
    exact hc
  have hKe : 3 ≤ (K \ e).card := by
    have heq : K \ (K ∩ e) = K \ e := by
      ext b
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : K ∩ e ⊆ K)
    rw [heq] at hc
    omega
  have hKeL : K \ e ⊆ L := by
    intro b hb
    obtain ⟨hbK,hbe⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbN,hcode⟩ := hbase b hbK
    have hcode' : codegree E a b ≤ 1 := by simpa [hbe] using hcode
    have hb7 : degree E b ≤ 7 := by
      by_contra hn
      have hc := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 b a (by omega)
        ((shadow_symmetric E a b).mp hbN)
      rw [codegree_symm E b a] at hc
      omega
    exact Finset.mem_filter.mpr ⟨hKZ hbK,hb7⟩
  have haKe : a ∉ K \ e := fun h => (Finset.not_mem_erase a _) (Finset.mem_sdiff.mp h).1
  have huKe : u ∉ insert a (K \ e) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hua h
    · exact hout (hKP (Finset.mem_sdiff.mp h).1)
  have hlow : 5 ≤ L.card := by
    have hc := Finset.card_le_card
      (Finset.insert_subset huL (Finset.insert_subset haL hKeL))
    rw [Finset.card_insert_of_not_mem huKe,Finset.card_insert_of_not_mem haKe] at hc
    omega
  obtain ⟨hLc,hno8⟩ := five_low_with_degree_five_budget E Z hz hD hZ
    ⟨a,haZ,by omega⟩ hlow
  have hKL : K ⊆ L := by
    intro b hb
    obtain ⟨hbN,hcode⟩ := hbase b hb
    have hcode' : codegree E a b ≤ 2 := by
      by_cases h : b ∈ e <;> simp [h] at hcode <;> omega
    have hbZ := hKZ hb
    have hb8 : degree E b ≤ 8 := by
      by_contra hn
      have hb9 : degree E b = 9 := by have hh := hZ b hbZ; omega
      have hc := degree_nine_codegree_ge_three E hs.1 hs.2.1 b a hb9
        ((shadow_symmetric E a b).mp hbN)
      rw [codegree_symm E b a] at hc
      omega
    exact Finset.mem_filter.mpr ⟨hbZ,hno8 b hbZ hb8⟩
  have huK : u ∉ insert a K := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hua h
    · exact hout (hKP h)
  have hc := Finset.card_le_card
    (Finset.insert_subset huL (Finset.insert_subset haL hKL))
  rw [Finset.card_insert_of_not_mem huK,Finset.card_insert_of_not_mem
    (Finset.not_mem_erase a _),hK] at hc
  change L.card = 5 at hLc
  omega

end Finite

/-! Common locked four-vertex cores at degree-nine vertices. -/

structure LockedNineCore (E : Hypergraph V) (v : V)
    (C ports : Finset V) : Prop where
  core_card : C.card = 4
  ports_card : ports.card = 2
  disjoint : Disjoint C ports
  center_mem : v ∈ C
  closed_eq : ∀ c ∈ C, closedNeighbors E c = C ∪ ports
  core_edges : C.powersetCard 3 ⊆ E
  port_codegree : ∀ a ∈ ports, codegree E v a = 3
  port_spokes : ∀ a ∈ ports, ∀ c ∈ C.erase v, ({v,a,c}:Finset V) ∈ E
  wide_port : ∃ a ∈ ports, 6 ≤ (shadowNeighbors E a).card

theorem closedNeighbors_erase_self (E : Hypergraph V) (v : V) :
    (closedNeighbors E v).erase v = shadowNeighbors E v := by
  unfold closedNeighbors
  rw [Finset.erase_insert (not_mem_own_shadow E v)]

theorem LockedNineCore.block_card (E : Hypergraph V) (v : V) (C p : Finset V)
    (h : LockedNineCore E v C p) : (C ∪ p).card = 6 := by
  rw [Finset.card_union_of_disjoint h.disjoint,h.core_card,h.ports_card]

theorem LockedNineCore.core_narrow (E : Hypergraph V) (v : V) (C p : Finset V)
    (h : LockedNineCore E v C p) (a : V) (ha : a ∈ C) :
    (shadowNeighbors E a).card = 5 := by
  have hh := h.closed_eq a ha
  have hc := h.block_card E v C p
  rw [← closedNeighbors_erase_self E a,hh,Finset.card_erase_of_mem
    (Finset.mem_union_left _ ha),hc]

theorem LockedNineCore.core_adjacent (E : Hypergraph V) (v : V) (C p : Finset V)
    (h : LockedNineCore E v C p) (a b : V) (ha : a ∈ C)
    (hb : b ∈ C ∪ p) (hne : b ≠ a) : b ∈ shadowNeighbors E a := by
  rw [← closedNeighbors_erase_self E a,h.closed_eq a ha]
  exact Finset.mem_erase.mpr ⟨hne,hb⟩

theorem narrow_codegree_four_closed_eq [Fintype V] (E : Hypergraph V) (hu : ThreeUniform E)
    (v a : V) (hN : (shadowNeighbors E v).card = 5)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4)
    (hna : (shadowNeighbors E a).card ≤ 5) :
    closedNeighbors E a = closedNeighbors E v := by
  have hsub : closedNeighbors E v ⊆ closedNeighbors E a := by
    intro b hb
    rcases Finset.mem_insert.mp hb with heq | hbN
    · subst b
      exact Finset.mem_insert.mpr (Or.inr ((shadow_symmetric E v a).mp ha))
    · by_cases heq : b = a
      · subst b
        exact Finset.mem_insert_self _ _
      · have he := codegree_four_all_spokes E hu v a hN ha h4 b
          (Finset.mem_erase.mpr ⟨heq,hbN⟩)
        exact Finset.mem_insert.mpr (Or.inr
          (shadow_of_edge E _ he a b (by simp) (by simp) heq))
  have hc : (closedNeighbors E v).card = 6 := by
    unfold closedNeighbors
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have hc' : (closedNeighbors E a).card ≤ 6 := by
    unfold closedNeighbors
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E a)]
    omega
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

section Finite
variable [Fintype V]

/-- The three codegree-four neighbors of a residual degree-nine
vertex are narrow. Together with the center they form a locked core,
and the remaining two vertices are its ports. -/
theorem degree_nine_locked_core_residual (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E ≤ 24) (hiso : IsolatedSet E Z)
    (hZ : ∀ b ∈ Z, degree E b ≤ 9)
    (v : V) (hvZ : v ∈ Z) (h9 : degree E v = 9) :
    ∃ C p : Finset V, LockedNineCore E v C p := by
  classical
  let N := shadowNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  obtain ⟨p,hp2,hpN,hprof⟩ := degree_nine_codegree_profile E hs.1 hs.2.1 v h9
  let C := insert v (N \ p)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hC4 : C.card = 4 := by
    dsimp [C]
    rw [Finset.card_insert_of_not_mem (fun hm => hvN (Finset.mem_sdiff.mp hm).1),
      Finset.card_sdiff hpN,hN,hp2]
  have hd : Disjoint C p := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact hvN (hpN hp)
    · exact (Finset.mem_sdiff.mp h).2 hp
  have hP : closedNeighbors E v = C ∪ p := by
    ext a
    change a ∈ insert v N ↔ a ∈ insert v (N \ p) ∪ p
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hp' : a ∈ p
        · exact Or.inr hp'
        · exact Or.inl (Or.inr ⟨h,hp'⟩)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr h.1
      · exact Or.inr (hpN h)
  have hCeq : ∀ a ∈ C, closedNeighbors E a = C ∪ p := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | haN
    · subst a
      exact hP
    · obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp haN
      have h4 : codegree E v a = 4 := by rw [hprof a hm,if_neg hnot]
      have hn := degree_nine_four_neighbor_narrow_residual E hs Z hz hD hiso hZ
        v a hvZ h9 hm h4
      exact (narrow_codegree_four_closed_eq E hs.1 v a hN hm h4 hn).trans hP
  have hPc : (C ∪ p).card = 6 := by
    rw [Finset.card_union_of_disjoint hd,hC4,hp2]
  have hnarrow (a : V) (ha : a ∈ C) : (shadowNeighbors E a).card = 5 := by
    rw [← closedNeighbors_erase_self E a,hCeq a ha,
      Finset.card_erase_of_mem (Finset.mem_union_left _ ha),hPc]
  have hcore : C.powersetCard 3 ⊆ E := by
    intro e he
    obtain ⟨heC,he3⟩ := Finset.mem_powersetCard.mp he
    apply narrow_triangle_mem E hs e he3
    · intro a ha
      rw [hnarrow a (heC ha)]
    · intro a ha b hb hne
      rw [← closedNeighbors_erase_self E a,hCeq a (heC ha)]
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ (heC hb)⟩
  have hport : ∀ a ∈ p, codegree E v a = 3 := by
    intro a ha
    rw [hprof a (hpN ha),if_pos ha]
  have hspokes : ∀ a ∈ p, ∀ c ∈ C.erase v, ({v,a,c}:Finset V) ∈ E := by
    intro a ha c hc
    obtain ⟨hcv,hcC⟩ := Finset.mem_erase.mp hc
    have hcN : c ∈ N \ p := (Finset.mem_insert.mp hcC).resolve_left hcv
    have h4 : codegree E v c = 4 := by
      rw [hprof c (Finset.mem_sdiff.mp hcN).1,if_neg (Finset.mem_sdiff.mp hcN).2]
    have hne : a ≠ c := fun h => (Finset.mem_sdiff.mp hcN).2 (h ▸ ha)
    have he := codegree_four_all_spokes E hs.1 v c hN (Finset.mem_sdiff.mp hcN).1 h4 a
      (Finset.mem_erase.mpr ⟨hne,hpN ha⟩)
    have heq : ({v,c,a}:Finset V) = {v,a,c} := by ext b; simp [or_comm,or_left_comm]
    rwa [heq] at he
  have hwide : ∃ a ∈ p, 6 ≤ (shadowNeighbors E a).card := by
    obtain ⟨a,ha,hw⟩ := degree_nine_has_wide_neighbor E hs v h9
    refine ⟨a,?_ ,hw⟩
    by_contra hn
    have haC : a ∈ C := Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,hn⟩))
    have hc := hnarrow a haC
    omega
  exact ⟨C,p,⟨hC4,hp2,hd,Finset.mem_insert_self _ _,hCeq,hcore,hport,hspokes,hwide⟩⟩

end Finite

/-! Saturation within a locked core can be proved using incidence covers
rather than a general graph-theoretic formula for link matching rank. -/

theorem saturated_mem_of_center_covers (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (e : Finset V) (he : e.card = 3)
    (hc : ∀ v ∈ e, ∃ S : Finset V, ∃ T : Hypergraph V,
      IncidenceCover (insert e E) v S T) : e ∈ E := by
  classical
  by_contra hm
  obtain ⟨w,hl,hed,hw⟩ := hs.2.2 e he hm
  have hnew : ∃ i : Fin 6, w.edge i = e := by
    by_contra h
    apply hs.2.1
    refine ⟨w,hl,hed,?_⟩
    intro i
    obtain ⟨hne,hmem,hv,hu⟩ := hw i
    exact ⟨hne,(Finset.mem_insert.mp hmem).resolve_left
      (fun hh => h ⟨i,hh⟩),hv,hu⟩
  obtain ⟨i,hi⟩ := hnew
  have hv : w.center ∈ e := hi ▸ (hw i).2.2.1
  obtain ⟨S,T,hcov⟩ := hc w.center hv
  let F : Fin 6 → Sum V (Finset V) := fun i =>
    if w.leaf i ∈ S then Sum.inl (w.leaf i) else Sum.inr (w.edge i)
  have hF : ∀ i : Fin 6, F i ∈ S.disjSum T := by
    intro i
    obtain ⟨hne,hm,hv,hu⟩ := hw i
    by_cases h : w.leaf i ∈ S
    · simp [F,h]
    · have hT : w.edge i ∈ T := by
        by_contra hn
        exact h (hcov.2.2.2 _ (Finset.mem_filter.mpr ⟨hm,hv⟩) hn
          (Finset.mem_erase.mpr ⟨hne,hu⟩))
      simp [F,h,hT]
  have hinj : Function.Injective F := by
    intro i j hij
    by_cases hi : w.leaf i ∈ S <;> by_cases hj : w.leaf j ∈ S
    · simp [F,hi,hj] at hij
      exact hl i j hij
    · simp [F,hi,hj] at hij
    · simp [F,hi,hj] at hij
    · simp [F,hi,hj] at hij
      exact hed i j hij
  have hcard := Finset.card_le_card_of_injOn F
    (s := (Finset.univ : Finset (Fin 6))) (t := S.disjSum T)
    (fun i _ => hF i) (fun _ _ _ _ h => hinj h)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_disjSum] at hcard
  have hcost := hcov.2.2.1
  omega

theorem narrow_insert_cover (E : Hypergraph V) (e : Finset V) (v : V)
    (hn : (shadowNeighbors E v).card ≤ 5)
    (hp : e.erase v ⊆ shadowNeighbors E v) :
    IncidenceCover (insert e E) v (shadowNeighbors E v) ∅ := by
  refine ⟨not_mem_own_shadow E v,Finset.empty_subset _,by simpa using hn,?_⟩
  intro f hf _ u hu
  obtain ⟨hfm,hvf⟩ := Finset.mem_filter.mp hf
  rcases Finset.mem_insert.mp hfm with rfl | h
  · exact hp hu
  · exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨h,hvf⟩,hu⟩

theorem LockedNineCore.port_ne_core (E : Hypergraph V) (v : V)
    (C ports : Finset V) (h : LockedNineCore E v C ports)
    (a : V) (ha : a ∈ ports) : a ∉ C :=
  fun hm => (Finset.disjoint_left.mp h.disjoint) hm ha

theorem LockedNineCore.core_subset_port_shadow (E : Hypergraph V) (v : V)
    (C ports : Finset V) (h : LockedNineCore E v C ports)
    (a : V) (ha : a ∈ ports) : C ⊆ shadowNeighbors E a := by
  intro c hc
  have hne : a ≠ c := fun hh => h.port_ne_core E v C ports a ha (hh ▸ hc)
  exact (shadow_symmetric E c a).mp
    (h.core_adjacent E v C ports c a hc (Finset.mem_union_right _ ha) hne)

theorem LockedNineCore.force_port_pair (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (T : Hypergraph V) (hT : T.card ≤ 1) (hTsub : T ⊆ incident E a)
    (hcover : ∀ e ∈ incident E a, e ∉ T → e.erase a ⊆ C)
    (r : Finset V) (hr : r ∈ C.powersetCard 2) : insert a r ∈ E := by
  obtain ⟨hrC,hr2⟩ := Finset.mem_powersetCard.mp hr
  have haC := h.port_ne_core E v C ports a ha
  have har : a ∉ r := fun hh => haC (hrC hh)
  have he3 : (insert a r).card = 3 := by
    rw [Finset.card_insert_of_not_mem har,hr2]
  apply saturated_mem_of_center_covers E hs _ he3
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · refine ⟨C,T,haC,?_,by rw [h.core_card]; omega,?_⟩
    · intro e he
      obtain ⟨heE,hae⟩ := Finset.mem_filter.mp (hTsub he)
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr heE),hae⟩
    · intro e he hn
      obtain ⟨heE,hae⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_insert.mp heE with rfl | heE
      · rw [Finset.erase_insert har]
        exact hrC
      · exact hcover e (Finset.mem_filter.mpr ⟨heE,hae⟩) hn
  · have hxC := hrC hx
    refine ⟨shadowNeighbors E x,∅,narrow_insert_cover E _ x
      (by rw [h.core_narrow E v C ports x hxC]) ?_⟩
    intro b hb
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    apply h.core_adjacent E v C ports x b hxC _ hne
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Finset.mem_union_right _ ha
    · exact Finset.mem_union_left _ (hrC hm)

theorem link_pair_lifts (E : Hypergraph V) (a : V) (r : Finset V)
    (hr : r ∈ (incident E a).image (fun e => e.erase a)) :
    insert a r ∈ E := by
  obtain ⟨e,he,hpair⟩ := Finset.mem_image.mp hr
  rw [← hpair,Finset.insert_erase (Finset.mem_filter.mp he).2]
  exact (Finset.mem_filter.mp he).1

theorem edge_erased_mem_link (E : Hypergraph V) (a : V)
    (e : Finset V) (he : e ∈ E) (ha : a ∈ e) :
    e.erase a ∈ (incident E a).image (fun e => e.erase a) :=
  Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,ha⟩,rfl⟩

/-- A wide port of degree at least six is necessarily a complete
four-vertex core link plus a disjoint exceptional pair. -/
theorem LockedNineCore.strong_wide_port (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (hw : 6 ≤ (shadowNeighbors E a).card) (h6 : 6 ≤ degree E a) :
    degree E a = 7 ∧
    ∃ p : Finset V, p.card = 2 ∧ Disjoint C p ∧
      shadowNeighbors E a = C ∪ p ∧
      (incident E a).image (fun e => e.erase a) = C.powersetCard 2 ∪ {p} := by
  classical
  obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,hLc,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 a h6 hw
  have haC := h.port_ne_core E v C ports a ha
  have hvN := h.core_subset_port_shadow E v C ports a ha h.center_mem
  have hv3 : codegree E a v = 3 :=
    (codegree_symm E a v).trans (h.port_codegree a ha)
  have hvp : v ∉ p := by
    intro hm
    have hh := wide_link_pair_codegree_one E a S p L hd hN hLsub hlink v hm
    omega
  have hvS : v ∈ S := by
    rw [hN] at hvN
    exact (Finset.mem_union.mp hvN).resolve_right hvp
  have hCS : C ⊆ S := by
    intro c hc
    by_cases hcv : c = v
    · rwa [hcv]
    · have he := h.port_spokes a ha c (Finset.mem_erase.mpr ⟨hcv,hc⟩)
      have hev : v ≠ a := fun hh => haC (hh ▸ h.center_mem)
      have hec : c ≠ a := fun hh => haC (hh ▸ hc)
      have heq : ({v,a,c}:Finset V).erase a = {v,c} := by
        ext b
        simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hne,hv | ha | hc⟩
          · exact Or.inl hv
          · exact False.elim (hne ha)
          · exact Or.inr hc
        · rintro (hv | hc)
          · exact ⟨fun hh => hev (hv.symm.trans hh),Or.inl hv⟩
          · exact ⟨fun hh => hec (hc.symm.trans hh),Or.inr (Or.inr hc)⟩
      have hm := edge_erased_mem_link E a _ he (by simp)
      rw [heq,hlink] at hm
      rcases Finset.mem_union.mp hm with hl | hp'
      · exact (Finset.mem_powersetCard.mp (hLsub hl)).1 (by simp)
      · have heq' := Finset.mem_singleton.mp hp'
        exact False.elim (hvp (heq' ▸ (show v ∈ ({v,c}:Finset V) by simp)))
  have hCS' : C = S := Finset.eq_of_subset_of_card_le hCS (by rw [hS,h.core_card])
  subst S
  let T : Hypergraph V := {insert a p}
  have hpa : a ∉ p := by
    intro hm
    apply not_mem_own_shadow E a
    rw [hN]
    exact Finset.mem_union_right _ hm
  have hpE : insert a p ∈ E := by
    apply link_pair_lifts E a
    rw [hlink]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hTsub : T ⊆ incident E a := by
    intro e he
    have heq : e = insert a p := Finset.mem_singleton.mp he
    subst e
    exact Finset.mem_filter.mpr ⟨hpE,Finset.mem_insert_self _ _⟩
  have hcov : ∀ e ∈ incident E a, e ∉ T → e.erase a ⊆ C := by
    intro e he hn
    have hm : e.erase a ∈ (incident E a).image (fun f => f.erase a) :=
      Finset.mem_image.mpr ⟨e,he,rfl⟩
    rw [hlink] at hm
    rcases Finset.mem_union.mp hm with hl | hp'
    · exact (Finset.mem_powersetCard.mp (hLsub hl)).1
    · have heq : e.erase a = p := Finset.mem_singleton.mp hp'
      have h := congrArg (insert a) heq
      rw [Finset.insert_erase (Finset.mem_filter.mp he).2] at h
      exact False.elim (hn (Finset.mem_singleton.mpr h))
  have hfull : C.powersetCard 2 ⊆ L := by
    intro r hr
    have hrC := (Finset.mem_powersetCard.mp hr).1
    have har : a ∉ r := fun hm => haC (hrC hm)
    have he := h.force_port_pair E hs v C ports a ha T (by simp [T]) hTsub hcov r hr
    have hm := edge_erased_mem_link E a _ he (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert har,hlink] at hm
    rcases Finset.mem_union.mp hm with hl | hp'
    · exact hl
    · have heq : r = p := Finset.mem_singleton.mp hp'
      rw [heq] at hrC
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
      exact False.elim ((Finset.disjoint_left.mp hd) (hrC hu) hu)
  have heq : L = C.powersetCard 2 := Finset.Subset.antisymm hLsub hfull
  rw [heq,Finset.card_powersetCard,h.core_card] at hLc
  have h7 : degree E a = 7 := by norm_num [Nat.choose] at hLc; omega
  exact ⟨h7,p,hp,hd,hN,heq ▸ hlink⟩

theorem LockedNineCore.narrow_port_inside (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (hn : (shadowNeighbors E a).card ≤ 5) :
    shadowNeighbors E a ⊆ C ∪ ports := by
  classical
  intro u hu
  by_contra hout
  obtain ⟨e,he,hae,hue,hua⟩ := (mem_shadowNeighbors E a u).mp hu
  have hF : ((e.erase a).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hua,hue⟩),
      Finset.card_erase_of_mem hae,hs.1 e he]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < ((e.erase a).erase u).card by omega)
  obtain ⟨hbu,hb'⟩ := Finset.mem_erase.mp hb
  obtain ⟨hba,hbe⟩ := Finset.mem_erase.mp hb'
  have hbC : b ∉ C := by
    intro hm
    have hsub := edge_subset_closed E b e he hbe
    rw [h.closed_eq b hm] at hsub
    exact hout (hsub hue)
  have huC : u ∉ C := fun hm => hout (Finset.mem_union_left _ hm)
  have hbN := shadow_of_edge E e he a b hae hbe hba
  have hsub : insert u (insert b C) ⊆ shadowNeighbors E a :=
    Finset.insert_subset hu (Finset.insert_subset hbN
      (h.core_subset_port_shadow E v C ports a ha))
  have hun : u ∉ insert b C := by simp [Ne.symm hbu,huC]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hun,Finset.card_insert_of_not_mem hbC,h.core_card] at hc
  omega

theorem LockedNineCore.narrow_port_complete (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (hn : (shadowNeighbors E a).card ≤ 5)
    (r : Finset V) (hr : r ∈ C.powersetCard 2) : insert a r ∈ E := by
  have haC := h.port_ne_core E v C ports a ha
  obtain ⟨hrC,hr2⟩ := Finset.mem_powersetCard.mp hr
  have har : a ∉ r := fun hm => haC (hrC hm)
  have he3 : (insert a r).card = 3 := by
    rw [Finset.card_insert_of_not_mem har,hr2]
  apply saturated_mem_of_center_covers E hs _ he3
  intro x hx
  rcases Finset.mem_insert.mp hx with hxa | hx
  · subst x
    refine ⟨shadowNeighbors E a,∅,narrow_insert_cover E _ a hn ?_⟩
    rw [Finset.erase_insert har]
    exact hrC.trans (h.core_subset_port_shadow E v C ports a ha)
  · have hxC := hrC hx
    refine ⟨shadowNeighbors E x,∅,narrow_insert_cover E _ x
      (by rw [h.core_narrow E v C ports x hxC]) ?_⟩
    intro b hb
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    apply h.core_adjacent E v C ports x b hxC _ hne
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Finset.mem_union_right _ ha
    · exact Finset.mem_union_left _ (hrC hm)

/-- All six pairs on the core at a port already imply degree at least six. -/
theorem LockedNineCore.complete_port_degree_ge_six (E : Hypergraph V)
    (v : V) (C ports : Finset V) (h : LockedNineCore E v C ports)
    (a : V) (ha : a ∈ ports)
    (hc : ∀ r ∈ C.powersetCard 2, insert a r ∈ E) : 6 ≤ degree E a := by
  classical
  have haC := h.port_ne_core E v C ports a ha
  have hsub : C.powersetCard 2 ⊆ (incident E a).image (fun e => e.erase a) := by
    intro r hr
    have har : a ∉ r := fun hm => haC ((Finset.mem_powersetCard.mp hr).1 hm)
    have hm := edge_erased_mem_link E a _ (hc r hr) (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert har] at hm
    exact hm
  have hh := Finset.card_le_card hsub
  rw [Finset.card_powersetCard,h.core_card,link_image_card E a _ subset_rfl] at hh
  exact hh

/-- A port of degree at most five contains exactly its three forced
star edges among pairs on the locked four-vertex core. -/
theorem LockedNineCore.weak_port_core_exact (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (h5 : degree E a ≤ 5) :
    ((incident E a).filter (fun e => e.erase a ⊆ C)) =
      (C.erase v).image (fun c => ({v,a,c}:Finset V)) := by
  classical
  let I := (incident E a).filter (fun e => e.erase a ⊆ C)
  let S := (C.erase v).image (fun c => ({v,a,c}:Finset V))
  have haC := h.port_ne_core E v C ports a ha
  have hsub : S ⊆ I := by
    intro e he
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨h.port_spokes a ha c hc,by simp⟩,?_⟩
    intro b hb
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact h.center_mem
    · exact False.elim (hne rfl)
    · exact (Finset.mem_erase.mp hc).2
  have hS : S.card = 3 := by
    have hinj : Set.InjOn (fun c : V => ({v,a,c}:Finset V)) ↑(C.erase v) := by
      intro x hx y hy heq
      change ({v,a,x}:Finset V) = {v,a,y} at heq
      have hm : x ∈ ({v,a,y}:Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      exact (hm.resolve_left (Finset.mem_erase.mp hx).1).resolve_left
        (fun he => haC (he ▸ (Finset.mem_erase.mp hx).2))
    dsimp [S]
    rw [Finset.card_image_of_injOn hinj,Finset.card_erase_of_mem h.center_mem,
      h.core_card]
  have hI : I.card ≤ 3 := by
    by_contra hn
    have hI4 : 4 ≤ I.card := by omega
    let T := incident E a \ I
    have hI_sub : I ⊆ incident E a := Finset.filter_subset _ _
    have hsum := Finset.card_sdiff_add_card_eq_card hI_sub
    change T.card + I.card = degree E a at hsum
    have hT : T.card ≤ 1 := by omega
    have hcov : ∀ e ∈ incident E a, e ∉ T → e.erase a ⊆ C := by
      intro e he hnot
      have heI : e ∈ I := by
        by_cases hi : e ∈ I
        · exact hi
        · exact False.elim (hnot (Finset.mem_sdiff.mpr ⟨he,hi⟩))
      exact (Finset.mem_filter.mp heI).2
    have h6 := h.complete_port_degree_ge_six E v C ports a ha
      (h.force_port_pair E hs v C ports a ha T hT Finset.sdiff_subset hcov)
    omega
  change I = S
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem LockedNineCore.weak_port_spoke_or_extra (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (ha : a ∈ ports)
    (h5 : degree E a ≤ 5) :
    ∃ T : Hypergraph V, T.card ≤ 2 ∧ T ⊆ incident E a ∧
      (∀ e ∈ T, ¬ e.erase a ⊆ C) ∧
      incident E a = (C.erase v).image (fun c => ({v,a,c}:Finset V)) ∪ T := by
  classical
  let I := (incident E a).filter (fun e => e.erase a ⊆ C)
  let T := incident E a \ I
  have heq := h.weak_port_core_exact E hs v C ports a ha h5
  have haC := h.port_ne_core E v C ports a ha
  have hinj : Set.InjOn (fun c : V => ({v,a,c}:Finset V)) ↑(C.erase v) := by
    intro x hx y hy he
    change ({v,a,x}:Finset V) = {v,a,y} at he
    have hm : x ∈ ({v,a,y}:Finset V) := by rw [← he]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact (hm.resolve_left (Finset.mem_erase.mp hx).1).resolve_left
      (fun hh => haC (hh ▸ (Finset.mem_erase.mp hx).2))
  have hI : I.card = 3 := by
    change I = _ at heq
    rw [heq,Finset.card_image_of_injOn hinj,Finset.card_erase_of_mem h.center_mem,
      h.core_card]
  have hsub : I ⊆ incident E a := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  change T.card + I.card = degree E a at hsum
  refine ⟨T,by omega,Finset.sdiff_subset,?_,?_⟩
  · intro e he hc
    obtain ⟨heI,hn⟩ := Finset.mem_sdiff.mp he
    exact hn (Finset.mem_filter.mpr ⟨heI,hc⟩)
  · change I = _ at heq
    rw [← heq,Finset.union_comm,Finset.sdiff_union_of_subset hsub]

/-! A short budget argument excludes weak wide ports. Their two extra
edges can meet at most one core leaf, and one exterior vertex necessarily
has codegree one. -/

section WeakPort
variable [Fintype V]

theorem LockedNineCore.block_subset_residual (E : Hypergraph V) (Z : Finset V)
    (hiso : IsolatedSet E Z) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (hvZ : v ∈ Z) : C ∪ ports ⊆ Z := by
  rw [← h.closed_eq v h.center_mem]
  intro u hu
  rcases Finset.mem_insert.mp hu with heq | hn
  · exact heq.symm ▸ hvZ
  · exact shadow_subset_of_incident_closed E Z hiso v hvZ hn

theorem LockedNineCore.crossing_avoids_core (E : Hypergraph V)
    (v : V) (C ports : Finset V) (h : LockedNineCore E v C ports)
    (e : Finset V) (he : e ∈ E) (u : V) (hu : u ∈ e)
    (hout : u ∉ C ∪ ports) : Disjoint e C := by
  apply Finset.disjoint_left.mpr
  intro c hce hc
  exact hout ((h.closed_eq c hc) ▸ edge_subset_closed E c e he hce hu)

theorem weak_port_extra_unique_exterior_low (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C ports : Finset V)
    (h : LockedNineCore E v C ports) (a : V) (T : Hypergraph V)
    (hex : incident E a = (C.erase v).image (fun c => ({v,a,c}:Finset V)) ∪ T)
    (e : Finset V) (he : e ∈ T) (u : V) (hu : u ∈ e)
    (hout : u ∉ C ∪ ports) (ha : a ∈ ports)
    (hun : ∀ f ∈ T, u ∈ f → f = e)
    (hTsub : T ⊆ incident E a) : degree E u ≤ 7 := by
  have hua : u ≠ a := fun hh => hout (hh.symm ▸ Finset.mem_union_right C ha)
  have huC : u ∉ C := fun hm => hout (Finset.mem_union_left _ hm)
  have hcode : codegree E a u ≤ 1 := by
    have hsub : ((incident E a).filter (fun f => u ∈ f)) ⊆ {e} := by
      intro f hf
      obtain ⟨hfI,huf⟩ := Finset.mem_filter.mp hf
      rw [hex] at hfI
      rcases Finset.mem_union.mp hfI with hfS | hfT
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hfS
        simp only [Finset.mem_insert,Finset.mem_singleton] at huf
        rcases huf with heq | heq | heq
        · exact False.elim (huC (heq.symm ▸ h.center_mem))
        · exact False.elim (hua heq)
        · exact False.elim (huC (heq.symm ▸ (Finset.mem_erase.mp hc).2))
      · exact Finset.mem_singleton.mpr (hun f hfT huf)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    exact hc
  have heu := Finset.mem_filter.mp (hTsub he)
  have huN := shadow_of_edge E e heu.1 a u heu.2 hu hua
  by_contra hn
  have hc := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 u a (by omega)
    ((shadow_symmetric E a u).mp huN)
  rw [codegree_symm E u a] at hc
  omega

/-- At most two extra edges containing a port, together with a crossing,
force a low exterior vertex. If both extra edges cross, their symmetric
difference cannot consist only of the other port. -/
theorem LockedNineCore.weak_port_exterior_low (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (C : Finset V) (a b : V)
    (hab : a ≠ b) (h : LockedNineCore E v C {a,b})
    (T : Hypergraph V) (hT : T.card ≤ 2) (hTsub : T ⊆ incident E a)
    (hex : incident E a = (C.erase v).image (fun c => ({v,a,c}:Finset V)) ∪ T)
    (e : Finset V) (he : e ∈ T) (u : V) (hu : u ∈ e)
    (hout : u ∉ C ∪ {a,b}) :
    ∃ x : V, x ∈ shadowNeighbors E a ∧ x ∉ C ∪ {a,b} ∧ degree E x ≤ 7 := by
  classical
  have ha : a ∈ ({a,b}:Finset V) := by simp
  have make (g : Finset V) (hg : g ∈ T) (x : V) (hx : x ∈ g)
      (hxo : x ∉ C ∪ {a,b}) (hun : ∀ f ∈ T, x ∈ f → f = g) :
      ∃ x : V, x ∈ shadowNeighbors E a ∧ x ∉ C ∪ {a,b} ∧ degree E x ≤ 7 := by
    obtain ⟨hgE,hga⟩ := Finset.mem_filter.mp (hTsub hg)
    have hxa : x ≠ a := fun hh => hxo (hh.symm ▸ Finset.mem_union_right C ha)
    exact ⟨x,shadow_of_edge E g hgE a x hga hx hxa,hxo,
      weak_port_extra_unique_exterior_low E hs v C {a,b} h a T hex g hg x hx
        hxo ha hun hTsub⟩
  let R := T.erase e
  have hR : R.card ≤ 1 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem he]
    omega
  by_cases hn : R.card = 0
  · apply make e he u hu hout
    intro f hf huf
    by_contra hne
    have hfR : f ∈ R := Finset.mem_erase.mpr ⟨hne,hf⟩
    have hpos := Finset.card_pos.mpr ⟨f,hfR⟩
    omega
  have hR1 : R.card = 1 := by omega
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp hR1
  have hfR : f ∈ R := by rw [hf]; simp
  obtain ⟨hfe,hfT⟩ := Finset.mem_erase.mp hfR
  have hcases : ∀ g ∈ T, g = e ∨ g = f := by
    intro g hg
    by_cases hge : g = e
    · exact Or.inl hge
    · have hm : g ∈ R := Finset.mem_erase.mpr ⟨hge,hg⟩
      rw [hf] at hm
      exact Or.inr (Finset.mem_singleton.mp hm)
  by_cases huf : u ∈ f
  · obtain ⟨heE,hea⟩ := Finset.mem_filter.mp (hTsub he)
    obtain ⟨hfE,hfa⟩ := Finset.mem_filter.mp (hTsub hfT)
    have hdE := h.crossing_avoids_core E v C {a,b} e heE u hu hout
    have hdF := h.crossing_avoids_core E v C {a,b} f hfE u huf hout
    have hxy : ∃ x ∈ e, x ∉ f := by
      by_contra hh
      push_neg at hh
      have heq := Finset.eq_of_subset_of_card_le hh (by rw [hs.1 e heE,hs.1 f hfE])
      exact hfe heq.symm
    have hyx : ∃ y ∈ f, y ∉ e := by
      by_contra hh
      push_neg at hh
      have heq := Finset.eq_of_subset_of_card_le hh (by rw [hs.1 e heE,hs.1 f hfE])
      exact hfe heq
    obtain ⟨x,hxe,hxf⟩ := hxy
    obtain ⟨y,hyf,hye⟩ := hyx
    have hxC : x ∉ C := (Finset.disjoint_left.mp hdE) hxe
    have hyC : y ∉ C := (Finset.disjoint_left.mp hdF) hyf
    have hxa : x ≠ a := fun hh => hxf (hh.symm ▸ hfa)
    have hya : y ≠ a := fun hh => hye (hh.symm ▸ hea)
    by_cases hxb : x = b
    · have hyb : y ≠ b := fun hh => hye (hh.symm ▸ hxb ▸ hxe)
      have hyo : y ∉ C ∪ ({a,b}:Finset V) := by simp [hyC,hya,hyb]
      apply make f hfT y hyf hyo
      intro g hg hyg
      rcases hcases g hg with rfl | rfl
      · exact False.elim (hye hyg)
      · rfl
    · have hxo : x ∉ C ∪ ({a,b}:Finset V) := by simp [hxC,hxa,hxb]
      apply make e he x hxe hxo
      intro g hg hxg
      rcases hcases g hg with rfl | rfl
      · rfl
      · exact False.elim (hxf hxg)
  · apply make e he u hu hout
    intro g hg hug
    rcases hcases g hg with rfl | rfl
    · rfl
    · exact False.elim (huf hug)

/-- The two-edge remainder argument eliminates all weak wide ports,
independently of which form the other port has. -/
theorem LockedNineCore.weak_wide_port_impossible_pair (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E ≤ 24) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (C : Finset V) (a b : V) (hab : a ≠ b)
    (h : LockedNineCore E v C {a,b})
    (hw : 6 ≤ (shadowNeighbors E a).card) (h5 : degree E a ≤ 5) : False := by
  classical
  let P := C ∪ ({a,b}:Finset V)
  let Low := Z.filter (fun x => degree E x ≤ 7)
  have ha : a ∈ ({a,b}:Finset V) := by simp
  have hb : b ∈ ({a,b}:Finset V) := by simp
  have haC := h.port_ne_core E v C {a,b} a ha
  have hbC := h.port_ne_core E v C {a,b} b hb
  have hPZ : P ⊆ Z := h.block_subset_residual E Z hiso v C {a,b} hvZ
  have haP : a ∈ P := Finset.mem_union_right _ ha
  have hbP : b ∈ P := Finset.mem_union_right _ hb
  have haZ := hPZ haP
  have hbZ := hPZ hbP
  obtain ⟨T,hT,hTsub,hTnon,hex⟩ := h.weak_port_spoke_or_extra E hs v C {a,b} a ha h5
  have hPcard : P.card = 6 := h.block_card E v C {a,b}
  have hexterior : ∃ u ∈ shadowNeighbors E a, u ∉ P := by
    by_contra hn
    push_neg at hn
    have hsub : shadowNeighbors E a ⊆ P.erase a := by
      intro u hu
      have hne : u ≠ a := fun he => not_mem_own_shadow E a (he ▸ hu)
      exact Finset.mem_erase.mpr ⟨hne,hn u hu⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP,hPcard] at hc
    omega
  obtain ⟨u,huN,huout⟩ := hexterior
  obtain ⟨e,heE,hea,heu,_⟩ := (mem_shadowNeighbors E a u).mp huN
  have heI : e ∈ incident E a := Finset.mem_filter.mpr ⟨heE,hea⟩
  have heT : e ∈ T := by
    rw [hex] at heI
    rcases Finset.mem_union.mp heI with heS | heT
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp heS
      simp only [Finset.mem_insert,Finset.mem_singleton] at heu
      rcases heu with rfl | rfl | rfl
      · exact False.elim (huout (Finset.mem_union_left _ h.center_mem))
      · exact False.elim (huout haP)
      · exact False.elim (huout (Finset.mem_union_left _ (Finset.mem_erase.mp hc).2))
    · exact heT
  obtain ⟨x,hxN,hxout,hx7⟩ := h.weak_port_exterior_low E hs v C a b hab
    T hT hTsub hex e heT u heu huout
  have hxZ := shadow_subset_of_incident_closed E Z hiso a haZ hxN
  let I := T.filter (fun g => g ⊆ P)
  have hI : I.card ≤ 1 := by
    have hsub : I ⊆ T.erase e := by
      intro f hf
      obtain ⟨hfT,hfP⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨fun hh => huout (hfP (hh.symm ▸ heu)),hfT⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem heT] at hc
    omega
  have hb_in_extra (g : Finset V) (hg : g ∈ I) : b ∈ g := by
    obtain ⟨hgT,hgP⟩ := Finset.mem_filter.mp hg
    have hn := hTnon g hgT
    by_contra hbn
    apply hn
    intro c hc
    obtain ⟨hca,hcg⟩ := Finset.mem_erase.mp hc
    rcases Finset.mem_union.mp (hgP hcg) with hcC | hp
    · exact hcC
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact False.elim (hca rfl)
      · exact False.elim (hbn hcg)
  let B := I.biUnion (fun g => C ∩ g)
  have hB : B.card ≤ 1 := by
    have hsmall : ∀ g ∈ I, (C ∩ g).card ≤ 1 := by
      intro g hg
      have hgT := (Finset.mem_filter.mp hg).1
      obtain ⟨hgE,hga⟩ := Finset.mem_filter.mp (hTsub hgT)
      have hgb := hb_in_extra g hg
      have hsub : C ∩ g ⊆ (g.erase a).erase b := by
        intro y hy
        obtain ⟨hyC,hyg⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨fun hh => hbC (hh ▸ hyC),
          Finset.mem_erase.mpr ⟨fun hh => haC (hh ▸ hyC),hyg⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨Ne.symm hab,hgb⟩),
        Finset.card_erase_of_mem hga,hs.1 g hgE] at hc
      exact hc
    calc
      B.card ≤ ∑ g ∈ I, (C ∩ g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ I, (1:ℕ) := Finset.sum_le_sum hsmall
      _ = I.card := by simp
      _ ≤ 1 := hI
  have hleaf_code (c : V) (hc : c ∈ C.erase v) :
      codegree E a c ≤ 1 + (if c ∈ B then 1 else 0) := by
    let J := I.filter (fun g => c ∈ g)
    have hsub : ((incident E a).filter (fun g => c ∈ g)) ⊆
        insert ({v,a,c}:Finset V) J := by
      intro g hg
      obtain ⟨hgI,hcg⟩ := Finset.mem_filter.mp hg
      rw [hex] at hgI
      rcases Finset.mem_union.mp hgI with hgS | hgT
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hgS
        have hcv := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := fun hh => haC (hh ▸ (Finset.mem_erase.mp hc).2)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hcg
        have hcd := (hcg.resolve_left hcv).resolve_left hca
        subst d
        exact Finset.mem_insert_self _ _
      · have hgP : g ⊆ P := by
          have hs' := edge_subset_closed E c g (Finset.mem_filter.mp (hTsub hgT)).1 hcg
          rw [h.closed_eq c (Finset.mem_erase.mp hc).2] at hs'
          exact hs'
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hgT,hgP⟩,hcg⟩))
    have hJ : J.card ≤ 1 := (Finset.card_filter_le _ _).trans hI
    have hcJ : J.card ≤ if c ∈ B then 1 else 0 := by
      by_cases hm : c ∈ B
      · simpa [hm] using hJ
      · have hzero : J = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro g hg
          obtain ⟨hgI,hcg⟩ := Finset.mem_filter.mp hg
          exact hm (Finset.mem_biUnion.mpr ⟨g,hgI,
            Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hc).2,hcg⟩⟩)
        simp [hzero,hm]
    calc
      codegree E a c ≤ (insert ({v,a,c}:Finset V) J).card := Finset.card_le_card hsub
      _ ≤ J.card+1 := Finset.card_insert_le _ _
      _ ≤ _ := by omega
  have hb7 : degree E b ≤ 7 := by
    by_contra hn
    have hN5 := high_degree_shadow_five E hs.1 hs.2.1 b (by omega)
    have hNP := h.narrow_port_inside E hs v C {a,b} b hb (by omega)
    have haN : a ∈ shadowNeighbors E b := by
      by_contra hnot
      have hsub : shadowNeighbors E b ⊆ C := by
        intro y hy
        rcases Finset.mem_union.mp (hNP hy) with hyC | hyP
        · exact hyC
        · simp only [Finset.mem_insert,Finset.mem_singleton] at hyP
          rcases hyP with hya | hyb
          · exact False.elim (hnot (hya ▸ hy))
          · exact False.elim (not_mem_own_shadow E b (hyb ▸ hy))
      have hc := Finset.card_le_card hsub
      rw [hN5,h.core_card] at hc
      omega
    have hsub : ((incident E a).filter (fun g => b ∈ g)) ⊆ I := by
      intro g hg
      obtain ⟨hgI,hbg⟩ := Finset.mem_filter.mp hg
      rw [hex] at hgI
      rcases Finset.mem_union.mp hgI with hgS | hgT
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hgS
        simp only [Finset.mem_insert,Finset.mem_singleton] at hbg
        rcases hbg with h' | h' | h'
        · exact False.elim (hbC (h'.symm ▸ h.center_mem))
        · exact False.elim (hab h'.symm)
        · exact False.elim (hbC (h'.symm ▸ (Finset.mem_erase.mp hc).2))
      · have hgP : g ⊆ P := by
          intro y hy
          by_cases hh : y = b
          · exact hh.symm ▸ hbP
          · exact hNP (shadow_of_edge E g (Finset.mem_filter.mp (hTsub hgT)).1 b y hbg hy hh)
        exact Finset.mem_filter.mpr ⟨hgT,hgP⟩
    have hc := (Finset.card_le_card hsub).trans hI
    change codegree E a b ≤ 1 at hc
    have h2 := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 b a (by omega) haN
    rw [codegree_symm E b a] at h2
    omega
  let K := C.erase v \ B
  have hK : 2 ≤ K.card := by
    have hsub : C.erase v ⊆ K ∪ B := by
      intro c hc
      by_cases hh : c ∈ B
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,hh⟩)
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le K B)
    rw [Finset.card_erase_of_mem h.center_mem,h.core_card] at hcount
    omega
  have hKL : K ⊆ Low := by
    intro c hc
    obtain ⟨hcK,hcB⟩ := Finset.mem_sdiff.mp hc
    have hcC := (Finset.mem_erase.mp hcK).2
    have hcZ := hPZ (Finset.mem_union_left _ hcC)
    have hcode := hleaf_code c hcK
    simp only [if_neg hcB,add_zero] at hcode
    have hcN := h.core_adjacent E v C {a,b} c a hcC haP
      (fun hh => haC (hh ▸ hcC))
    have hc7 : degree E c ≤ 7 := by
      by_cases h8 : 8 ≤ degree E c
      · have h2 := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 c a h8 hcN
        rw [codegree_symm E c a] at h2
        omega
      · omega
    exact Finset.mem_filter.mpr ⟨hcZ,hc7⟩
  have haL : a ∈ Low := Finset.mem_filter.mpr ⟨haZ,by omega⟩
  have hbL : b ∈ Low := Finset.mem_filter.mpr ⟨hbZ,hb7⟩
  have hxL : x ∈ Low := Finset.mem_filter.mpr ⟨hxZ,hx7⟩
  have hcount (A : Finset V) (hAC : A ⊆ C) (hAL : A ⊆ Low) :
      A.card+3 ≤ Low.card := by
    have han : a ∉ A := fun hm => haC (hAC hm)
    have hbn : b ∉ insert a A := by
      simp only [Finset.mem_insert]
      exact fun hm => hm.elim (Ne.symm hab) (fun h' => hbC (hAC h'))
    have hxn : x ∉ insert b (insert a A) := by
      simp only [Finset.mem_insert]
      intro hm
      rcases hm with rfl | rfl | hm
      · exact hxout hbP
      · exact hxout haP
      · exact hxout (Finset.mem_union_left _ (hAC hm))
    have hcard := Finset.card_le_card
      (Finset.insert_subset hxL (Finset.insert_subset hbL (Finset.insert_subset haL hAL)))
    rw [Finset.card_insert_of_not_mem hxn,Finset.card_insert_of_not_mem hbn,
      Finset.card_insert_of_not_mem han] at hcard
    omega
  have hlow : 5 ≤ Low.card := by
    have hc := hcount K (fun y hy => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2) hKL
    omega
  obtain ⟨hLow,hno8⟩ := five_low_with_degree_five_budget E Z hz hD hZ ⟨a,haZ,h5⟩ hlow
  have hAll : C.erase v ⊆ Low := by
    intro c hc
    have hcC := (Finset.mem_erase.mp hc).2
    have hcZ := hPZ (Finset.mem_union_left _ hcC)
    have hcN := h.core_adjacent E v C {a,b} c a hcC haP
      (fun hh => haC (hh ▸ hcC))
    have hcode : codegree E a c ≤ 2 := by
      have hh := hleaf_code c hc
      split at hh <;> omega
    have hc8 : degree E c ≤ 8 := by
      by_cases h9 : degree E c = 9
      · have h3 := degree_nine_codegree_ge_three E hs.1 hs.2.1 c a h9 hcN
        rw [codegree_symm E c a] at h3
        omega
      · have hh := hZ c hcZ
        omega
    exact Finset.mem_filter.mpr ⟨hcZ,hno8 c hcZ hc8⟩
  have hc := hcount (C.erase v) (Finset.erase_subset _ _) hAll
  rw [Finset.card_erase_of_mem h.center_mem,h.core_card] at hc
  change Low.card = 5 at hLow
  omega

end WeakPort

/-! Regular blocks and their degree-nine cores. -/

def RegularCorePort (E : Hypergraph V) (C : Finset V) (a : V) : Prop :=
  (degree E a = 6 ∧ shadowNeighbors E a = C ∧
    ((incident E a).image fun e => e.erase a) = C.powersetCard 2) ∨
  (degree E a = 7 ∧ ∃ p : Finset V, p.card = 2 ∧ Disjoint C p ∧
    shadowNeighbors E a = C ∪ p ∧
    ((incident E a).image fun e => e.erase a) = C.powersetCard 2 ∪ {p})

theorem RegularCorePort.degree_cases (E : Hypergraph V) (C : Finset V) (a : V)
    (h : RegularCorePort E C a) : degree E a = 6 ∨ degree E a = 7 := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem RegularCorePort.complete (E : Hypergraph V) (C : Finset V) (a : V)
    (h : RegularCorePort E C a) :
    ∀ r ∈ C.powersetCard 2, insert a r ∈ E := by
  intro r hr
  apply link_pair_lifts E a
  rcases h with ⟨_,_,hl⟩ | ⟨_,p,_,_,_,hl⟩
  · rwa [hl]
  · rw [hl]
    exact Finset.mem_union_left _ hr

theorem RegularCorePort.outside_codegree_one (E : Hypergraph V) (C : Finset V)
    (a : V) (h : RegularCorePort E C a) (x : V)
    (hx : x ∈ shadowNeighbors E a) (hxC : x ∉ C) : codegree E a x = 1 := by
  rcases h with ⟨_,hN,_⟩ | ⟨_,p,_,hd,hN,hl⟩
  · exact False.elim (hxC (hN ▸ hx))
  · have hp : x ∈ p := (Finset.mem_union.mp (hN ▸ hx)).resolve_left hxC
    exact wide_link_pair_codegree_one E a C p _ hd hN subset_rfl hl x hp

theorem RegularCorePort.core_codegree (E : Hypergraph V) (C : Finset V)
    (hc : C.card = 4) (a : V) (h : RegularCorePort E C a)
    (x : V) (hx : x ∈ C) : codegree E a x = 3 := by
  have hxN : x ∈ shadowNeighbors E a := by
    rcases h with ⟨_,hN,_⟩ | ⟨_,p,_,_,hN,_⟩
    · rw [hN]; exact hx
    · rw [hN]; exact Finset.mem_union_left _ hx
  have hne : x ≠ a := fun he => not_mem_own_shadow E a (he ▸ hxN)
  rw [codegree_eq_link_filter E a x hne]
  rcases h with ⟨_,_,hl⟩ | ⟨_,p,_,hd,_,hl⟩
  · rw [hl,complete_pairs_filter_card C x hx,hc]
  · have hxp : x ∉ p := (Finset.disjoint_left.mp hd) hx
    have hempty : ({p}:Finset (Finset V)).filter (fun q => x ∈ q) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro q hq
      obtain ⟨hq',hm⟩ := Finset.mem_filter.mp hq
      exact hxp ((Finset.mem_singleton.mp hq') ▸ hm)
    rw [hl,Finset.filter_union,hempty,Finset.union_empty,
      complete_pairs_filter_card C x hx,hc]

theorem RegularCorePort.core_characterized (E : Hypergraph V) (C : Finset V)
    (hc : C.card = 4) (a : V) (h : RegularCorePort E C a) :
    C = (shadowNeighbors E a).filter (fun x => 2 ≤ codegree E a x) := by
  ext x
  constructor
  · intro hx
    have hxN : x ∈ shadowNeighbors E a := by
      rcases h with ⟨_,hn,_⟩ | ⟨_,p,_,_,hn,_⟩
      · rw [hn]; exact hx
      · rw [hn]; exact Finset.mem_union_left _ hx
    have h3 := h.core_codegree E C hc a x hx
    exact Finset.mem_filter.mpr ⟨hxN,by omega⟩
  · intro hx
    obtain ⟨hxN,h2⟩ := Finset.mem_filter.mp hx
    by_contra hn
    have h1 := h.outside_codegree_one E C a x hxN hn
    omega

/-- No hyperedge of a regular port can mix a core vertex with a
non-core vertex other than the port itself. -/
theorem RegularCorePort.no_mixed_pair (E : Hypergraph V) (C : Finset V)
    (a : V) (h : RegularCorePort E C a) (e : Finset V) (he : e ∈ E)
    (ha : a ∈ e) (c x : V) (hc : c ∈ C) (hx : x ∉ C)
    (hca : c ≠ a) (hxa : x ≠ a) (hce : c ∈ e) (hxe : x ∈ e) : False := by
  have hm := edge_erased_mem_link E a e he ha
  have hcm : c ∈ e.erase a := Finset.mem_erase.mpr ⟨hca,hce⟩
  have hxm : x ∈ e.erase a := Finset.mem_erase.mpr ⟨hxa,hxe⟩
  rcases h with ⟨_,_,hl⟩ | ⟨_,p,_,hd,_,hl⟩
  · rw [hl] at hm
    exact hx ((Finset.mem_powersetCard.mp hm).1 hxm)
  · rw [hl] at hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hx ((Finset.mem_powersetCard.mp h1).1 hxm)
    · have heq := Finset.mem_singleton.mp h2
      exact (Finset.disjoint_left.mp hd) hc (heq ▸ hcm)

/-- A collection of distinct third vertices yields a lower codegree bound. -/
theorem codegree_ge_of_thirds (E : Hypergraph V) (a b : V) (hab : a ≠ b)
    (S : Finset V) (ha : a ∉ S) (hb : b ∉ S)
    (hE : ∀ x ∈ S, ({a,b,x}:Finset V) ∈ E) :
    S.card ≤ codegree E a b := by
  have hm : ∀ x ∈ S, ({a,b,x}:Finset V) ∈
      ((incident E a).filter (fun e => b ∈ e)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hE x hx,by simp⟩,by simp⟩
  have hi : Set.InjOn (fun x : V => ({a,b,x}:Finset V)) ↑S := by
    intro x hx y hy he
    change ({a,b,x}:Finset V) = {a,b,y} at he
    have hxm : x ∈ ({a,b,y}:Finset V) := by rw [← he]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxm
    exact (hxm.resolve_left (fun hh => ha (hh ▸ hx))).resolve_left
      (fun hh => hb (hh ▸ hx))
  exact Finset.card_le_card_of_injOn (fun x => ({a,b,x}:Finset V)) hm hi

section RegularBlock
variable [Fintype V]

theorem complete_four_core_two_ports_degree_ge_nine (E : Hypergraph V)
    (hu : ThreeUniform E) (C : Finset V) (hc : C.card = 4)
    (a b : V) (hab : a ≠ b) (ha : a ∉ C) (hb : b ∉ C)
    (hC : C.powersetCard 3 ⊆ E)
    (hp : ∀ p ∈ ({a,b}:Finset V), ∀ r ∈ C.powersetCard 2, insert p r ∈ E)
    (x : V) (hx : x ∈ C) : 9 ≤ degree E x := by
  classical
  let K := C.erase x
  let P := ({a,b}:Finset V)
  have hK : K.card = 3 := by dsimp [K]; rw [Finset.card_erase_of_mem hx,hc]
  have hP : P.card = 2 := Finset.card_eq_two.mpr ⟨a,b,hab,rfl⟩
  have hKP : Disjoint K P := by
    apply Finset.disjoint_left.mpr
    intro y hy hp
    have hyC := (Finset.mem_erase.mp hy).2
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hya | hyb
    · exact ha (hya ▸ hyC)
    · exact hb (hyb ▸ hyC)
  have hcorecode : ∀ y ∈ K, 4 ≤ codegree E x y := by
    intro y hy
    obtain ⟨hyx,hyC⟩ := Finset.mem_erase.mp hy
    let S := (K.erase y) ∪ P
    have hS : S.card = 4 := by
      dsimp [S]
      rw [Finset.card_union_of_disjoint (hKP.mono_left (Finset.erase_subset _ _)),
        Finset.card_erase_of_mem hy,hK,hP]
    have hxs : x ∉ S := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.not_mem_erase x C) (Finset.mem_erase.mp h1).2
      · simp only [P,Finset.mem_insert,Finset.mem_singleton] at h2
        exact h2.elim (fun hh => ha (hh ▸ hx)) (fun hh => hb (hh ▸ hx))
    have hys : y ∉ S := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.not_mem_erase y K) h1
      · exact (Finset.disjoint_left.mp hKP) hy h2
    have htrip : ∀ t ∈ S, ({x,y,t}:Finset V) ∈ E := by
      intro t ht
      rcases Finset.mem_union.mp ht with htK | htP
      · obtain ⟨hty,ht'⟩ := Finset.mem_erase.mp htK
        obtain ⟨htx,htC⟩ := Finset.mem_erase.mp ht'
        apply hC
        refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx
          (Finset.insert_subset hyC (Finset.singleton_subset_iff.mpr htC)),?_⟩
        exact Finset.card_eq_three.mpr ⟨x,y,t,Ne.symm hyx,Ne.symm htx,
          Ne.symm hty,rfl⟩
      · have hr : ({x,y}:Finset V) ∈ C.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx
            (Finset.singleton_subset_iff.mpr hyC),
            Finset.card_eq_two.mpr ⟨x,y,Ne.symm hyx,rfl⟩⟩
        have he := hp t htP _ hr
        have heq : insert t ({x,y}:Finset V) = {x,y,t} := by
          ext z; simp [or_comm,or_left_comm]
        rwa [heq] at he
    rw [← hS]
    exact codegree_ge_of_thirds E x y (Ne.symm hyx) S hxs hys htrip
  have hportcode : ∀ p ∈ P, 3 ≤ codegree E x p := by
    intro p hpP
    have hpC : p ∉ C := by
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hpP
      rcases hpP with hpa | hpb
      · exact fun hm => ha (hpa ▸ hm)
      · exact fun hm => hb (hpb ▸ hm)
    have hxp : x ≠ p := fun he => hpC (he ▸ hx)
    have htrip : ∀ t ∈ K, ({x,p,t}:Finset V) ∈ E := by
      intro t ht
      obtain ⟨htx,htC⟩ := Finset.mem_erase.mp ht
      have hr : ({x,t}:Finset V) ∈ C.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx
          (Finset.singleton_subset_iff.mpr htC),
          Finset.card_eq_two.mpr ⟨x,t,Ne.symm htx,rfl⟩⟩
      have he := hp p hpP _ hr
      have heq : insert p ({x,t}:Finset V) = {x,p,t} := by
        ext z; simp [or_left_comm]
      rwa [heq] at he
    rw [← hK]
    exact codegree_ge_of_thirds E x p hxp K (Finset.not_mem_erase _ _)
      (fun hm => hpC (Finset.mem_erase.mp hm).2) htrip
  have hsub : K ∪ P ⊆ shadowNeighbors E x := by
    intro y hy
    have hycode : 0 < codegree E x y := by
      rcases Finset.mem_union.mp hy with h1 | h2
      · have hh := hcorecode y h1; omega
      · have hh := hportcode y h2; omega
    have hne : y ≠ x := by
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact (Finset.mem_erase.mp h1).1
      · simp only [P,Finset.mem_insert,Finset.mem_singleton] at h2
        exact fun he => h2.elim (fun hh => ha (hh ▸ he.symm ▸ hx))
          (fun hh => hb (hh ▸ he.symm ▸ hx))
    change 0 < ((incident E x).filter (fun e => y ∈ e)).card at hycode
    obtain ⟨e,he⟩ := Finset.card_pos.mp hycode
    obtain ⟨heI,hey⟩ := Finset.mem_filter.mp he
    obtain ⟨heE,hex⟩ := Finset.mem_filter.mp heI
    exact (mem_shadowNeighbors E x y).mpr ⟨e,heE,hex,hey,hne⟩
  have hsumK : 12 ≤ ∑ y ∈ K, codegree E x y := by
    have hh := Finset.sum_le_sum hcorecode
    simpa [hK] using hh
  have hsumP : 6 ≤ ∑ y ∈ P, codegree E x y := by
    have hh := Finset.sum_le_sum hportcode
    simpa [hP] using hh
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _ : ∀ i ∈ shadowNeighbors E x,
      i ∉ K ∪ P → 0 ≤ codegree E x i)
  rw [Finset.sum_union hKP,codegree_sum_shadow E hu x] at hsum
  omega

/-- A regular block consists of four degree-nine vertices with the
same closed neighborhood and two ports having complete core links. -/
structure RegularNineBlock (E : Hypergraph V) (C ports : Finset V) : Prop where
  core_card : C.card = 4
  ports_card : ports.card = 2
  disjoint : Disjoint C ports
  core_closed : ∀ x ∈ C, closedNeighbors E x = C ∪ ports
  core_nine : ∀ x ∈ C, degree E x = 9
  core_edges : C.powersetCard 3 ⊆ E
  regular_port : ∀ a ∈ ports, RegularCorePort E C a
  some_wide : ∃ a ∈ ports, degree E a = 7

theorem LockedNineCore.regularize_pair (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E ≤ 24) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (C : Finset V) (a b : V) (hab : a ≠ b)
    (h : LockedNineCore E v C {a,b})
    (hwide : 6 ≤ (shadowNeighbors E a).card) :
    RegularNineBlock E C {a,b} := by
  classical
  have ha : a ∈ ({a,b}:Finset V) := by simp
  have hb : b ∈ ({a,b}:Finset V) := by simp
  have haC := h.port_ne_core E v C {a,b} a ha
  have hbC := h.port_ne_core E v C {a,b} b hb
  have ha6 : 6 ≤ degree E a := by
    by_cases hh : degree E a ≤ 5
    · exact False.elim (h.weak_wide_port_impossible_pair E hs Z hz hD hiso hZ
        v hvZ C a b hab hwide hh)
    · omega
  have haR : RegularCorePort E C a := Or.inr
    (h.strong_wide_port E hs v C {a,b} a ha hwide ha6)
  have hbR : RegularCorePort E C b := by
    by_cases hw : 6 ≤ (shadowNeighbors E b).card
    · have hb6 : 6 ≤ degree E b := by
        by_cases hh : degree E b ≤ 5
        · have hswap : ({a,b}:Finset V) = {b,a} := by ext x; simp [or_comm]
          have h' : LockedNineCore E v C {b,a} := hswap ▸ h
          exact False.elim (h'.weak_wide_port_impossible_pair E hs Z hz hD hiso hZ
            v hvZ C b a (Ne.symm hab) hw hh)
        · omega
      exact Or.inr (h.strong_wide_port E hs v C {a,b} b hb hw hb6)
    · have hn : (shadowNeighbors E b).card ≤ 5 := by omega
      have hNsub := h.narrow_port_inside E hs v C {a,b} b hb hn
      have haN : a ∉ shadowNeighbors E b := by
        intro hm
        obtain ⟨e,he,hbe,hae,_⟩ := (mem_shadowNeighbors E b a).mp hm
        have hS : ((e.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab,hbe⟩),
            Finset.card_erase_of_mem hae,hs.1 e he]
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((e.erase a).erase b).card by omega)
        obtain ⟨hxb,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxa,hxe⟩ := Finset.mem_erase.mp hx'
        have hxN := shadow_of_edge E e he b x hbe hxe hxb
        have hxC : x ∈ C := by
          rcases Finset.mem_union.mp (hNsub hxN) with hc | hp
          · exact hc
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
            exact False.elim (hp.elim hxa hxb)
        exact haR.no_mixed_pair E C a e he hae x b hxC hbC hxa
          (Ne.symm hab) hxe hbe
      have hN : shadowNeighbors E b = C := by
        apply Finset.Subset.antisymm _ (h.core_subset_port_shadow E v C {a,b} b hb)
        intro x hx
        rcases Finset.mem_union.mp (hNsub hx) with hc | hp
        · exact hc
        · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with hea | heb
          · exact False.elim (haN (hea ▸ hx))
          · exact False.elim (not_mem_own_shadow E b (heb ▸ hx))
      have hl : ((incident E b).image fun e => e.erase b) = C.powersetCard 2 := by
        apply Finset.Subset.antisymm
        · apply link_image_subset E b hs.1 _ subset_rfl
          intro e he x hx
          rw [← hN]
          exact Finset.mem_biUnion.mpr ⟨e,he,hx⟩
        · intro r hr
          have hbr : b ∉ r := fun hh => hbC ((Finset.mem_powersetCard.mp hr).1 hh)
          have he := h.narrow_port_complete E hs v C {a,b} b hb hn r hr
          have hm := edge_erased_mem_link E b _ he (Finset.mem_insert_self _ _)
          rw [Finset.erase_insert hbr] at hm
          exact hm
      have hd : degree E b = 6 := by
        have hcard := link_image_card E b (incident E b) subset_rfl
        rw [hl,Finset.card_powersetCard,h.core_card] at hcard
        exact hcard.symm
      exact Or.inl ⟨hd,hN,hl⟩
  have hR : ∀ p ∈ ({a,b}:Finset V), RegularCorePort E C p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hea | heb
    · exact hea.symm ▸ haR
    · exact heb.symm ▸ hbR
  have hPZ := h.block_subset_residual E Z hiso v C {a,b} hvZ
  have h9 : ∀ x ∈ C, degree E x = 9 := by
    intro x hx
    have hge := complete_four_core_two_ports_degree_ge_nine E hs.1 C h.core_card
      a b hab haC hbC h.core_edges (fun p hp => (hR p hp).complete E C p) x hx
    have hle := hZ x (hPZ (Finset.mem_union_left _ hx))
    omega
  refine ⟨h.core_card,h.ports_card,h.disjoint,h.closed_eq,h9,h.core_edges,hR,?_⟩
  exact ⟨a,ha,(h.strong_wide_port E hs v C {a,b} a ha hwide ha6).1⟩

theorem degree_nine_regular_block (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E ≤ 24) (hiso : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (v : V) (hvZ : v ∈ Z) (h9 : degree E v = 9) :
    ∃ C ports : Finset V, v ∈ C ∧ C ∪ ports ⊆ Z ∧ RegularNineBlock E C ports := by
  obtain ⟨C,ports,h⟩ := degree_nine_locked_core_residual E hs Z hz hD hiso hZ v hvZ h9
  obtain ⟨a,ha,hw⟩ := h.wide_port
  have h1 : (ports.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h1
  have hbmem : b ∈ ports.erase a := by rw [hb]; simp
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hbmem).1
  have heq : ports = {a,b} := by
    rw [← Finset.insert_erase ha,hb]
  have h' : LockedNineCore E v C {a,b} := heq ▸ h
  exact ⟨C,ports,h.center_mem,h.block_subset_residual E Z hiso v C ports hvZ,
    heq.symm ▸ h'.regularize_pair E hs Z hz hD hiso hZ v hvZ C a b hab hw⟩

end RegularBlock

#print axioms degree_nine_regular_block
#print axioms complete_four_core_two_ports_degree_ge_nine
#print axioms RegularCorePort.core_characterized
#print axioms LockedNineCore.weak_wide_port_impossible_pair
#print axioms LockedNineCore.weak_port_exterior_low
#print axioms LockedNineCore.weak_port_core_exact
#print axioms LockedNineCore.weak_port_spoke_or_extra
#print axioms crossing_local_defect_seventeen
#print axioms other_high_isolated_of_crossing
#print axioms degree_ten_isolated_defect24
#print axioms high_component_24
#print axioms residual_isolated_24
#print axioms deficit_eight_residual_twelve
#print axioms narrow_triangle_mem
#print axioms wide_link_six_seven
#print axioms degree_nine_four_neighbor_narrow_residual
#print axioms degree_nine_locked_core_residual
#print axioms LockedNineCore.strong_wide_port
#print axioms LockedNineCore.narrow_port_inside
#print axioms LockedNineCore.narrow_port_complete

end CampaignII.Berge
