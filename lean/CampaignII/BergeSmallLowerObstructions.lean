import CampaignII.BergeDeficitSevenProfile
import CampaignII.BergeArbitraryOrderReduction

/-! Literal small-order lower obstructions. Partition edges by the number
of vertices outside the degree-at-most-four clique. -/
namespace CampaignII.Berge
open Finset Padding
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

def activeVertices (E : Hypergraph V) : Finset V := univ \ lowVertices E

def activeInc (E : Hypergraph V) (e : Finset V) : ℕ :=
  (e.filter (fun v => v ∈ activeVertices E)).card

def mixedEdgesLow (E : Hypergraph V) : Hypergraph V :=
  E.filter (fun e => 0 < activeInc E e ∧ activeInc E e < 3)

def oneActiveEdges (E : Hypergraph V) : Hypergraph V :=
  E.filter (fun e => activeInc E e = 1)

private theorem active_card (E : Hypergraph V) :
    (activeVertices E).card + (lowVertices E).card = Fintype.card V := by
  simpa [activeVertices] using Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (lowVertices E))

private theorem active_degree (E : Hypergraph V) (v : V) (hv : v ∈ activeVertices E) :
    5 ≤ degree E v := by
  have h := (Finset.mem_sdiff.mp hv).2
  by_contra hn
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)

private theorem low_degree (E : Hypergraph V) (v : V) (hv : v ∈ lowVertices E) :
    degree E v ≤ 4 := (Finset.mem_filter.mp hv).2

private theorem low_not_active (E : Hypergraph V) (v : V) (hv : v ∈ lowVertices E) :
    v ∉ activeVertices E := fun h => (Finset.mem_sdiff.mp h).2 hv

private theorem mem_active_or_low (E : Hypergraph V) (v : V) :
    v ∈ activeVertices E ∨ v ∈ lowVertices E := by
  classical
  by_cases h : v ∈ lowVertices E
  · exact Or.inr h
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)

private theorem active_sum (E : Hypergraph V) (F : Hypergraph V) :
    (∑ v ∈ activeVertices E, degree F v) = ∑ e ∈ F, activeInc E e := by
  classical
  calc
    _ = ∑ v ∈ activeVertices E, ∑ e ∈ F, if v ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [degree,incident,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ v ∈ activeVertices E, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      unfold activeInc
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact and_comm

private theorem active_sum_lower (E : Hypergraph V) :
    5*(activeVertices E).card ≤ ∑ e ∈ E, activeInc E e := by
  rw [← active_sum E E]
  calc
    _ = ∑ _v ∈ activeVertices E, (5:ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun v hv => active_degree E v hv)

private theorem activeInc_le_three (E : Hypergraph V) (hu : ThreeUniform E)
    (e : Finset V) (he : e ∈ E) : activeInc E e ≤ 3 :=
  (Finset.card_filter_le _ _).trans (le_of_eq (hu e he))

private theorem activeInc_zero_iff (E : Hypergraph V) (e : Finset V) :
    activeInc E e = 0 ↔ e ⊆ lowVertices E := by
  classical
  unfold activeInc
  rw [Finset.card_eq_zero]
  constructor
  · intro h v hv
    rcases mem_active_or_low E v with ha | hl
    · have hm : v ∈ e.filter (fun v => v ∈ activeVertices E) :=
        Finset.mem_filter.mpr ⟨hv,ha⟩
      rw [h] at hm
      exact False.elim (Finset.not_mem_empty _ hm)
    · exact hl
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨he,ha⟩ := Finset.mem_filter.mp hv
    exact low_not_active E v (h he) ha

private theorem activeInc_three_iff (E : Hypergraph V) (e : Finset V) (he : e.card = 3) :
    activeInc E e = 3 ↔ e ⊆ activeVertices E := by
  constructor
  · intro h
    have heq : e.filter (fun v => v ∈ activeVertices E) = e :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        change e.card ≤ activeInc E e
        omega)
    intro v hv
    have hmem : v ∈ e.filter (fun v => v ∈ activeVertices E) := heq.symm ▸ hv
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    unfold activeInc
    rw [Finset.filter_true_of_mem (fun v hv => h hv),he]

private theorem low_internal_edges (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    E.filter (fun e => activeInc E e = 0) = (lowVertices E).powersetCard 3 := by
  ext e
  rw [Finset.mem_filter,Finset.mem_powersetCard,activeInc_zero_iff]
  constructor
  · rintro ⟨he,hsub⟩
    exact ⟨hsub,hs.1 e he⟩
  · rintro ⟨hsub,hc⟩
    exact ⟨low_complete E hs (Finset.mem_powersetCard.mpr ⟨hsub,hc⟩),hsub⟩

private theorem active_internal_card (E : Hypergraph V) (hu : ThreeUniform E) :
    (E.filter (fun e => activeInc E e = 3)).card ≤ (activeVertices E).card.choose 3 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hc⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨(activeInc_three_iff E e (hu e he)).mp hc,hu e he⟩

/-- Two exact upper budgets for mixed edges and one-active edges. -/
theorem small_mixed_edge_budgets (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    5*(activeVertices E).card + 3*(lowVertices E).card.choose 3 + (mixedEdgesLow E).card ≤
        3*E.card ∧
    5*(activeVertices E).card + 2*(lowVertices E).card.choose 3 + (oneActiveEdges E).card ≤
        2*E.card + (activeVertices E).card.choose 3 := by
  classical
  have hl := active_sum_lower E
  have hI : (E.filter (fun e => activeInc E e = 0)).card = (lowVertices E).card.choose 3 := by
    rw [low_internal_edges E hs,Finset.card_powersetCard]
  have hJ := active_internal_card E hs.1
  have hb1 : (∑ e ∈ E, (activeInc E e + (if activeInc E e = 0 then 3 else 0) +
        (if 0 < activeInc E e ∧ activeInc E e < 3 then 1 else 0))) ≤ 3*E.card := by
    calc
      _ ≤ ∑ _e ∈ E, (3:ℕ) := by
        apply Finset.sum_le_sum
        intro e he
        have h := activeInc_le_three E hs.1 e he
        split <;> split <;> omega
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter] at hb1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hb1
  change (∑ e ∈ E, activeInc E e) +
    (E.filter (fun e => activeInc E e = 0)).card*3 + (mixedEdgesLow E).card ≤
      3*E.card at hb1
  rw [hI] at hb1
  have hb2 : (∑ e ∈ E, (activeInc E e + (if activeInc E e = 0 then 2 else 0) +
        (if activeInc E e = 1 then 1 else 0))) ≤
      ∑ e ∈ E, (2 + (if activeInc E e = 3 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro e he
    have h := activeInc_le_three E hs.1 e he
    split <;> split <;> split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib (f := fun _ => 2),
    ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter] at hb2
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hb2
  change (∑ e ∈ E, activeInc E e) + (E.filter (fun e => activeInc E e = 0)).card*2 +
      (oneActiveEdges E).card ≤ E.card*2 + (E.filter (fun e => activeInc E e = 3)).card at hb2
  rw [hI] at hb2
  omega

/-- If there are two low vertices and at most five active vertices,
every active vertex has a low shadow neighbor. -/
theorem active_has_low_shadow (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (ha : 2 ≤ (lowVertices E).card) (hb : (activeVertices E).card ≤ 5)
    (v : V) (hv : v ∈ activeVertices E) :
    ∃ u ∈ lowVertices E, u ∈ shadowNeighbors E v := by
  classical
  by_contra hn
  push_neg at hn
  have hsub : shadowNeighbors E v ⊆ (activeVertices E).erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨fun h => not_mem_own_shadow E v (h ▸ hu),?_⟩
    exact (mem_active_or_low E u).resolve_right (fun hl => hn u hl hu)
  have hN := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at hN
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < (lowVertices E).card by omega)
  have hvx : v ≠ x := fun h => low_not_active E x hx (h ▸ hv)
  have hvy : v ≠ y := fun h => low_not_active E y hy (h ▸ hv)
  let e : Finset V := {v,x,y}
  have hc : e.card = 3 := Finset.card_eq_three.mpr ⟨v,x,y,hvx,hvy,hxy,rfl⟩
  have hm : e ∉ E := by
    intro he
    exact hn x hx (shadow_of_edge E e he v x (by simp [e]) (by simp [e]) (Ne.symm hvx))
  obtain ⟨w,hw⟩ := hs.2.2 e hc hm
  have hnew : ∃ i, w.edge i = e := by
    by_contra h
    apply hs.2.1
    refine ⟨w,hw.1,hw.2.1,?_⟩
    intro i
    obtain ⟨hne,he,hc,hl⟩ := hw.2.2 i
    exact ⟨hne,(Finset.mem_insert.mp he).resolve_left (fun hh => h ⟨i,hh⟩),hc,hl⟩
  obtain ⟨i,hi⟩ := hnew
  have hcenter : w.center ∈ e := hi ▸ (hw.2.2 i).2.2.1
  have hdeg := star_center_degree (insert e E) w hw
  have hinc := degree_insert_le E e w.center
  simp only [e,Finset.mem_insert,Finset.mem_singleton] at hcenter
  have hcv : w.center = v := by
    rcases hcenter with h | h | h
    · exact h
    · have := low_degree E x hx; rw [h] at hdeg hinc; omega
    · have := low_degree E y hy; rw [h] at hdeg hinc; omega
  have hfull : FullRankAt E v := by
    let f : Fin 5 → Fin 6 := i.succAbove
    refine ⟨⟨fun j => w.leaf (f j),fun j => w.edge (f j)⟩,?_,?_,?_⟩
    · intro j k h
      exact Fin.succAbove_right_injective (hw.1 _ _ h)
    · intro j k h
      exact Fin.succAbove_right_injective (hw.2.1 _ _ h)
    · intro j
      obtain ⟨hne,he,hc,hl⟩ := hw.2.2 (f j)
      rw [hcv] at hne hc
      refine ⟨hne,(Finset.mem_insert.mp he).resolve_left ?_,hc,hl⟩
      intro hh
      exact Fin.succAbove_ne i j (hw.2.1 _ _ (hh.trans hi.symm))
  have hfive := fullRankAt_shadow_ge_five E v hfull
  omega

/-- The mixed edges cover every active vertex under the preceding hypotheses. -/
theorem active_card_le_two_mixed (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (ha : 2 ≤ (lowVertices E).card) (hb : (activeVertices E).card ≤ 5) :
    (activeVertices E).card ≤ 2*(mixedEdgesLow E).card := by
  classical
  have hcover : activeVertices E ⊆ (mixedEdgesLow E).biUnion
      (fun e => e.filter (fun v => v ∈ activeVertices E)) := by
    intro v hv
    obtain ⟨u,hu,hN⟩ := active_has_low_shadow E hs ha hb v hv
    obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hN
    have hpos : 0 < activeInc E e := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hve,hv⟩⟩
    have hlt : activeInc E e < 3 := by
      have hle := activeInc_le_three E hs.1 e he
      by_contra hh
      have hsub := (activeInc_three_iff E e (hs.1 e he)).mp (by omega)
      exact low_not_active E u hu (hsub hue)
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hpos,hlt⟩,
      Finset.mem_filter.mpr ⟨hve,hv⟩⟩
  calc
    _ ≤ ((mixedEdgesLow E).biUnion
        (fun e => e.filter (fun v => v ∈ activeVertices E))).card := Finset.card_le_card hcover
    _ ≤ ∑ e ∈ mixedEdgesLow E, activeInc E e := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ mixedEdgesLow E, (2:ℕ) := Finset.sum_le_sum (fun e he => by
      have h := (Finset.mem_filter.mp he).2.2; omega)
    _ = _ := by simp [Nat.mul_comm]

theorem no_mixed_active_isolated (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hm : (mixedEdgesLow E).card = 0) : IsolatedSet E (activeVertices E) := by
  intro v hv e he u hue
  obtain ⟨he,hve⟩ := Finset.mem_filter.mp he
  have hp : 0 < activeInc E e := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hve,hv⟩⟩
  have hlt := activeInc_le_three E hs.1 e he
  have h3 : activeInc E e = 3 := by
    by_contra hn
    have hmem : e ∈ mixedEdgesLow E := Finset.mem_filter.mpr ⟨he,hp,by omega⟩
    rw [Finset.card_eq_zero.mp hm] at hmem
    exact Finset.not_mem_empty _ hmem
  exact (activeInc_three_iff E e (hs.1 e he)).mp h3 hue

theorem no_mixed_six_active_twenty (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hm : (mixedEdgesLow E).card = 0) (hb : (activeVertices E).card = 6) :
    20 ≤ E.card := by
  have h := Finset.card_le_card (isolated_six_complete E hs (activeVertices E)
    (by omega) (no_mixed_active_isolated E hs hm))
  rw [Finset.card_powersetCard,hb] at h
  norm_num [Nat.choose] at h
  exact h

theorem small_exclude_seven_eight (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 7) : E.card ≠ 8 := by
  intro hm
  have hl := low_card_le_four E hs
  have hc := active_card E
  have ⟨h1,h2⟩ := small_mixed_edge_budgets E hs
  have hcases : (lowVertices E).card = 0 ∨ (lowVertices E).card = 1 ∨
      (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨ (lowVertices E).card = 4 := by omega
  have hb : (activeVertices E).card = 4 ∧ (lowVertices E).card = 3 := by
    rcases hcases with h | h | h | h | h <;>
      rw [h] at h1 hc <;> norm_num [Nat.choose] at h1 <;> omega
  rw [hb.1,hb.2] at h2
  norm_num [Nat.choose] at h2
  omega

theorem small_exclude_eight_ten (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 8) : E.card ≠ 10 := by
  intro hm
  have hl := low_card_le_four E hs
  have hc := active_card E
  have ⟨h1,_⟩ := small_mixed_edge_budgets E hs
  have hcases : (lowVertices E).card = 0 ∨ (lowVertices E).card = 1 ∨
      (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨ (lowVertices E).card = 4 := by omega
  have h23 : (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 := by
    rcases hcases with h | h | h | h | h <;>
      rw [h] at h1 hc <;> norm_num [Nat.choose] at h1 <;> omega
  rcases h23 with h | h
  · rw [h] at h1
    norm_num [Nat.choose] at h1
    have := no_mixed_six_active_twenty E hs (by omega) (by omega)
    omega
  · rw [h] at h1
    norm_num [Nat.choose] at h1
    have := active_card_le_two_mixed E hs (by omega) (by omega)
    omega

theorem small_exclude_nine_eleven (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 9) : E.card ≠ 11 := by
  intro hm
  have hl := low_card_le_four E hs
  have hc := active_card E
  have ⟨h1,_⟩ := small_mixed_edge_budgets E hs
  have hcases : (lowVertices E).card = 0 ∨ (lowVertices E).card = 1 ∨
      (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨ (lowVertices E).card = 4 := by omega
  have h3 : (lowVertices E).card = 3 := by
    rcases hcases with h | h | h | h | h <;>
      rw [h] at h1 hc <;> norm_num [Nat.choose] at h1 <;> omega
  rw [h3] at h1
  norm_num [Nat.choose] at h1
  have := no_mixed_six_active_twenty E hs (by omega) (by omega)
  omega

private theorem low_not_full (E : Hypergraph V) (v : V) (hv : v ∈ lowVertices E) :
    ¬ FullRankAt E v := by
  rintro ⟨w,hw⟩
  have hc := Finset.card_le_card_of_injOn w.edge
    (s := (Finset.univ : Finset (Fin 5))) (t := incident E v)
    (fun i _ => Finset.mem_filter.mpr ⟨(hw.2.2 i).2.1,(hw.2.2 i).2.2.1⟩)
    (fun i _ j _ h => hw.2.1 h)
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  change 5 ≤ degree E v at hc
  have hl := low_degree E v hv
  omega

private theorem two_low_triple_missing (E : Hypergraph V)
    (hzero : (oneActiveEdges E).card = 0)
    (v x y : V) (hv : v ∈ activeVertices E)
    (hx : x ∈ lowVertices E) (hy : y ∈ lowVertices E) :
    ({v,x,y} : Finset V) ∉ E := by
  classical
  intro he
  have heq : ({v,x,y} : Finset V).filter (fun u => u ∈ activeVertices E) = {v} := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,hu⟩
      rcases h with h | h | h
      · exact h
      · exact False.elim (low_not_active E x hx (h ▸ hu))
      · exact False.elim (low_not_active E y hy (h ▸ hu))
    · intro h
      subst u
      exact ⟨Or.inl rfl,hv⟩
  have hinc : activeInc E {v,x,y} = 1 := by
    unfold activeInc
    rw [heq]
    simp
  have hm : ({v,x,y} : Finset V) ∈ oneActiveEdges E :=
    Finset.mem_filter.mpr ⟨he,hinc⟩
  rw [Finset.card_eq_zero.mp hzero] at hm
  exact Finset.not_mem_empty _ hm

private theorem active_full_of_no_one_active (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (ha : 2 ≤ (lowVertices E).card)
    (hzero : (oneActiveEdges E).card = 0)
    (v : V) (hv : v ∈ activeVertices E) : FullRankAt E v := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < (lowVertices E).card by omega)
  have hvx : v ≠ x := fun h => low_not_active E x hx (h ▸ hv)
  have hvy : v ≠ y := fun h => low_not_active E y hy (h ▸ hv)
  let e : Finset V := {v,x,y}
  have he : e.card = 3 := Finset.card_eq_three.mpr ⟨v,x,y,hvx,hvy,hxy,rfl⟩
  have hm : e ∉ E := two_low_triple_missing E hzero v x y hv hx hy
  obtain ⟨z,hz,hf⟩ := insertion_has_full_center E e hs.2.1 (hs.2.2 e he hm)
  simp only [e,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h | h | h
  · rwa [h] at hf
  · rw [h] at hf
    exact False.elim (low_not_full E x hx hf)
  · rw [h] at hf
    exact False.elim (low_not_full E y hy hf)

/-- With no one-active edges, an active vertex seeing two low neighbors
cannot have only five shadow neighbors: their missing triple has no
possible new six-star center. -/
private theorem active_two_low_wide (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hzero : (oneActiveEdges E).card = 0)
    (v x y : V) (hv : v ∈ activeVertices E)
    (hx : x ∈ lowVertices E) (hy : y ∈ lowVertices E) (hxy : x ≠ y)
    (hxN : x ∈ shadowNeighbors E v) (hyN : y ∈ shadowNeighbors E v) :
    6 ≤ (shadowNeighbors E v).card := by
  classical
  have hvx : v ≠ x := fun h => low_not_active E x hx (h ▸ hv)
  have hvy : v ≠ y := fun h => low_not_active E y hy (h ▸ hv)
  let e : Finset V := {v,x,y}
  have he : e.card = 3 := Finset.card_eq_three.mpr ⟨v,x,y,hvx,hvy,hxy,rfl⟩
  have hm : e ∉ E := two_low_triple_missing E hzero v x y hv hx hy
  obtain ⟨w,hw⟩ := hs.2.2 e he hm
  have hnew : ∃ i, w.edge i = e := by
    by_contra h
    apply hs.2.1
    refine ⟨w,hw.1,hw.2.1,?_⟩
    intro i
    obtain ⟨hne,he,hc,hl⟩ := hw.2.2 i
    exact ⟨hne,(Finset.mem_insert.mp he).resolve_left (fun hh => h ⟨i,hh⟩),hc,hl⟩
  obtain ⟨i,hi⟩ := hnew
  have hcenter : w.center ∈ e := hi ▸ (hw.2.2 i).2.2.1
  have hdeg := star_center_degree (insert e E) w hw
  have hinc := degree_insert_le E e w.center
  simp only [e,Finset.mem_insert,Finset.mem_singleton] at hcenter
  have hcv : w.center = v := by
    rcases hcenter with h | h | h
    · exact h
    · have := low_degree E x hx; rw [h] at hdeg hinc; omega
    · have := low_degree E y hy; rw [h] at hdeg hinc; omega
  have hleaf (j : Fin 6) : w.leaf j ∈ shadowNeighbors E v := by
    obtain ⟨hne,hmem,hc,hl⟩ := hw.2.2 j
    rw [hcv] at hne hc
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h] at hl
      simp only [e,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with h | h | h
      · exact False.elim (hne h)
      · exact h ▸ hxN
      · exact h ▸ hyN
    · exact shadow_of_edge E (w.edge j) h v (w.leaf j) hc hl hne
  have hc := Finset.card_le_card_of_injOn w.leaf
    (s := (Finset.univ : Finset (Fin 6))) (t := shadowNeighbors E v)
    (fun j _ => hleaf j) (fun j _ k _ h => hw.1 _ _ h)
  simpa using hc

private theorem mixed_low_filter_le_one (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hzero : (oneActiveEdges E).card = 0) (e : Finset V) (he : e ∈ mixedEdgesLow E) :
    (e.filter (fun u => u ∈ lowVertices E)).card ≤ 1 := by
  classical
  obtain ⟨heE,hpos,hlt⟩ := Finset.mem_filter.mp he
  have hnot : activeInc E e ≠ 1 := by
    intro h
    have hm : e ∈ oneActiveEdges E := Finset.mem_filter.mpr ⟨heE,h⟩
    rw [Finset.card_eq_zero.mp hzero] at hm
    exact Finset.not_mem_empty _ hm
  have htwo : activeInc E e = 2 := by omega
  have heq : e.filter (fun u => u ∉ activeVertices E) =
      e.filter (fun u => u ∈ lowVertices E) := by
    ext u
    simp [activeVertices]
  have hcard := Finset.filter_card_add_filter_neg_card_eq_card
    (s := e) (fun u => u ∈ activeVertices E)
  rw [heq,hs.1 e heE] at hcard
  change activeInc E e + (e.filter (fun u => u ∈ lowVertices E)).card = 3 at hcard
  omega

private theorem low_shadow_card_le_mixed_degree (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hzero : (oneActiveEdges E).card = 0)
    (v : V) (hv : v ∈ activeVertices E) :
    ((shadowNeighbors E v).filter (fun u => u ∈ lowVertices E)).card ≤
      degree (mixedEdgesLow E) v := by
  classical
  let K := (shadowNeighbors E v).filter (fun u => u ∈ lowVertices E)
  have hsub : K ⊆ (incident (mixedEdgesLow E) v).biUnion
      (fun e => e.filter (fun u => u ∈ lowVertices E)) := by
    intro u hu
    obtain ⟨huN,huL⟩ := Finset.mem_filter.mp hu
    obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp huN
    have hp : 0 < activeInc E e := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hve,hv⟩⟩
    have hlt : activeInc E e < 3 := by
      have hle := activeInc_le_three E hs.1 e he
      by_contra hh
      exact low_not_active E u huL
        ((activeInc_three_iff E e (hs.1 e he)).mp (by omega) hue)
    exact Finset.mem_biUnion.mpr ⟨e,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hp,hlt⟩,hve⟩,
      Finset.mem_filter.mpr ⟨hue,huL⟩⟩
  calc
    K.card ≤ ((incident (mixedEdgesLow E) v).biUnion
      (fun e => e.filter (fun u => u ∈ lowVertices E))).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ incident (mixedEdgesLow E) v,
        (e.filter (fun u => u ∈ lowVertices E)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ incident (mixedEdgesLow E) v, (1:ℕ) :=
      Finset.sum_le_sum (fun e he => mixed_low_filter_le_one E hs hzero e (Finset.mem_filter.mp he).1)
    _ = _ := by simp [degree]

/-- In a four-active-vertex configuration with at least two lows and no
one-active edge, each active vertex needs at least three mixed edges. -/
theorem four_active_mixed_degree_ge_three (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (ha : 2 ≤ (lowVertices E).card) (hb : (activeVertices E).card ≤ 4)
    (hzero : (oneActiveEdges E).card = 0)
    (v : V) (hv : v ∈ activeVertices E) : 3 ≤ degree (mixedEdgesLow E) v := by
  classical
  let K := (shadowNeighbors E v).filter (fun u => u ∈ lowVertices E)
  have hK := low_shadow_card_le_mixed_degree E hs hzero v hv
  change K.card ≤ _ at hK
  have hsub : shadowNeighbors E v ⊆ (activeVertices E).erase v ∪ K := by
    intro u hu
    rcases mem_active_or_low E u with hA | hL
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h => not_mem_own_shadow E v (h ▸ hu),hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,hL⟩)
  have hN := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hv] at hN
  have hfive := fullRankAt_shadow_ge_five E v (active_full_of_no_one_active E hs ha hzero v hv)
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < K.card by omega)
  have hw := active_two_low_wide E hs hzero v x y hv
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  omega

theorem small_exclude_seven_nine (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 7) : E.card ≠ 9 := by
  intro hm
  have hl := low_card_le_four E hs
  have hc := active_card E
  have ⟨h1,h2⟩ := small_mixed_edge_budgets E hs
  have hcases : (lowVertices E).card = 0 ∨ (lowVertices E).card = 1 ∨
      (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨ (lowVertices E).card = 4 := by omega
  have h234 : (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨
      (lowVertices E).card = 4 := by
    rcases hcases with h | h | h | h | h <;>
      rw [h] at h1 hc <;> norm_num [Nat.choose] at h1 <;> omega
  rcases h234 with h | h | h
  · rw [h] at h1
    norm_num [Nat.choose] at h1
    have := active_card_le_two_mixed E hs (by omega) (by omega)
    omega
  · have hb : (activeVertices E).card = 4 := by omega
    rw [h] at h1 h2
    rw [hb] at h1 h2
    norm_num [Nat.choose] at h1 h2
    have hzero : (oneActiveEdges E).card = 0 := by omega
    have hsum : 3*(activeVertices E).card ≤ ∑ v ∈ activeVertices E, degree (mixedEdgesLow E) v := by
      calc
        _ = ∑ _v ∈ activeVertices E, (3:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun v hv =>
          four_active_mixed_degree_ge_three E hs (by omega) (by omega) hzero v hv)
    rw [active_sum E (mixedEdgesLow E)] at hsum
    have hup : (∑ e ∈ mixedEdgesLow E, activeInc E e) ≤ 2*(mixedEdgesLow E).card := by
      calc
        _ ≤ ∑ _e ∈ mixedEdgesLow E, (2:ℕ) := Finset.sum_le_sum (fun e he => by
          have := (Finset.mem_filter.mp he).2.2; omega)
        _ = _ := by simp [Nat.mul_comm]
    omega
  · have hb : (activeVertices E).card = 3 := by omega
    rw [h,hb] at h2
    norm_num [Nat.choose] at h2
    omega

/-- The sharp lower bound at the three smallest nontrivial orders. -/
theorem small_lower_seven_to_nine (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (Fintype.card V = 7 → 10 ≤ E.card) ∧
    (Fintype.card V = 8 → 11 ≤ E.card) ∧
    (Fintype.card V = 9 → 12 ≤ E.card) := by
  refine ⟨?_,?_,?_⟩
  · intro hn
    have h := arbitrary_order_lower E hs (by omega)
    rw [hn] at h
    norm_num at h
    have h8 := small_exclude_seven_eight E hs hn
    have h9 := small_exclude_seven_nine E hs hn
    omega
  · intro hn
    have h := arbitrary_order_lower E hs (by omega)
    rw [hn] at h
    norm_num at h
    have h10 := small_exclude_eight_ten E hs hn
    omega
  · intro hn
    have h := arbitrary_order_lower E hs (by omega)
    rw [hn] at h
    norm_num at h
    have h11 := small_exclude_nine_eleven E hs hn
    omega

#print axioms small_mixed_edge_budgets
#print axioms active_has_low_shadow
#print axioms active_card_le_two_mixed
#print axioms no_mixed_active_isolated
#print axioms no_mixed_six_active_twenty
#print axioms small_exclude_seven_eight
#print axioms small_exclude_eight_ten
#print axioms small_exclude_nine_eleven
#print axioms four_active_mixed_degree_ge_three
#print axioms small_exclude_seven_nine
#print axioms small_lower_seven_to_nine

end CampaignII.Berge
