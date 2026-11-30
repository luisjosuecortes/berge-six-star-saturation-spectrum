import CampaignII.BergeCrossing

/-! Degree-ten neighborhood isolation and the small-deficit reduction.
The proof uses literal finite hyperedge sets and incidence covers. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def closedNeighbors (E : Hypergraph V) (v : V) : Finset V :=
  insert v (shadowNeighbors E v)

theorem not_mem_own_shadow (E : Hypergraph V) (v : V) :
    v ∉ shadowNeighbors E v := by
  intro h
  obtain ⟨_,_,_,_,hn⟩ := (mem_shadowNeighbors E v v).mp h
  exact hn rfl

theorem closed_card_six (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v : V) (h10 : degree E v = 10) :
    (closedNeighbors E v).card = 6 := by
  unfold closedNeighbors
  rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),
    high_degree_shadow_five E hu hf v (by omega)]

theorem edge_subset_closed (E : Hypergraph V) (v : V)
    (e : Finset V) (he : e ∈ E) (hv : v ∈ e) :
    e ⊆ closedNeighbors E v := by
  intro u hu
  by_cases h : u = v
  · simp [closedNeighbors,h]
  · exact Finset.mem_insert.mpr (Or.inr
      ((mem_shadowNeighbors E v u).mpr ⟨e,he,hv,hu,h⟩))

theorem degree_ten_spoke (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a b : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (hb : b ∈ shadowNeighbors E v)
    (hab : a ≠ b) : ({v,a,b} : Finset V) ∈ E := by
  have hp : ({a,b} : Finset V) ∈ (shadowNeighbors E v).powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
       Finset.card_eq_two.mpr ⟨a,b,hab,rfl⟩⟩
  rw [← degree_ten_complete_link E hu hf v h10] at hp
  obtain ⟨e,he,h⟩ := Finset.mem_image.mp hp
  have heq := congrArg (insert v) h
  rw [Finset.insert_erase (Finset.mem_filter.mp he).2] at heq
  rw [← heq]
  exact (Finset.mem_filter.mp he).1

def CrossingAt (E : Hypergraph V) (P : Finset V) (a : V) : Prop :=
  ∃ e ∈ E, a ∈ e ∧ ∃ u ∈ e, u ∉ P

theorem not_crossing_iff (E : Hypergraph V) (P : Finset V) (a : V) :
    ¬ CrossingAt E P a ↔ ∀ e ∈ incident E a, e ⊆ P := by
  constructor
  · intro hn e he u hu
    by_contra h
    exact hn ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,u,hu,h⟩
  · rintro h ⟨e,he,ha,u,hu,hout⟩
    exact hout (h e (Finset.mem_filter.mpr ⟨he,ha⟩) hu)

/-- A crossing neighbor of a degree-ten vertex has exactly the four
spokes and one crossing triple as its incident family. -/
theorem crossing_exact_incident (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (e : Finset V) (he : e ∈ E)
    (hae : a ∈ e) (u : V) (hue : u ∈ e) (hout : u ∉ closedNeighbors E v) :
    incident E a = insert e ((shadowNeighbors E v).erase a |>.image
      (fun b => ({v,a,b}:Finset V))) := by
  classical
  let K := (shadowNeighbors E v).erase a
  let f : V → Finset V := fun b => {v,a,b}
  have hvN := not_mem_own_shadow E v
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem ha, high_degree_shadow_five E hu hf v (by omega)]
  have hfE (b : V) (hb : b ∈ K) : f b ∈ E :=
    degree_ten_spoke E hu hf v a b h10 ha (Finset.mem_erase.mp hb).2
      (Ne.symm (Finset.mem_erase.mp hb).1)
  have hfi : Set.InjOn f (↑K : Set V) := by
    intro b hb c hc h
    have hm : b ∈ f c := by rw [← h]; simp [f]
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hbv | hba | hbc
    · exact False.elim (hvN (hbv ▸ (Finset.mem_erase.mp hb).2))
    · exact False.elim ((Finset.mem_erase.mp hb).1 hba)
    · exact hbc
  have hn : e ∉ K.image f := by
    intro hm
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hm
    have hm' : u ∈ f b := h.symm ▸ hue
    have hsub := edge_subset_closed E v (f b) (hfE b hb) (by simp [f])
    exact hout (hsub hm')
  have hcard : (insert e (K.image f)).card = 5 := by
    rw [Finset.card_insert_of_not_mem hn, Finset.card_image_of_injOn hfi,hK]
  have hsub : insert e (K.image f) ⊆ incident E a := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hm
    · exact Finset.mem_filter.mpr ⟨he,hae⟩
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨hfE b hb,by simp [f]⟩
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard]
  exact crossing_neighbor_degree_le_five E hu hf v a h10 ha e he hae u hue hout

theorem crossing_forbids_inner_triple (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a b c : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (hb : b ∈ shadowNeighbors E v)
    (hc : c ∈ shadowNeighbors E v) (hcross : CrossingAt E (closedNeighbors E v) a) :
    ({a,b,c}:Finset V) ∉ E := by
  obtain ⟨e,he,hae,u,hue,hout⟩ := hcross
  intro hm
  have hI : ({a,b,c}:Finset V) ∈ incident E a :=
    Finset.mem_filter.mpr ⟨hm,by simp⟩
  rw [crossing_exact_incident E hu hf v a h10 ha e he hae u hue hout] at hI
  rcases Finset.mem_insert.mp hI with h | h
  · have huabc : u ∈ ({a,b,c}:Finset V) := h.symm ▸ hue
    apply hout
    simp only [Finset.mem_insert,Finset.mem_singleton] at huabc
    rcases huabc with rfl | rfl | rfl <;> simp [closedNeighbors,ha,hb,hc]
  · obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp h
    have hv : v ∈ ({a,b,c}:Finset V) := by rw [← heq]; simp
    have hna := (mem_shadowNeighbors E v a).mp ha |>.choose_spec.2.2.2
    have hnb := (mem_shadowNeighbors E v b).mp hb |>.choose_spec.2.2.2
    have hnc := (mem_shadowNeighbors E v c).mp hc |>.choose_spec.2.2.2
    simpa [Ne.symm hna,Ne.symm hnb,Ne.symm hnc] using hv

/-- A second neighbor has degree at most seven if it does not cross,
and a crossing neighbor is present. -/
theorem noncrossing_neighbor_degree_le_seven (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v a b : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (hb : b ∈ shadowNeighbors E v)
    (hab : a ≠ b) (hcross : CrossingAt E (closedNeighbors E v) a)
    (hn : ¬ CrossingAt E (closedNeighbors E v) b) :
    degree E b ≤ 7 := by
  classical
  let P := closedNeighbors E v
  let N := shadowNeighbors E v
  let Q := P.erase b
  let K := (N.erase a).erase b
  let missing := K.image (fun c => ({a,c}:Finset V))
  have hN := high_degree_shadow_five E hu hf v (by omega : 8 ≤ degree E v)
  have hP := closed_card_six E hu hf v h10
  have hbP : b ∈ P := Finset.mem_insert.mpr (Or.inr hb)
  have hQ : Q.card = 5 := by dsimp [Q]; rw [Finset.card_erase_of_mem hbP,hP]
  have hbK : b ∈ N.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hK : K.card = 3 := by
    dsimp [K,N]
    rw [Finset.card_erase_of_mem hbK,Finset.card_erase_of_mem ha,hN]
  have hmissingSub : missing ⊆ Q.powersetCard 2 := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
    have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcb := (Finset.mem_erase.mp hc).1
    have hcN := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.insert_subset (Finset.mem_erase.mpr ⟨hab,Finset.mem_insert.mpr (Or.inr ha)⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr
        ⟨hcb,Finset.mem_insert.mpr (Or.inr hcN)⟩)), ?_⟩
    exact Finset.card_eq_two.mpr ⟨a,c,Ne.symm hca,rfl⟩
  have hmissingCard : missing.card = 3 := by
    have hinj : Set.InjOn (fun c : V => ({a,c}:Finset V)) (↑K : Set V) := by
      intro c hc d hd h
      change ({a,c}:Finset V) = {a,d} at h
      have hm : c ∈ ({a,d}:Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      exact hm.resolve_left (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    dsimp [missing]
    rw [Finset.card_image_of_injOn hinj,hK]
  let L := incident E b
  have hmap : ∀ e ∈ L, e.erase b ∈ Q.powersetCard 2 \ missing := by
    intro e he
    have hbE := (Finset.mem_filter.mp he).2
    have hE := (Finset.mem_filter.mp he).1
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨hne,hze⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hne,((not_crossing_iff E P b).mp hn e he) hze⟩
    · rw [Finset.card_erase_of_mem hbE,hu e hE]
    · intro hm
      obtain ⟨c,hc,heq⟩ := Finset.mem_image.mp hm
      have hcN := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have heq' := congrArg (insert b) heq
      rw [Finset.insert_erase hbE] at heq'
      have heq'' : insert b ({a,c}:Finset V) = {a,b,c} := by ext z; simp [or_left_comm]
      rw [heq''] at heq'
      exact crossing_forbids_inner_triple E hu hf v a b c h10 ha hb hcN hcross (heq'.symm ▸ hE)
  have hinj : Set.InjOn (fun e : Finset V => e.erase b) (↑L : Set (Finset V)) := by
    intro e he f hf' h
    have heq := congrArg (insert b) h
    rw [Finset.insert_erase (Finset.mem_filter.mp he).2,
      Finset.insert_erase (Finset.mem_filter.mp hf').2] at heq
    exact heq
  have hcount := Finset.card_le_card_of_injOn (fun e : Finset V => e.erase b) hmap hinj
  rw [Finset.card_sdiff hmissingSub, Finset.card_powersetCard,hQ,hmissingCard] at hcount
  change degree E b ≤ Nat.choose 5 2 - 3 at hcount
  exact hcount.trans (by decide)

section Finite
variable [Fintype V]
def totalDefect (E : Hypergraph V) : ℕ := ∑ v : V, (10-degree E v)

theorem totalDefect_add_edges (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) : totalDefect E + 3*E.card = 10*Fintype.card V := by
  unfold totalDefect
  rw [← degree_sum_eq_three_mul E hu, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _v : V, (10:ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      have h := degree_le_ten E hu hf v
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem crossing_defect_ge_seventeen (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v)
    (hcross : CrossingAt E (closedNeighbors E v) a) : 17 ≤ totalDefect E := by
  classical
  obtain ⟨e,he,hae,u,hue,hout⟩ := hcross
  have ha5 := crossing_neighbor_degree_le_five E hu hf v a h10 ha e he hae u hue hout
  let K := (shadowNeighbors E v).erase a
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem ha,high_degree_shadow_five E hu hf v (by omega)]
  have h3 : ∀ b ∈ K, 3 ≤ 10-degree E b := by
    intro b hb
    have hbN := (Finset.mem_erase.mp hb).2
    have hab := Ne.symm (Finset.mem_erase.mp hb).1
    by_cases hc : CrossingAt E (closedNeighbors E v) b
    · obtain ⟨g,hg,hbg,z,hzg,hout'⟩ := hc
      have := crossing_neighbor_degree_le_five E hu hf v b h10 hbN g hg hbg z hzg hout'
      omega
    · have := noncrossing_neighbor_degree_le_seven E hu hf v a b h10 ha hbN hab
        ⟨e,he,hae,u,hue,hout⟩ hc
      omega
  have hsum : 12 ≤ ∑ b ∈ K, (10-degree E b) := by
    calc
      _ = ∑ _b ∈ K, (3:ℕ) := by simp [hK]
      _ ≤ _ := Finset.sum_le_sum h3
  have hsum2 : 17 ≤ ∑ b ∈ insert a K, (10-degree E b) := by
    rw [Finset.sum_insert (Finset.not_mem_erase a _)]
    change 17 ≤ (10-degree E a) + ∑ b ∈ K, (10-degree E b)
    omega
  exact hsum2.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

end Finite
#print axioms crossing_exact_incident
#print axioms noncrossing_neighbor_degree_le_seven
#print axioms crossing_defect_ge_seventeen
#print axioms totalDefect_add_edges
end CampaignII.Berge
