import CampaignII.BergeIncidenceCover

/-! The crossing-neighbor lemma behind the small-deficit exclusions.
The argument uses incidence covers, not a graph-matching abstraction. -/

namespace CampaignII.Berge
open Finset
variable {V : Type*} [DecidableEq V]

/-- Four spokes through a fixed pair, plus a crossing edge, force degree at
most five at the crossing center. -/
theorem crossing_spokes_degree_le_five (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (a v : V) (K : Finset V) (hav : a ≠ v)
    (haK : a ∉ K) (hvK : v ∉ K) (hK : K.card = 4)
    (hspoke : ∀ b ∈ K, ({a,v,b} : Finset V) ∈ E)
    (e : Finset V) (he : e ∈ E) (hae : a ∈ e)
    (u : V) (hue : u ∈ e) (huP : u ∉ insert a (insert v K)) :
    degree E a ≤ 5 := by
  classical
  let P : Finset V := insert a (insert v K)
  have huK : u ∉ K := by simpa [P, Finset.mem_insert] using
    (show u ∉ K from fun hk => huP (by simp [hk]))
  have hua : u ≠ a := fun h => huP (by simp [h])
  have huv : u ≠ v := fun h => huP (by simp [h])
  have heI : e ∈ incident E a := Finset.mem_filter.mpr ⟨he,hae⟩
  obtain ⟨S,T,hc⟩ := incidence_cover_exists E a hf
  have hcost := hc.2.2.1
  let f : V → Finset V := fun b => {a,v,b}
  have hfI (b : V) (hb : b ∈ K) : f b ∈ incident E a :=
    Finset.mem_filter.mpr ⟨hspoke b hb, by simp [f]⟩
  have hfP (b : V) (hb : b ∈ K) : f b ⊆ P := by
    intro z hz
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [P,hb]
  have hfinj : Set.InjOn f (↑K : Set V) := by
    intro b hb c hc' h
    have hm : b ∈ f c := by rw [← h]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hba | hbv | hbc
    · exact False.elim (haK (hba ▸ hb))
    · exact False.elim (hvK (hbv ▸ hb))
    · exact hbc
  have hne (b : V) (hb : b ∈ K) : f b ≠ e :=
    fun h => huP (hfP b hb (h.symm ▸ hue))
  let A := S ∩ K
  let B := T.filter (fun g => g ⊆ P)
  have hpair : K.card ≤ A.card + B.card := by
    let F : V → V ⊕ Finset V := fun b =>
      if b ∈ S then Sum.inl b else Sum.inr (f b)
    have hmem : ∀ b ∈ K, F b ∈ A.disjSum B := by
      intro b hb
      by_cases hs : b ∈ S
      · simp [F,hs,A,hb]
      · have hbT : f b ∈ T := by
          by_contra hn
          have hbmem : b ∈ (f b).erase a := by
            apply Finset.mem_erase.mpr
            exact ⟨fun h => haK (h ▸ hb), by simp [f]⟩
          exact hs (hc.2.2.2 (f b) (hfI b hb) hn hbmem)
        simp [F,hs,B,hbT,hfP b hb]
    have hi : Set.InjOn F (↑K : Set V) := by
      intro b hb c hc' h
      by_cases hs : b ∈ S <;> by_cases ht : c ∈ S
      · simpa [F,hs,ht] using h
      · simp [F,hs,ht] at h
      · simp [F,hs,ht] at h
      · exact hfinj hb hc' (by simpa [F,hs,ht] using h)
    have h := Finset.card_le_card_of_injOn F hmem hi
    simpa only [Finset.card_disjSum] using h
  have hAS : A ⊆ S := Finset.inter_subset_left
  have hBT : B ⊆ T := Finset.filter_subset _ _
  have hAle := Finset.card_le_card hAS
  have hBle := Finset.card_le_card hBT
  have hvnot : v ∉ S := by
    intro hvS
    have hvA : v ∉ A := fun hv => hvK (Finset.mem_inter.mp hv).2
    have hvcount : A.card+1 ≤ S.card := by
      rw [← Finset.card_insert_of_not_mem hvA]
      exact Finset.card_le_card (Finset.insert_subset hvS hAS)
    by_cases heT : e ∈ T
    · have heB : e ∉ B := fun hm => huP ((Finset.mem_filter.mp hm).2 hue)
      have hecount : B.card+1 ≤ T.card := by
        rw [← Finset.card_insert_of_not_mem heB]
        exact Finset.card_le_card (Finset.insert_subset heT hBT)
      omega
    · have huS : u ∈ S :=
        hc.2.2.2 e heI heT (Finset.mem_erase.mpr ⟨hua,hue⟩)
      have huA : u ∉ A := fun h => huK (Finset.mem_inter.mp h).2
      have huinsert : u ∉ insert v A := by simp [huv,huA]
      have htwo : A.card+2 ≤ S.card := by
        have hh := Finset.card_le_card (Finset.insert_subset huS
          (Finset.insert_subset hvS hAS))
        rw [Finset.card_insert_of_not_mem huinsert,
          Finset.card_insert_of_not_mem hvA] at hh
        omega
      omega
  have hspokeT : ∀ b ∈ K, f b ∈ T := by
    intro b hb
    by_cases hn : f b ∈ T
    · exact hn
    · exact False.elim (hvnot (hc.2.2.2 (f b) (hfI b hb) hn
        (Finset.mem_erase.mpr ⟨Ne.symm hav, by simp [f]⟩)))
  have hfour : (K.image f).card = 4 := by
    rw [Finset.card_image_of_injOn hfinj,hK]
  have himageT : K.image f ⊆ T := by
    intro g hg
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hg
    exact hspokeT b hb
  have hT4 := Finset.card_le_card himageT
  have heT : e ∈ T := by
    by_cases hn : e ∈ T
    · exact hn
    · have hsub := hc.2.2.2 e heI hn
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hae, hu e he] at h2
      omega
  have heNot : e ∉ K.image f := by
    intro hm
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hm
    exact hne b hb h
  have hT5 : 5 ≤ T.card := by
    have h := Finset.card_le_card (Finset.insert_subset heT himageT)
    rw [Finset.card_insert_of_not_mem heNot,hfour] at h
    omega
  have hS0 : S.card = 0 := by omega
  have hST : incident E a ⊆ T := by
    intro g hg
    by_cases hn : g ∈ T
    · exact hn
    · have h := Finset.card_le_card (hc.2.2.2 g hg hn)
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hg).2,
        hu g (Finset.mem_filter.mp hg).1,hS0] at h
      omega
  have h := Finset.card_le_card hST
  change degree E a ≤ T.card at h
  omega

/-- At a degree-ten vertex, a neighbor which crosses its closed
six-vertex neighborhood has degree at most five. -/
theorem crossing_neighbor_degree_le_five (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v a : V) (h10 : degree E v = 10) (ha : a ∈ shadowNeighbors E v)
    (e : Finset V) (he : e ∈ E) (hae : a ∈ e)
    (u : V) (hue : u ∈ e) (huout : u ∉ insert v (shadowNeighbors E v)) :
    degree E a ≤ 5 := by
  let N := shadowNeighbors E v
  let K := N.erase a
  have hnav : a ≠ v := (mem_shadowNeighbors E v a).mp ha |>.choose_spec.2.2.2
  have hvN : v ∉ N := by
    intro hm
    obtain ⟨g,_,_,_,hne⟩ := (mem_shadowNeighbors E v v).mp hm
    exact hne rfl
  have hK : K.card = 4 := by
    dsimp [K,N]
    rw [Finset.card_erase_of_mem ha, high_degree_shadow_five E hu hf v (by omega)]
  have hspoke : ∀ b ∈ K, ({a,v,b} : Finset V) ∈ E := by
    intro b hb
    have hab := (Finset.mem_erase.mp hb).1
    have hbN := (Finset.mem_erase.mp hb).2
    have hpair : ({a,b}:Finset V) ∈ N.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hbN),
        Finset.card_eq_two.mpr ⟨a,b,Ne.symm hab,rfl⟩⟩
    rw [← degree_ten_complete_link E hu hf v h10] at hpair
    obtain ⟨g,hg,h⟩ := Finset.mem_image.mp hpair
    have heq := congrArg (insert v) h
    rw [Finset.insert_erase (Finset.mem_filter.mp hg).2] at heq
    have hperm : insert v ({a,b}:Finset V) = {a,v,b} := by
      ext x; simp [or_left_comm]
    rw [← hperm, ← heq]
    exact (Finset.mem_filter.mp hg).1
  apply crossing_spokes_degree_le_five E hu hf a v K hnav
    (Finset.not_mem_erase _ _) (fun hm => hvN (Finset.mem_erase.mp hm).2)
    hK hspoke e he hae u hue
  intro hm
  apply huout
  simp only [Finset.mem_insert] at hm ⊢
  rcases hm with h | h | h
  · exact Or.inr (h ▸ ha)
  · exact Or.inl h
  · exact Or.inr (Finset.mem_erase.mp h).2

#print axioms crossing_spokes_degree_le_five
#print axioms crossing_neighbor_degree_le_five
end CampaignII.Berge
