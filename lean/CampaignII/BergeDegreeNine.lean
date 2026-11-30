import CampaignII.BergeSmallDeficits

/-! A degree-nine vertex in a saturated hypergraph must see a low-degree
neighbor. This is the local shadow obstruction behind the next deficits. -/

namespace CampaignII.Berge
open Finset
variable {V : Type*} [DecidableEq V]

theorem shadow_symmetric (E : Hypergraph V) (a b : V) :
    b ∈ shadowNeighbors E a ↔ a ∈ shadowNeighbors E b := by
  rw [mem_shadowNeighbors,mem_shadowNeighbors]
  constructor <;> rintro ⟨e,he,ha,hb,hne⟩
  · exact ⟨e,he,hb,ha,Ne.symm hne⟩
  · exact ⟨e,he,hb,ha,Ne.symm hne⟩

theorem shadow_of_edge (E : Hypergraph V) (e : Finset V) (he : e ∈ E)
    (a b : V) (ha : a ∈ e) (hb : b ∈ e) (hne : b ≠ a) :
    b ∈ shadowNeighbors E a :=
  (mem_shadowNeighbors E a b).mpr ⟨e,he,ha,hb,hne⟩

/-- Every nonadjacent pair in the closed neighborhood of a degree-nine
vertex must be the one pair absent from its link. -/
theorem degree_nine_missing_pair (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E) (v : V)
    (h9 : degree E v = 9) :
    ∃ p : Finset V, p.card = 2 ∧ p ⊆ closedNeighbors E v ∧
      ∀ a ∈ closedNeighbors E v, ∀ b ∈ closedNeighbors E v,
      a ≠ b → b ∉ shadowNeighbors E a → ({a,b}:Finset V) = p := by
  classical
  let N := shadowNeighbors E v
  let L := (incident E v).image (fun e => e.erase v)
  let M := N.powersetCard 2 \ L
  have hN : N.card = 5 := high_degree_shadow_five E hu hf v (by omega)
  have hsub : L ⊆ N.powersetCard 2 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr
      ⟨fun u hu' => Finset.mem_biUnion.mpr ⟨e,he,hu'⟩, by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
        hu e (Finset.mem_filter.mp he).1]⟩
  have hL : L.card = 9 := by
    have hinj : Set.InjOn (fun e : Finset V => e.erase v) ↑(incident E v) := by
      intro e he f hf' h
      have hh := congrArg (insert v) h
      rw [Finset.insert_erase (Finset.mem_filter.mp he).2,
        Finset.insert_erase (Finset.mem_filter.mp hf').2] at hh
      exact hh
    dsimp [L]
    rw [Finset.card_image_of_injOn hinj]
    exact h9
  have hM : M.card = 1 := by
    dsimp [M]
    rw [Finset.card_sdiff hsub,Finset.card_powersetCard,hN,hL]
    decide
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hM
  have hpM : p ∈ M := by rw [hp]; simp
  have hpN := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hpM).1
  refine ⟨p,hpN.2, hpN.1.trans (Finset.subset_insert _ _),?_⟩
  intro a ha b hb hab hn
  have haN : a ∈ N := by
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      rcases Finset.mem_insert.mp hb with h | h
      · exact False.elim (hab h.symm)
      · exact False.elim (hn h)
    · exact h
  have hbN : b ∈ N := by
    rcases Finset.mem_insert.mp hb with h | h
    · subst b
      exact False.elim (hn ((shadow_symmetric E v a).mp haN))
    · exact h
  have hab2 : ({a,b}:Finset V) ∈ N.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset haN
      (Finset.singleton_subset_iff.mpr hbN),Finset.card_eq_two.mpr ⟨a,b,hab,rfl⟩⟩
  have hnot : ({a,b}:Finset V) ∉ L := by
    intro h
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
    have haE : a ∈ e.erase v := by rw [heq]; simp
    have hbE : b ∈ e.erase v := by rw [heq]; simp
    exact hn (shadow_of_edge E e (Finset.mem_filter.mp he).1 a b
      (Finset.mem_erase.mp haE).2 (Finset.mem_erase.mp hbE).2 (Ne.symm hab))
  have hm : ({a,b}:Finset V) ∈ M := Finset.mem_sdiff.mpr ⟨hab2,hnot⟩
  rw [hp] at hm
  exact Finset.mem_singleton.mp hm

/-- A degree-nine vertex cannot have all five neighbors of degree at least
eight in a saturated hypergraph. -/
theorem degree_nine_has_low_neighbor (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (h9 : degree E v = 9) :
    ∃ u ∈ shadowNeighbors E v, degree E u ≤ 7 := by
  classical
  by_contra hn
  let P := closedNeighbors E v
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),
      high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
  have hhigh (a : V) (ha : a ∈ P) : 8 ≤ degree E a := by
    rcases Finset.mem_insert.mp ha with h | h
    · subst a; omega
    · by_contra hn'
      exact hn ⟨a,h,by omega⟩
  have hshadow (a : V) (ha : a ∈ P) : (shadowNeighbors E a).card = 5 :=
    high_degree_shadow_five E hs.1 hs.2.1 a (hhigh a ha)
  obtain ⟨p,hp2,hpP,huniq⟩ := degree_nine_missing_pair E hs.1 hs.2.1 v h9
  have hmissing (a : V) (ha : a ∈ P) (u : V)
      (hu : u ∈ shadowNeighbors E a) (huP : u ∉ P) :
      ∃ b ∈ P.erase a, b ∉ shadowNeighbors E a := by
    by_contra hnone
    push_neg at hnone
    have hsub : P.erase a ⊆ shadowNeighbors E a := hnone
    have hun : u ∉ P.erase a := fun h => huP (Finset.mem_erase.mp h).2
    have h := Finset.card_le_card (Finset.insert_subset hu hsub)
    rw [Finset.card_insert_of_not_mem hun,Finset.card_erase_of_mem ha,hP,hshadow a ha] at h
    omega
  have hiso : IsolatedSet E P := by
    intro a ha e he u hue
    by_contra huP
    have haE := (Finset.mem_filter.mp he).2
    have heE := (Finset.mem_filter.mp he).1
    have hua : u ≠ a := fun h => huP (h ▸ ha)
    have hu := shadow_of_edge E e heE a u haE hue hua
    obtain ⟨b,hb,hbn⟩ := hmissing a ha u hu huP
    have hbP := (Finset.mem_erase.mp hb).2
    have hab := Ne.symm (Finset.mem_erase.mp hb).1
    have hpab := huniq a ha b hbP hab hbn
    let K := (P.erase a).erase b
    have hK : K.card = 4 := by
      dsimp [K]
      rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha,hP]
    have hsub : K ⊆ shadowNeighbors E a := by
      intro c hc
      have hcP := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcb := (Finset.mem_erase.mp hc).1
      by_contra hcn
      have hpc := huniq a ha c hcP (Ne.symm hca) hcn
      have hc' : c ∈ ({a,b}:Finset V) := by rw [hpab,← hpc]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc'
      exact hc'.elim hca hcb
    have huK : u ∉ K := fun h =>
      huP (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have hshadowEq : insert u K = shadowNeighbors E a := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hu hsub)
      rw [Finset.card_insert_of_not_mem huK,hK,hshadow a ha]
    let F := (e.erase a).erase u
    have huE : u ∈ e.erase a := Finset.mem_erase.mpr ⟨hua,hue⟩
    have hF : F.card = 1 := by
      dsimp [F]
      rw [Finset.card_erase_of_mem huE,Finset.card_erase_of_mem haE,hs.1 e heE]
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    have hcu := (Finset.mem_erase.mp hc).1
    have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hce := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hcs := shadow_of_edge E e heE a c haE hce hca
    rw [← hshadowEq] at hcs
    have hcK : c ∈ K := (Finset.mem_insert.mp hcs).resolve_left hcu
    have hcP := (Finset.mem_erase.mp (Finset.mem_erase.mp hcK).2).2
    have hcb := (Finset.mem_erase.mp hcK).1
    have huC := shadow_of_edge E e heE c u hce hue (Ne.symm hcu)
    obtain ⟨d,hd,hdn⟩ := hmissing c hcP u huC huP
    have hpd := huniq c hcP d (Finset.mem_erase.mp hd).2
      (Ne.symm (Finset.mem_erase.mp hd).1) hdn
    have hc' : c ∈ ({a,b}:Finset V) := by rw [hpab,← hpd]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc'
    exact hc'.elim hca hcb
  have hc := isolated_six_complete E hs P (by omega) hiso
  have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 P hP hc v
    (Finset.mem_insert_self _ _)
  omega

#print axioms degree_nine_missing_pair
#print axioms degree_nine_has_low_neighbor
end CampaignII.Berge
