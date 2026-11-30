import CampaignII.BergeEightDeficit

/-! Final global obstructions for deficit eight. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- All vertices of an isolated degree-eight region have narrow links.
The two missing pairs in one link are precisely the missing shadow pairs
in the closed neighborhood. -/
theorem eight_closed_missing_pairs (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (Z : Finset V) (hi : IsolatedSet E Z) (h8 : ∀ v ∈ Z, degree E v = 8)
    (v : V) (hv : v ∈ Z) :
    ∃ p q : Finset V, p.card = 2 ∧ q.card = 2 ∧ p ≠ q ∧
      p ⊆ closedNeighbors E v ∧ q ⊆ closedNeighbors E v ∧
      ∀ a ∈ closedNeighbors E v, ∀ b ∈ closedNeighbors E v,
        a ≠ b → (b ∉ shadowNeighbors E a ↔ ({a,b}:Finset V) = p ∨ {a,b} = q) := by
  classical
  let N := shadowNeighbors E v
  let L := (incident E v).image (fun e => e.erase v)
  let M := N.powersetCard 2 \ L
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by rw [h8 v hv])
  have hsub : L ⊆ N.powersetCard 2 :=
    link_image_subset E v hs.1 _ subset_rfl N
      (fun e he u hu => Finset.mem_biUnion.mpr ⟨e,he,hu⟩)
  have hL : L.card = 8 := by
    dsimp [L]
    rw [link_image_card E v _ subset_rfl]
    exact h8 v hv
  have hM : M.card = 2 := by
    dsimp [M]
    rw [Finset.card_sdiff hsub,Finset.card_powersetCard,hN,hL]
    decide
  obtain ⟨p,q,hpq,hM'⟩ := Finset.card_eq_two.mp hM
  have hpM : p ∈ M := by rw [hM']; simp
  have hqM : q ∈ M := by rw [hM']; simp
  have hpN := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hpM).1
  have hqN := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hqM).1
  have hPZ : closedNeighbors E v ⊆ Z := Finset.insert_subset hv
    (shadow_subset_of_incident_closed E Z hi v hv)
  refine ⟨p,q,hpN.2,hqN.2,hpq,
    hpN.1.trans (Finset.subset_insert _ _),hqN.1.trans (Finset.subset_insert _ _),?_⟩
  intro a ha b hb hab
  constructor
  · intro hnon
    have haN : a ∈ N := by
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        exact False.elim (hnon ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)))
      · exact h
    have hbN : b ∈ N := by
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        exact False.elim (hnon ((shadow_symmetric E v a).mp haN))
      · exact h
    have hpair : ({a,b}:Finset V) ∈ N.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset haN
        (Finset.singleton_subset_iff.mpr hbN),Finset.card_eq_two.mpr ⟨a,b,hab,rfl⟩⟩
    have hnL : ({a,b}:Finset V) ∉ L := by
      intro hm
      have he := link_pair_lifts E v {a,b} hm
      exact hnon (shadow_of_edge E _ he a b (by simp) (by simp) (Ne.symm hab))
    have hm : ({a,b}:Finset V) ∈ M := Finset.mem_sdiff.mpr ⟨hpair,hnL⟩
    rw [hM'] at hm
    simpa using hm
  · intro hh hadj
    have hm : ({a,b}:Finset V) ∈ M := by rw [hM']; simpa using hh
    have habN := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hm).1).1
    have haN : a ∈ N := habN (by simp)
    have hbN : b ∈ N := habN (by simp)
    have hav : a ≠ v := by
      intro h
      exact not_mem_own_shadow E v (show v ∈ N by simpa only [h] using haN)
    have hbv : b ≠ v := by
      intro h
      exact not_mem_own_shadow E v (show v ∈ N by simpa only [h] using hbN)
    have he : ({v,a,b}:Finset V) ∈ E := by
      apply narrow_triangle_mem E hs _ (Finset.card_eq_three.mpr
        ⟨v,a,b,Ne.symm hav,Ne.symm hbv,hab,rfl⟩)
      · intro x hx
        have hxP : x ∈ closedNeighbors E v := by
          unfold closedNeighbors
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
          rcases hx with hx | hx | hx
          · exact Or.inl hx
          · exact Or.inr (hx.symm ▸ haN)
          · exact Or.inr (hx.symm ▸ hbN)
        rw [high_degree_shadow_five E hs.1 hs.2.1 x (by rw [h8 x (hPZ hxP)])]
      · intro x hx y hy hne
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          subst x <;> subst y <;>
          first | exact False.elim (hne rfl) | exact haN | exact hbN |
            exact (shadow_symmetric E v a).mp haN |
            exact (shadow_symmetric E v b).mp hbN |
            exact hadj | exact (shadow_symmetric E a b).mp hadj
    have hl := edge_erased_mem_link E v _ he (by simp)
    have heq : ({v,a,b}:Finset V).erase v = {a,b} := by
      rw [Finset.erase_insert (by simp [Ne.symm hav,Ne.symm hbv])]
    rw [heq] at hl
    exact (Finset.mem_sdiff.mp hm).2 hl

/-- Degree-eight regularity is already locally impossible in a nonempty
isolated region. Pick a vertex with precisely one missing internal neighbor.
Its unique exterior neighbor can meet only endpoints of the other missing
pair; counting link edges then gives at most seven. -/
theorem no_isolated_all_eight (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (Z : Finset V) (hi : IsolatedSet E Z) (hne : Z.Nonempty)
    (h8 : ∀ v ∈ Z, degree E v = 8) : False := by
  classical
  obtain ⟨v,hv⟩ := hne
  obtain ⟨p,q,hp,hq,hpq,hpP,hqP,hmiss⟩ := eight_closed_missing_pairs E hs Z hi h8 v hv
  let P := closedNeighbors E v
  have hPZ : P ⊆ Z := Finset.insert_subset hv
    (shadow_subset_of_incident_closed E Z hi v hv)
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),
      high_degree_shadow_five E hs.1 hs.2.1 v (by rw [h8 v hv])]
  have hps : ¬ p ⊆ q := by
    intro h
    exact hpq (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨a,ha,haq⟩ := Finset.not_subset.mp hps
  have hpe : (p.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hp]
  obtain ⟨b,hbe⟩ := Finset.card_eq_one.mp hpe
  have hbm : b ∈ p.erase a := by rw [hbe]; simp
  obtain ⟨hba,hbp⟩ := Finset.mem_erase.mp hbm
  have hab : a ≠ b := Ne.symm hba
  have hpeq : p = {a,b} := by rw [← Finset.insert_erase ha,hbe]
  have haP := hpP ha
  have hbP := hpP hbp
  have haZ := hPZ haP
  let T := (P.erase a).erase b
  have hT : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba,hbP⟩),
      Finset.card_erase_of_mem haP,hP]
  have hnon : b ∉ shadowNeighbors E a :=
    (hmiss a haP b hbP hab).mpr (Or.inl hpeq.symm)
  have hTa : T ⊆ shadowNeighbors E a := by
    intro t ht
    obtain ⟨htb,ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨hta,htP⟩ := Finset.mem_erase.mp ht'
    by_cases h : t ∈ shadowNeighbors E a
    · exact h
    exfalso
    rcases (hmiss a haP t htP (Ne.symm hta)).mp h with hh | hh
    · rw [hpeq] at hh
      have hm : t ∈ ({a,b}:Finset V) := by rw [← hh]; simp
      simpa [hta,htb] using hm
    · exact haq (hh ▸ Finset.mem_insert_self _ _)
  have hN : (shadowNeighbors E a).card = 5 :=
    high_degree_shadow_five E hs.1 hs.2.1 a (by rw [h8 a haZ])
  have hTinter : shadowNeighbors E a ∩ P = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨htN,htP⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_erase.mpr ⟨fun h => hnon (h ▸ htN),
        Finset.mem_erase.mpr ⟨fun h => not_mem_own_shadow E a (h ▸ htN),htP⟩⟩
    · intro ht
      exact Finset.mem_inter.mpr ⟨hTa ht,(Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2⟩
  have houtcard : (shadowNeighbors E a \ T).card = 1 := by
    rw [Finset.card_sdiff hTa,hN,hT]
  obtain ⟨x,hxeq⟩ := Finset.card_eq_one.mp houtcard
  have hxmem : x ∈ shadowNeighbors E a \ T := by rw [hxeq]; simp
  have hxN := (Finset.mem_sdiff.mp hxmem).1
  have hxT := (Finset.mem_sdiff.mp hxmem).2
  have hxP : x ∉ P := fun hm => hxT (hTinter ▸ Finset.mem_inter.mpr ⟨hxN,hm⟩)
  have hNaeq : shadowNeighbors E a = insert x T := by
    calc
      shadowNeighbors E a = (shadowNeighbors E a \ T) ∪ T :=
        (Finset.sdiff_union_of_subset hTa).symm
      _ = insert x T := by rw [hxeq]; ext t; simp
  -- Nonendpoints of the missing pairs have all five neighbors within P.
  have hlocked (t : V) (htP : t ∈ P) (htp : t ∉ p) (htq : t ∉ q) :
      shadowNeighbors E t = P.erase t := by
    have hsub : P.erase t ⊆ shadowNeighbors E t := by
      intro u hu
      obtain ⟨hut,huP⟩ := Finset.mem_erase.mp hu
      by_cases hn : u ∈ shadowNeighbors E t
      · exact hn
      exfalso
      rcases (hmiss t htP u huP (Ne.symm hut)).mp hn with hh | hh
      · exact htp (hh ▸ Finset.mem_insert_self _ _)
      · exact htq (hh ▸ Finset.mem_insert_self _ _)
    have hc : (P.erase t).card = 5 := by rw [Finset.card_erase_of_mem htP,hP]
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hc,high_degree_shadow_five E hs.1 hs.2.1 t (by rw [h8 t (hPZ htP)])])).symm
  have hxq (t : V) (ht : t ∈ T) (htx : x ∈ shadowNeighbors E t) : t ∈ q := by
    by_cases hn : t ∈ q
    · exact hn
    exfalso
    obtain ⟨htb,ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨hta,htP⟩ := Finset.mem_erase.mp ht'
    have htp : t ∉ p := by rw [hpeq]; simp [hta,htb]
    rw [hlocked t htP htp hn] at htx
    exact hxP (Finset.mem_erase.mp htx).2
  let L := (incident E a).image (fun e => e.erase a)
  let X := L.filter (fun r => x ∈ r)
  let I := L \ X
  have hL : L.card = 8 := by
    dsimp [L]
    rw [link_image_card E a _ subset_rfl]
    exact h8 a haZ
  have hLsub : L ⊆ (insert x T).powersetCard 2 := by
    rw [← hNaeq]
    exact link_image_subset E a hs.1 _ subset_rfl _ (fun e he u hu =>
      Finset.mem_biUnion.mpr ⟨e,he,hu⟩)
  have hIsub : I ⊆ T.powersetCard 2 := by
    intro r hr
    obtain ⟨hrL,hrX⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hrsub,hr2⟩ := Finset.mem_powersetCard.mp (hLsub hrL)
    refine Finset.mem_powersetCard.mpr ⟨?_,hr2⟩
    intro u hu
    exact (Finset.mem_insert.mp (hrsub hu)).resolve_left
      (fun he => hrX (Finset.mem_filter.mpr ⟨hrL,he ▸ hu⟩))
  have hT2 : (T.powersetCard 2).card = 6 := by rw [Finset.card_powersetCard,hT]; decide
  have hI6 : I.card ≤ 6 := by
    have h := Finset.card_le_card hIsub
    omega
  have hqL : q ∉ L := by
    intro h
    obtain ⟨c,d,hcd,hqeq⟩ := Finset.card_eq_two.mp hq
    have hcq : c ∈ q := by rw [hqeq]; simp
    have hdq : d ∈ q := by rw [hqeq]; simp
    have hn := (hmiss c (hqP hcq) d (hqP hdq) hcd).mpr (Or.inr hqeq.symm)
    have he := link_pair_lifts E a q h
    exact hn (shadow_of_edge E _ he c d (by simp [hcq]) (by simp [hdq]) (Ne.symm hcd))
  have hXbound : X.card ≤ (q ∩ T).card := by
    rw [← Nat.choose_one_right (q ∩ T).card, ← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun r => r.erase x)
    · intro r hr
      obtain ⟨hrL,hxr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrsub,hr2⟩ := Finset.mem_powersetCard.mp (hLsub hrL)
      refine Finset.mem_powersetCard.mpr ⟨?_,by rw [Finset.card_erase_of_mem hxr,hr2]⟩
      intro t ht
      obtain ⟨htx,htr⟩ := Finset.mem_erase.mp ht
      have htT := (Finset.mem_insert.mp (hrsub htr)).resolve_left htx
      have he := link_pair_lifts E a r hrL
      have htxN : x ∈ shadowNeighbors E t :=
        shadow_of_edge E _ he t x (Finset.mem_insert_of_mem htr)
          (Finset.mem_insert_of_mem hxr) (Ne.symm htx)
      exact Finset.mem_inter.mpr ⟨hxq t htT htxN,htT⟩
    · intro r hr s hs' he
      have hh := congrArg (insert x) he
      rw [Finset.insert_erase (Finset.mem_filter.mp hr).2,
        Finset.insert_erase (Finset.mem_filter.mp hs').2] at hh
      exact hh
  have hsum : I.card + X.card = L.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_cases hqt : q ⊆ T
  · have hqT : q ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hqt,hq⟩
    have hsub : I ⊆ (T.powersetCard 2).erase q := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨fun h => hqL (h ▸ (Finset.mem_sdiff.mp hr).1),hIsub hr⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hqT,hT2] at hcard
    have hc := Finset.card_le_card (Finset.inter_subset_left : q ∩ T ⊆ q)
    omega
  · have hle := Finset.card_le_card (Finset.inter_subset_left : q ∩ T ⊆ q)
    have hlt : (q ∩ T).card ≤ 1 := by
      apply Nat.le_of_not_gt
      intro hn
      have he := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : q ∩ T ⊆ q) (by omega)
      exact hqt (he ▸ Finset.inter_subset_right)
    omega

#print axioms eight_closed_missing_pairs
#print axioms no_isolated_all_eight

end CampaignII.Berge
