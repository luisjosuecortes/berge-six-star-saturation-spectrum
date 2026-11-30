import CampaignII.BergePadding

/-! A semantic certificate bridge for the small block-completion graphs.
Only full five-witnesses, incidence covers and within-block missing triples
need witnesses. The mixed triples are handled uniformly by a leaf exchange. -/

namespace CampaignII.Berge.BlockCertificate

open Padding Finset

variable {V B : Type*} [DecidableEq V]

/-- A cross-block pair belongs to at most one hyperedge. -/
def CrossUnique (E : Hypergraph V) (block : V → B) : Prop :=
  ∀ v u, block v ≠ block u → ∀ e ∈ E, v ∈ e → u ∈ e →
    ∀ f ∈ E, v ∈ f → u ∈ f → e = f

/-- A cross-block hyperedge provides a third leaf in a block different
from that of the center. The usual block-avoiding external triples have
this property. -/
def CrossThird (E : Hypergraph V) (block : V → B) : Prop :=
  ∀ v u, block v ≠ block u → ∀ e ∈ E, v ∈ e → u ∈ e →
    ∃ t ∈ e, t ≠ v ∧ t ≠ u ∧ block v ≠ block t

/-- Avoid any prescribed cross-block vertex in a five-witness. If the
vertex was used, exchange its representative with the third vertex of
the unique external edge. No computation over possible six-stars is used. -/
theorem avoid_cross_leaf (E : Hypergraph V) (block : V → B)
    (hU : CrossUnique E block) (hT : CrossThird E block)
    (v u : V) (hbu : block v ≠ block u) (hR : FullRankAt E v) :
    ∃ w : FiveWitness V, w.Valid E v ∧ ∀ i, u ≠ w.leaf i := by
  obtain ⟨w, hw⟩ := hR
  by_cases hused : ∃ i, w.leaf i = u
  · obtain ⟨i, hi⟩ := hused
    have hu : u ∈ w.edge i := by rw [← hi]; exact (hw.2.2 i).2.2.2
    obtain ⟨t, ht, htv, htu, hbt⟩ := hT v u hbu (w.edge i)
      (hw.2.2 i).2.1 (hw.2.2 i).2.2.1 hu
    have hother (j : Fin 5) (hji : j ≠ i) : w.leaf j ≠ t := by
      intro hj
      have hm : t ∈ w.edge j := by rw [← hj]; exact (hw.2.2 j).2.2.2
      have he := hU v t hbt (w.edge j) (hw.2.2 j).2.1
        (hw.2.2 j).2.2.1 hm (w.edge i) (hw.2.2 i).2.1
        (hw.2.2 i).2.2.1 ht
      exact hji (hw.2.1 he)
    let w' : FiveWitness V :=
      ⟨fun j => if j = i then t else w.leaf j, w.edge⟩
    refine ⟨w', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j k h
      by_cases hj : j = i
      · by_cases hk : k = i
        · exact hj.trans hk.symm
        · have he : t = w.leaf k := by simpa [w', hj, hk] using h
          exact False.elim (hother k hk he.symm)
      · by_cases hk : k = i
        · have he : w.leaf j = t := by simpa [w', hj, hk] using h
          exact False.elim (hother j hj he)
        · exact hw.1 (by simpa [w', hj, hk] using h)
    · exact hw.2.1
    · intro j
      by_cases hj : j = i
      · subst j
        exact ⟨by simpa [w'] using htv, (hw.2.2 i).2.1,
          (hw.2.2 i).2.2.1, by simpa [w'] using ht⟩
      · simpa [w', hj] using hw.2.2 j
    · intro j
      by_cases hj : j = i
      · simpa [w', hj] using htu.symm
      · intro he
        have he' : w.leaf j = u := by simpa [w', hj] using he.symm
        exact hj (hw.1 (he'.trans hi.symm))
  · refine ⟨w, hw, ?_⟩
    intro i hi
    exact hused ⟨i, hi.symm⟩

/-- Block-local missing-triple certificates, with all mixed insertions
proved by the preceding exchange argument. -/
theorem saturated_of_local (E : Hypergraph V) (block : V → B)
    (huniform : ThreeUniform E) (hfree : ¬ HasBergeSixStar E)
    (hfull : FullRank E) (hU : CrossUnique E block)
    (hT : CrossThird E block)
    (hinside : ∀ e : Finset V, e.card = 3 → e ∉ E →
      (∀ v ∈ e, ∀ u ∈ e, block v = block u) →
      HasBergeSixStar (insert e E)) :
    BergeSixStarSaturated E := by
  classical
  refine ⟨huniform, hfree, ?_⟩
  intro e hc hm
  by_cases hsame : ∀ v ∈ e, ∀ u ∈ e, block v = block u
  · exact hinside e hc hm hsame
  · obtain ⟨v, hv⟩ := not_forall.mp hsame
    have hve : v ∈ e := by
      by_contra h
      exact hv (fun hm' => False.elim (h hm'))
    have hv' := fun h => hv (fun _ => h)
    obtain ⟨u, hu⟩ := not_forall.mp (hv' : ¬ ∀ u ∈ e, block v = block u)
    have hue : u ∈ e := by
      by_contra h
      exact hu (fun hm' => False.elim (h hm'))
    have hbu : block v ≠ block u := fun heq => hu (fun _ => heq)
    obtain ⟨w, hw, ha⟩ := avoid_cross_leaf E block hU hT v u hbu (hfull v)
    apply extend_five E v u e w hw
    · intro h
      exact hbu (congrArg block h.symm)
    · exact ha
    · exact hm
    · exact hve
    · exact hue

/-- Certificate soundness in terms of literal covers, five-witnesses,
and only the missing triples contained in a single block. -/
theorem saturated_of_block_certificates (E : Hypergraph V) (block : V → B)
    (S : V → Finset V) (T : V → Hypergraph V)
    (W : V → FiveWitness V)
    (huniform : ThreeUniform E)
    (hsize : ∀ v, (S v).card + (T v).card ≤ 5)
    (hcover : ∀ v e, e ∈ E → v ∈ e → ∀ u ∈ e, u ≠ v → u ∈ S v ∨ e ∈ T v)
    (hfive : ∀ v, (W v).Valid E v)
    (hU : CrossUnique E block) (hT : CrossThird E block)
    (hinside : ∀ e : Finset V, e.card = 3 → e ∉ E →
      (∀ v ∈ e, ∀ u ∈ e, block v = block u) →
      ∃ w : StarWitness V, w.Valid (insert e E)) :
    BergeSixStarSaturated E ∧ FullRank E := by
  have hfull : FullRank E := fun v => ⟨W v, hfive v⟩
  exact ⟨saturated_of_local E block huniform
    (free_of_covers E S T hsize hcover) hfull hU hT hinside, hfull⟩

/-- For a linear triple system with singleton blocks, every insertion is
mixed; local missing-triple certificates are vacuous. -/
theorem saturated_linear_fullRank (E : Hypergraph V)
    (huniform : ThreeUniform E) (hfree : ¬ HasBergeSixStar E)
    (hfull : FullRank E)
    (hunique : CrossUnique E (id : V → V)) :
    BergeSixStarSaturated E := by
  classical
  apply saturated_of_local E id huniform hfree hfull hunique
  · intro v u hne e he hv hu
    have hvu : v ≠ u := hne
    have hc := huniform e he
    have hu' : u ∈ e.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvu, hu⟩
    have hcard : ((e.erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu', Finset.card_erase_of_mem hv, hc]
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < ((e.erase v).erase u).card by omega)
    obtain ⟨htu, ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨htv, hte⟩ := Finset.mem_erase.mp ht'
    exact ⟨t, hte, htv, htu, Ne.symm htv⟩
  · intro e hc hm hsame
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have hsub : e ⊆ {v} := by
      intro u hu
      exact Finset.mem_singleton.mpr (hsame u hu v hv)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega

#print axioms avoid_cross_leaf
#print axioms saturated_of_block_certificates
#print axioms saturated_linear_fullRank

end CampaignII.Berge.BlockCertificate
