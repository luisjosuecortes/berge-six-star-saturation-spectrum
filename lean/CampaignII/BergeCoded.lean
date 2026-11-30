import CampaignII.BergeCertificate
import Mathlib.Data.Fintype.Prod

/-! Numeric certificates for three-uniform Berge six-star saturation on
twelve vertices. All certificate checks use sorted triples and numeric
incidence, never equality of decoded hyperedges. -/

namespace CampaignII.Berge.Coded

abbrev V := Fin 12
abbrev Code := V × V × V

def Sorted (c : Code) : Prop := c.1 < c.2.1 ∧ c.2.1 < c.2.2

instance (c : Code) : Decidable (Sorted c) := by
  unfold Sorted
  infer_instance

def Has (v : V) (c : Code) : Prop :=
  v = c.1 ∨ v = c.2.1 ∨ v = c.2.2

instance (v : V) (c : Code) : Decidable (Has v c) := by
  unfold Has
  infer_instance

def decode (c : Code) : Finset V := {c.1, c.2.1, c.2.2}

@[simp] theorem mem_decode (v : V) (c : Code) :
    v ∈ decode c ↔ Has v c := by
  simp [decode, Has]

theorem decode_card (c : Code) (hc : Sorted c) : (decode c).card = 3 := by
  rcases c with ⟨a, b, c⟩
  obtain ⟨hab, hbc⟩ := hc
  exact Finset.card_eq_three.mpr
    ⟨a, b, c, ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt hbc, rfl⟩

private theorem first_le_of_mem (c : Code) (hc : Sorted c) (x : V)
    (hx : x ∈ decode c) : c.1 ≤ x := by
  obtain ⟨hab, hbc⟩ := hc
  rcases (mem_decode x c).mp hx with h | h | h
  · rw [h]
  · rw [h]
    exact le_of_lt hab
  · rw [h]
    exact le_of_lt (lt_trans hab hbc)

private theorem le_last_of_mem (c : Code) (hc : Sorted c) (x : V)
    (hx : x ∈ decode c) : x ≤ c.2.2 := by
  obtain ⟨hab, hbc⟩ := hc
  rcases (mem_decode x c).mp hx with h | h | h
  · rw [h]
    exact le_of_lt (lt_trans hab hbc)
  · rw [h]
    exact le_of_lt hbc
  · rw [h]

/-- A valid code is uniquely determined by its underlying triple. -/
theorem decode_injective {c d : Code} (hc : Sorted c) (hd : Sorted d)
    (heq : decode c = decode d) : c = d := by
  have h1 : c.1 = d.1 := by
    apply le_antisymm
    · apply first_le_of_mem c hc
      rw [heq]
      exact (mem_decode _ _).mpr (Or.inl rfl)
    · apply first_le_of_mem d hd
      rw [← heq]
      exact (mem_decode _ _).mpr (Or.inl rfl)
  have h3 : c.2.2 = d.2.2 := by
    apply le_antisymm
    · apply le_last_of_mem d hd
      rw [← heq]
      exact (mem_decode _ _).mpr (Or.inr (Or.inr rfl))
    · apply le_last_of_mem c hc
      rw [heq]
      exact (mem_decode _ _).mpr (Or.inr (Or.inr rfl))
  have hm : c.2.1 ∈ decode d := by
    rw [← heq]
    exact (mem_decode _ _).mpr (Or.inr (Or.inl rfl))
  have h2 : c.2.1 = d.2.1 := by
    rcases (mem_decode _ _).mp hm with h | h | h
    · rw [← h1] at h
      exact False.elim ((ne_of_gt hc.1) h)
    · exact h
    · rw [← h3] at h
      exact False.elim ((ne_of_lt hc.2) h)
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Every three-element Finset has a sorted code. -/
theorem exists_sorted_code (e : Finset V) (he : e.card = 3) :
    ∃ c : Code, Sorted c ∧ decode c = e := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he
  rcases lt_or_gt_of_ne hab with hab | hba
  · rcases lt_or_gt_of_ne hbc with hbc | hcb
    · exact ⟨(a,b,c), ⟨hab,hbc⟩, rfl⟩
    · rcases lt_or_gt_of_ne hac with hac | hca
      · refine ⟨(a,c,b), ⟨hac,hcb⟩, ?_⟩
        ext x
        simp [decode, or_assoc, or_left_comm, or_comm]
      · refine ⟨(c,a,b), ⟨hca,hab⟩, ?_⟩
        ext x
        simp [decode, or_assoc, or_left_comm, or_comm]
  · rcases lt_or_gt_of_ne hac with hac | hca
    · refine ⟨(b,a,c), ⟨hba,hac⟩, ?_⟩
      ext x
      simp [decode, or_assoc, or_left_comm, or_comm]
    · rcases lt_or_gt_of_ne hbc with hbc | hcb
      · refine ⟨(b,c,a), ⟨hbc,hca⟩, ?_⟩
        ext x
        simp [decode, or_assoc, or_left_comm, or_comm]
      · refine ⟨(c,b,a), ⟨hcb,hba⟩, ?_⟩
        ext x
        simp [decode, or_assoc, or_left_comm, or_comm]

def graph (E : Finset Code) : Hypergraph V := E.image decode

theorem graph_card (E : Finset Code) (hall : ∀ c ∈ E, Sorted c) :
    (graph E).card = E.card := by
  apply Finset.card_image_iff.mpr
  intro c hc d hd heq
  exact decode_injective (hall c hc) (hall d hd) heq

theorem graph_uniform (E : Finset Code) (hall : ∀ c ∈ E, Sorted c) :
    ThreeUniform (graph E) := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
  exact decode_card c (hall c hc)

theorem decode_mem_graph_iff (E : Finset Code) (hall : ∀ c ∈ E, Sorted c)
    (c : Code) (hc : Sorted c) : decode c ∈ graph E ↔ c ∈ E := by
  constructor
  · intro hm
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hm
    exact (decode_injective (hall d hd) hc heq) ▸ hd
  · exact Finset.mem_image_of_mem decode

structure Witness where
  center : V
  leaf : Fin 6 → V
  edge : Fin 6 → Code

/-- Numeric witness predicate. Distinct sorted codes decode to distinct edges. -/
def Witness.ValidAfter (E : Finset Code) (e : Code) (w : Witness) : Prop :=
  (∀ i j : Fin 6, w.leaf i = w.leaf j → i = j) ∧
  (∀ i j : Fin 6, w.edge i = w.edge j → i = j) ∧
  (∀ i : Fin 6, Sorted (w.edge i) ∧ w.leaf i ≠ w.center ∧
    (w.edge i = e ∨ w.edge i ∈ E) ∧ Has w.center (w.edge i) ∧
    Has (w.leaf i) (w.edge i))

instance (E : Finset Code) (e : Code) (w : Witness) :
    Decidable (w.ValidAfter E e) := by
  unfold Witness.ValidAfter
  infer_instance

def Witness.toStar (w : Witness) : StarWitness V :=
  ⟨w.center, w.leaf, fun i => decode (w.edge i)⟩

theorem Witness.validAfter_decode (E : Finset Code) (e : Code) (w : Witness)
    (hw : w.ValidAfter E e) : w.toStar.ValidAfter (graph E) (decode e) := by
  obtain ⟨hl, he, hi⟩ := hw
  refine ⟨hl, ?_, ?_⟩
  · intro i j hij
    exact he i j (decode_injective (hi i).1 (hi j).1 hij)
  · intro i
    obtain ⟨_, hn, hm, hv, hu⟩ := hi i
    refine ⟨hn, ?_, (mem_decode _ _).mpr hv, (mem_decode _ _).mpr hu⟩
    rcases hm with h | h
    · exact Or.inl (congrArg decode h)
    · exact Or.inr (Finset.mem_image_of_mem decode h)

theorem free_of_covers (E : Finset Code) (S : V → Finset V) (T : V → Finset Code)
    (hsize : ∀ v, (S v).card + (T v).card ≤ 5)
    (hcover : ∀ v c, c ∈ E → Has v c →
      ∀ u : V, Has u c → u ≠ v → u ∈ S v ∨ c ∈ T v) :
    ¬ HasBergeSixStar (graph E) := by
  apply CampaignII.Berge.free_of_covers (graph E) S (fun v => graph (T v))
  · intro v
    exact le_trans (Nat.add_le_add_left Finset.card_image_le _) (hsize v)
  · intro v e he hv u hu hne
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
    rcases hcover v c hc ((mem_decode _ _).mp hv) u ((mem_decode _ _).mp hu) hne with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image_of_mem decode h)

def allCodes : Finset Code := Finset.univ.filter Sorted

@[simp] theorem mem_allCodes (c : Code) : c ∈ allCodes ↔ Sorted c := by
  simp [allCodes]

theorem saturated_of_codes (E : Finset Code) (hall : ∀ c ∈ E, Sorted c)
    (hfree : ¬ HasBergeSixStar (graph E))
    (hcert : ∀ c : Code, Sorted c → c ∉ E → ∃ w : Witness, w.ValidAfter E c) :
    BergeSixStarSaturated (graph E) := by
  apply CampaignII.Berge.saturated_of_certificates _ (graph_uniform E hall) hfree
  intro e hcard hmissing
  obtain ⟨c,hc,rfl⟩ := exists_sorted_code e hcard
  have hnot : c ∉ E := fun hm => hmissing (Finset.mem_image_of_mem decode hm)
  obtain ⟨w,hw⟩ := hcert c hc hnot
  exact ⟨w.toStar, (valid_insert_iff (graph E) (decode c) w.toStar).mpr
    (w.validAfter_decode E c hw)⟩

/-- The coverage check involves only numeric codes; decoded Finsets are
introduced solely in the mathematical soundness argument. -/
theorem saturated_of_table (E : Finset Code) (rows : List (Code × Witness))
    (hall : ∀ c ∈ E, Sorted c) (hfree : ¬ HasBergeSixStar (graph E))
    (hcoverage : (allCodes \ E) ⊆ (rows.map Prod.fst).toFinset)
    (hvalid : rows.all (fun p => decide (p.2.ValidAfter E p.1)) = true) :
    BergeSixStarSaturated (graph E) := by
  apply saturated_of_codes E hall hfree
  intro c hc hmissing
  have hm : c ∈ allCodes \ E :=
    Finset.mem_sdiff.mpr ⟨(mem_allCodes c).mpr hc, hmissing⟩
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcoverage hm))
  have hrow : p.2.ValidAfter E p.1 := of_decide_eq_true (List.all_eq_true.mp hvalid p hp)
  exact ⟨p.2, heq ▸ hrow⟩

#print axioms decode_injective
#print axioms exists_sorted_code
#print axioms Witness.validAfter_decode
#print axioms free_of_covers
#print axioms saturated_of_table

end CampaignII.Berge.Coded
