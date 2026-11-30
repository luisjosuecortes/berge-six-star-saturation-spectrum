import CampaignII.BergeBlockExceptBoolean
import Mathlib.Data.List.FinRange

/-! Numeric reflection for the block-local certificates. This generalizes the
sorted-triple decoding lemmas of BergeCoded, keeping all heavy checks on lists
of numeric triples rather than literal nested Finsets. -/
namespace CampaignII.Berge.BlockNumeric
open Padding BlockCertificate Finset
abbrev Code (n : ℕ) := Fin n × Fin n × Fin n
variable {n : ℕ}

def Sorted (c : (Code n)) : Prop := c.1 < c.2.1 ∧ c.2.1 < c.2.2

instance (c : (Code n)) : Decidable (Sorted c) := by
  unfold Sorted
  infer_instance

def Has (v : (Fin n)) (c : (Code n)) : Prop :=
  v = c.1 ∨ v = c.2.1 ∨ v = c.2.2

instance (v : (Fin n)) (c : (Code n)) : Decidable (Has v c) := by
  unfold Has
  infer_instance

def decode (c : (Code n)) : Finset (Fin n) := {c.1, c.2.1, c.2.2}

@[simp] theorem mem_decode (v : (Fin n)) (c : (Code n)) :
    v ∈ decode c ↔ Has v c := by
  simp [decode, Has]

theorem decode_card (c : (Code n)) (hc : Sorted c) : (decode c).card = 3 := by
  rcases c with ⟨a, b, c⟩
  obtain ⟨hab, hbc⟩ := hc
  exact Finset.card_eq_three.mpr
    ⟨a, b, c, ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt hbc, rfl⟩

private theorem first_le_of_mem (c : (Code n)) (hc : Sorted c) (x : (Fin n))
    (hx : x ∈ decode c) : c.1 ≤ x := by
  obtain ⟨hab, hbc⟩ := hc
  rcases (mem_decode x c).mp hx with h | h | h
  · rw [h]
  · rw [h]
    exact le_of_lt hab
  · rw [h]
    exact le_of_lt (lt_trans hab hbc)

private theorem le_last_of_mem (c : (Code n)) (hc : Sorted c) (x : (Fin n))
    (hx : x ∈ decode c) : x ≤ c.2.2 := by
  obtain ⟨hab, hbc⟩ := hc
  rcases (mem_decode x c).mp hx with h | h | h
  · rw [h]
    exact le_of_lt (lt_trans hab hbc)
  · rw [h]
    exact le_of_lt hbc
  · rw [h]

/-- A valid code is uniquely determined by its underlying triple. -/
theorem decode_injective {c d : (Code n)} (hc : Sorted c) (hd : Sorted d)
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
theorem exists_sorted_code (e : Finset (Fin n)) (he : e.card = 3) :
    ∃ c : (Code n), Sorted c ∧ decode c = e := by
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

def graph (E : Finset (Code n)) : Hypergraph (Fin n) := E.image decode

theorem graph_card (E : Finset (Code n)) (hall : ∀ c ∈ E, Sorted c) :
    (graph E).card = E.card := by
  apply Finset.card_image_iff.mpr
  intro c hc d hd heq
  exact decode_injective (hall c hc) (hall d hd) heq

theorem graph_uniform (E : Finset (Code n)) (hall : ∀ c ∈ E, Sorted c) :
    ThreeUniform (graph E) := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
  exact decode_card c (hall c hc)

theorem decode_mem_graph_iff (E : Finset (Code n)) (hall : ∀ c ∈ E, Sorted c)
    (c : (Code n)) (hc : Sorted c) : decode c ∈ graph E ↔ c ∈ E := by
  constructor
  · intro hm
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hm
    exact (decode_injective (hall d hd) hc heq) ▸ hd
  · exact Finset.mem_image_of_mem decode

def vertices (e : Code n) : List (Fin n) := [e.1,e.2.1,e.2.2]

@[simp] theorem mem_vertices (v : Fin n) (e : Code n) :
    v ∈ vertices e ↔ Has v e := by simp [vertices,Has]

def hasB (v : Fin n) (e : Code n) : Bool :=
  (v == e.1) || (v == e.2.1) || (v == e.2.2)

@[simp] theorem hasB_true (v : Fin n) (e : Code n) :
    hasB v e = true ↔ Has v e := by simp [hasB,Has,or_assoc]

structure Witness (n k : ℕ) where
  leaf : Fin k → Fin n
  edge : Fin k → Code n

namespace Witness

variable {k : ℕ}

def pairCheck (w : Witness n k) (i j : Fin k) : Bool :=
  (i == j) || (!(w.leaf i == w.leaf j) && !(w.edge i == w.edge j))

def rowCheck (w : Witness n k) (E : List (Code n)) (extra : Option (Code n))
    (v : Fin n) (i : Fin k) : Bool :=
  decide (Sorted (w.edge i)) &&
    (!(w.leaf i == v) &&
      ((extra == some (w.edge i) || E.contains (w.edge i)) &&
        (hasB v (w.edge i) && hasB (w.leaf i) (w.edge i))))

def check (w : Witness n k) (E : List (Code n)) (extra : Option (Code n))
    (v : Fin n) : Bool :=
  (List.finRange k).all (fun i => (List.finRange k).all (w.pairCheck i)) &&
    (List.finRange k).all (w.rowCheck E extra v)

theorem checked (w : Witness n k) (E : List (Code n)) (extra : Option (Code n))
    (v : Fin n) (h : w.check E extra v = true) :
    Function.Injective w.leaf ∧ Function.Injective (fun i => decode (w.edge i)) ∧
    ∀ i, w.leaf i ≠ v ∧
      (extra = some (w.edge i) ∨ w.edge i ∈ E) ∧
      v ∈ decode (w.edge i) ∧ w.leaf i ∈ decode (w.edge i) := by
  have hh := Bool.and_eq_true_iff.mp h
  have hp (i j : Fin k) : i = j ∨ (w.leaf i ≠ w.leaf j ∧ w.edge i ≠ w.edge j) := by
    have hh' := List.all_eq_true.mp
      (List.all_eq_true.mp hh.1 i (List.mem_finRange i)) j (List.mem_finRange j)
    simpa [pairCheck] using hh'
  have hr (i : Fin k) : Sorted (w.edge i) ∧ (w.leaf i ≠ v ∧
      (extra = some (w.edge i) ∨ w.edge i ∈ E) ∧
      Has v (w.edge i) ∧ Has (w.leaf i) (w.edge i)) := by
    have hh' := List.all_eq_true.mp hh.2 i (List.mem_finRange i)
    simpa [rowCheck] using hh'
  refine ⟨?_, ?_, ?_⟩
  · intro i j heq
    rcases hp i j with h' | h'
    · exact h'
    · exact False.elim (h'.1 heq)
  · intro i j heq
    rcases hp i j with h' | h'
    · exact h'
    · exact False.elim (h'.2 (decode_injective (hr i).1 (hr j).1 heq))
  · intro i
    simpa only [mem_decode] using (hr i).2

theorem five_sound (w : Witness n 5) (E : List (Code n))
    (v : Fin n) (h : w.check E none v = true) :
    FullRankAt (graph E.toFinset) v := by
  obtain ⟨hl,he,hr⟩ := w.checked E none v h
  refine ⟨⟨w.leaf,fun i => decode (w.edge i)⟩,hl,he,?_⟩
  intro i
  obtain ⟨hne,hm,hv,hu⟩ := hr i
  refine ⟨hne,?_,hv,hu⟩
  rcases hm with hm | hm
  · cases hm
  · exact Finset.mem_image_of_mem decode (List.mem_toFinset.mpr hm)

theorem six_sound (w : Witness n 6) (E : List (Code n)) (e : Code n)
    (v : Fin n) (h : w.check E (some e) v = true) :
    HasBergeSixStar (insert (decode e) (graph E.toFinset)) := by
  obtain ⟨hl,he,hr⟩ := w.checked E (some e) v h
  refine ⟨⟨v,w.leaf,fun i => decode (w.edge i)⟩,hl,he,?_⟩
  intro i
  obtain ⟨hne,hm,hv,hu⟩ := hr i
  refine ⟨hne,?_,hv,hu⟩
  rcases hm with hm | hm
  · exact Finset.mem_insert.mpr (Or.inl (congrArg decode (Option.some.inj hm).symm))
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem decode (List.mem_toFinset.mpr hm))

end Witness

structure Certificate (n : ℕ) where
  edges : List (Code n)
  block : Fin n → Fin n
  blockSet : Fin n → List (Fin n)
  leaves : Fin n → List (Fin n)
  exceptions : Fin n → List (Code n)
  five : Fin n → Witness n 5
  inside : List (Code n × Fin n × Witness n 6)

namespace Certificate

def graph (c : Certificate n) : Hypergraph (Fin n) := BlockNumeric.graph c.edges.toFinset

def uniformCheck (c : Certificate n) : Bool :=
  c.edges.all fun e => decide (Sorted e)

def coverCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun v =>
    decide ((c.leaves v).length + (c.exceptions v).length ≤ 5) &&
    c.edges.all (fun e => !hasB v e || (c.exceptions v).contains e ||
      (vertices e).all (fun u => u == v || (c.leaves v).contains u))

def fiveExceptCheck (c : Certificate n) (D : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun v =>
    if v ∈ D then true else (c.five v).check c.edges none v

def fiveCheck (c : Certificate n) : Bool := c.fiveExceptCheck ∅

def crossCheck (c : Certificate n) : Bool :=
  c.edges.all fun e =>
    let a := c.block e.1
    let b := c.block e.2.1
    let d := c.block e.2.2
    decide ((a = b ∧ b = d) ∨ (a ≠ b ∧ a ≠ d ∧ b ≠ d))

def uniqueCheck (c : Certificate n) : Bool :=
  c.edges.all fun e => c.edges.all fun f =>
    (e == f) ||
    let common := (vertices e).filter (fun u => hasB u f)
    common.all (fun u => common.all (fun v => c.block u == c.block v))

def membershipCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun v => (c.blockSet (c.block v)).contains v

def insideCoverageCheck (c : Certificate n) : Bool :=
  let rows := c.inside.map Prod.fst
  (List.finRange n).all fun b =>
    let L := c.blockSet b
    L.all fun a => L.all fun d => L.all fun e =>
      !decide (Sorted (a,d,e)) || c.edges.contains (a,d,e) || rows.contains (a,d,e)

def insideValidCheck (c : Certificate n) : Bool :=
  c.inside.all fun p => p.2.2.check c.edges (some p.1) p.2.1

structure ExceptChecked (c : Certificate n) (D : Finset (Fin n)) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveExceptCheck D = true
  cross : c.crossCheck = true
  unique : c.uniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

structure Checked (c : Certificate n) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveCheck = true
  cross : c.crossCheck = true
  unique : c.uniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

theorem sorted_sound (c : Certificate n) (h : c.uniformCheck = true) :
    ∀ e ∈ c.edges.toFinset, Sorted e := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_toFinset.mp he))

theorem card_eq (c : Certificate n) (h : c.uniformCheck = true) :
    c.graph.card = c.edges.toFinset.card :=
  graph_card c.edges.toFinset (sorted_sound c h)

theorem uniform_sound (c : Certificate n) (h : c.uniformCheck = true) :
    ThreeUniform c.graph := graph_uniform _ (sorted_sound c h)

theorem free_sound (c : Certificate n) (h : c.coverCheck = true) :
    ¬ HasBergeSixStar c.graph := by
  apply free_of_covers c.graph (fun v => (c.leaves v).toFinset)
    (fun v => BlockNumeric.graph (c.exceptions v).toFinset)
  · intro v
    have hv := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp h v (List.mem_finRange v))
    have hsize : (c.leaves v).length + (c.exceptions v).length ≤ 5 :=
      of_decide_eq_true hv.1
    exact le_trans (Nat.add_le_add (List.toFinset_card_le _)
      (le_trans Finset.card_image_le (List.toFinset_card_le _))) hsize
  · intro v e he hv u hu hne
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    have hv' := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp h v (List.mem_finRange v))
    have hf' := List.all_eq_true.mp hv'.2 f (List.mem_toFinset.mp hf)
    have hhas := (hasB_true v f).mpr ((mem_decode v f).mp hv)
    rw [hhas] at hf'
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hf'
    rcases hf' with ht | hl
    · exact Or.inr (Finset.mem_image_of_mem decode
        (List.mem_toFinset.mpr (by simpa using ht)))
    · have hu' := List.all_eq_true.mp hl u
        ((mem_vertices u f).mpr ((mem_decode u f).mp hu))
      have h' : u = v ∨ u ∈ c.leaves v := by simpa using hu'
      exact Or.inl (List.mem_toFinset.mpr (h'.resolve_left hne))

theorem fullExcept_sound (c : Certificate n) (D : Finset (Fin n))
    (h : c.fiveExceptCheck D = true) : FullExcept c.graph D := by
  intro v hv
  have h' := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [if_neg hv] at h'
  exact (c.five v).five_sound c.edges v h'

theorem crossThird_sound (c : Certificate n) (hu : c.uniformCheck = true)
    (h : c.crossCheck = true) : CrossThird c.graph c.block := by
  intro v u hne e he hv he'
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  have hs := sorted_sound c hu f hf
  have hh : (c.block f.1 = c.block f.2.1 ∧ c.block f.2.1 = c.block f.2.2) ∨
      (c.block f.1 ≠ c.block f.2.1 ∧ c.block f.1 ≠ c.block f.2.2 ∧
        c.block f.2.1 ≠ c.block f.2.2) :=
    of_decide_eq_true (List.all_eq_true.mp h f (List.mem_toFinset.mp hf))
  have hc := decode_card f hs
  have hsame : c.block v ≠ c.block u := hne
  rcases hh with hh | hh
  · exfalso
    rcases (mem_decode v f).mp hv with hv' | hv' | hv' <;>
      rcases (mem_decode u f).mp he' with hu' | hu' | hu' <;>
      exact hsame (by simp [hv',hu',hh.1,hh.2])
  · have hinj : Set.InjOn c.block (↑(decode f) : Set (Fin n)) := by
      intro x hx y hy heq
      rcases (mem_decode x f).mp hx with hx' | hx' | hx' <;>
        rcases (mem_decode y f).mp hy with hy' | hy' | hy' <;>
        subst x <;> subst y <;> first | rfl | exact False.elim (hh.1 heq) |
          exact False.elim (hh.1 heq.symm) | exact False.elim (hh.2.1 heq) |
          exact False.elim (hh.2.1 heq.symm) | exact False.elim (hh.2.2 heq) |
          exact False.elim (hh.2.2 heq.symm)
    have hvu : v ≠ u := fun h' => hne (congrArg c.block h')
    have hm : u ∈ (decode f).erase v := Finset.mem_erase.mpr ⟨Ne.symm hvu,he'⟩
    have hcard : (((decode f).erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hm,Finset.card_erase_of_mem hv,hc]
    obtain ⟨t,ht⟩ := Finset.card_pos.mp
      (show 0 < (((decode f).erase v).erase u).card by omega)
    obtain ⟨htu,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨htv,ht⟩ := Finset.mem_erase.mp ht
    exact ⟨t,ht,htv,htu,fun hh' => htv (hinj hv ht hh').symm⟩

theorem crossUnique_sound (c : Certificate n) (h : c.uniqueCheck = true) :
    CrossUnique c.graph c.block := by
  intro v u hne e he hv hu f hf hv' hu'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
  have h' := List.all_eq_true.mp
    (List.all_eq_true.mp h a (List.mem_toFinset.mp ha)) b (List.mem_toFinset.mp hb)
  simp only [Bool.or_eq_true] at h'
  rcases h' with heq | hc
  · exact congrArg decode (by simpa using heq : a = b)
  · let common := (vertices a).filter (fun x => hasB x b)
    have hm (x : Fin n) (hx : x ∈ decode a) (hy : x ∈ decode b) : x ∈ common := by
      apply List.mem_filter.mpr
      exact ⟨(mem_vertices x a).mpr ((mem_decode x a).mp hx),
        (hasB_true x b).mpr ((mem_decode x b).mp hy)⟩
    have heq := List.all_eq_true.mp (List.all_eq_true.mp hc v (hm v hv hv'))
      u (hm u hu hu')
    exact False.elim (hne (by simpa using heq))

theorem inside_sound (c : Certificate n) (hm : c.membershipCheck = true)
    (hc : c.insideCoverageCheck = true) (hw : c.insideValidCheck = true)
    (e : Finset (Fin n)) (hcard : e.card = 3) (hne : e ∉ c.graph)
    (hsame : ∀ v ∈ e, ∀ u ∈ e, c.block v = c.block u) :
    HasBergeSixStar (insert e c.graph) := by
  obtain ⟨f,hs,rfl⟩ := exists_sorted_code e hcard
  have ha : f.1 ∈ decode f := (mem_decode _ _).mpr (Or.inl rfl)
  have hm' (v : Fin n) (hv : v ∈ decode f) : v ∈ c.blockSet (c.block f.1) := by
    have h : v ∈ c.blockSet (c.block v) := by
      simpa using List.all_eq_true.mp hm v (List.mem_finRange v)
    rw [hsame v hv f.1 ha] at h
    exact h
  have hcov := List.all_eq_true.mp hc (c.block f.1) (List.mem_finRange _)
  have hcov' := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp hcov f.1 (hm' _ ha)) f.2.1
        (hm' _ ((mem_decode _ _).mpr (Or.inr (Or.inl rfl)))))
      f.2.2 (hm' _ ((mem_decode _ _).mpr (Or.inr (Or.inr rfl))))
  have hnot : f ∉ c.edges := fun h =>
    hne (Finset.mem_image_of_mem decode (List.mem_toFinset.mpr h))
  have hrow : f ∈ c.inside.map Prod.fst := by
    rcases f with ⟨a,b,d⟩
    simpa [hs,hnot] using hcov'
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hrow
  have hvalid := List.all_eq_true.mp hw p hp
  have hstar := p.2.2.six_sound c.edges p.1 p.2.1 hvalid
  rw [heq] at hstar
  exact hstar

theorem sound_except (c : Certificate n) (D : Finset (Fin n))
    (hD : D.card ≤ 2) (h : c.ExceptChecked D) :
    BergeSixStarSaturated c.graph ∧ FullExcept c.graph D := by
  have hfull := fullExcept_sound c D h.five
  exact ⟨saturated_of_local_except c.graph c.block D hD
    (uniform_sound c h.uniform) (free_sound c h.covers)
    hfull (crossUnique_sound c h.unique) (crossThird_sound c h.uniform h.cross)
    (inside_sound c h.membership h.coverage h.inside), hfull⟩

theorem sound (c : Certificate n) (h : c.Checked) :
    BergeSixStarSaturated c.graph ∧ FullRank c.graph := by
  have hs := sound_except c ∅ (by simp)
    ⟨h.uniform,h.covers,h.five,h.cross,h.unique,h.membership,h.coverage,h.inside⟩
  exact ⟨hs.1,fun v => hs.2 v (by simp)⟩

#print axioms sound
#print axioms sound_except

end Certificate

end CampaignII.Berge.BlockNumeric
