import CampaignII.BergeLeafCertificate
import CampaignII.BergeArbitraryOrderReduction
import CampaignII.BergeUnionCounts

/-! Exact finite dense residual seeds. The checker additionally certifies
the precise deficient vertex set and that every degree is at most nine.
All computation is on explicit finite codes. -/
namespace CampaignII.Berge
open LeafCertificate Padding Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace DenseResidue

private theorem noFiveOfSmallCover {V : Type*} [DecidableEq V]
    (E : Hypergraph V) (v : V) (S : Finset V) (T : Hypergraph V)
    (hsize : S.card+T.card≤4)
    (hcover : ∀ e ∈ E, v∈e → ∀ u∈e, u≠v → u∈S ∨ e∈T) :
    ¬ FullRankAt E v := by
  rintro ⟨w, hl, he, hw⟩
  let F : Fin 5 → Sum V (Finset V) := fun i =>
    if w.leaf i∈S then Sum.inl (w.leaf i) else Sum.inr (w.edge i)
  have hF : ∀ i : Fin 5, F i∈S.disjSum T := by
    intro i
    obtain ⟨hne,hm,hv,hu⟩ := hw i
    by_cases h : w.leaf i∈S
    · simp [F,h]
    · have hT := (hcover (w.edge i) hm hv (w.leaf i) hu hne).resolve_left h
      simp [F,h,hT]
  have hi : Function.Injective F := by
    intro i j hij
    by_cases hi : w.leaf i∈S <;> by_cases hj : w.leaf j∈S
    · simp [F,hi,hj] at hij
      exact hl hij
    · simp [F,hi,hj] at hij
    · simp [F,hi,hj] at hij
    · simp [F,hi,hj] at hij
      exact he hij
  have hc := Finset.card_le_card_of_injOn F
    (s := (Finset.univ : Finset (Fin 5))) (t := S.disjSum T)
    (fun i _ => hF i) (fun _ _ _ _ h => hi h)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_disjSum] at hc
  omega

private theorem degree_le_codes {n : ℕ} (c : Data n) (v : Fin n) :
    degree c.graph v≤(c.edges.filter (BlockNumeric.hasB v)).length := by
  have hs : incident c.graph v ⊆
      (c.edges.filter (BlockNumeric.hasB v)).toFinset.image BlockNumeric.decode := by
    intro e h
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
    have hb : BlockNumeric.hasB v f = true :=
      (BlockNumeric.hasB_true _ _).mpr ((BlockNumeric.mem_decode _ _).mp hv)
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp hf,hb⟩))
  exact (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (List.toFinset_card_le _))

private theorem checked_cover_row {n : ℕ} (c : Data n)
    (hc : c.coverCheck = true) (v : Fin n) (e : Finset (Fin n))
    (he : e∈c.graph) (hv : v∈e) (u : Fin n) (hu : u∈e) (hne : u≠v) :
    u∈(c.leaves v).toFinset ∨ e∈BlockNumeric.graph (c.exceptions v).toFinset := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  have hv' := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hc v (List.mem_finRange v))
  have hf' := List.all_eq_true.mp hv'.2 f (List.mem_toFinset.mp hf)
  have hhas := (BlockNumeric.hasB_true v f).mpr ((BlockNumeric.mem_decode v f).mp hv)
  rw [hhas] at hf'
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hf'
  rcases hf' with ht | hl
  · exact Or.inr (Finset.mem_image_of_mem BlockNumeric.decode
      (List.mem_toFinset.mpr (by simpa using ht)))
  · have hu' := List.all_eq_true.mp hl u
      ((BlockNumeric.mem_vertices u f).mpr ((BlockNumeric.mem_decode u f).mp hu))
    have h' : u=v ∨ u∈c.leaves v := by simpa using hu'
    exact Or.inl (List.mem_toFinset.mpr (h'.resolve_left hne))

/-- Numeric check of a degree cap and an exact rank-deficient set. At every
deficient vertex the ordinary cover has size at most four; elsewhere at
least one checked five-witness must exist. -/
def statusCheck {n : ℕ} (c : Data n) (D : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun v =>
    decide ((c.edges.filter (BlockNumeric.hasB v)).length≤9) &&
    (if v∈D then decide ((c.leaves v).length+(c.exceptions v).length≤4)
      else decide (0<(c.witnesses v).length))

theorem status_sound {n : ℕ} (c : Data n) (D : Finset (Fin n))
    (hc : c.Checked) (hs : statusCheck c D = true) :
    deficientVertices c.graph = D ∧ ∀ v, degree c.graph v≤9 := by
  classical
  have hrow (v : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hs v (List.mem_finRange v))
  refine ⟨?_,fun v => (degree_le_codes c v).trans (of_decide_eq_true (hrow v).1)⟩
  ext v
  rw [mem_deficientVertices]
  by_cases hv : v∈D
  · have hh := (hrow v).2
    simp only [if_pos hv] at hh
    have hsz : (c.leaves v).length+(c.exceptions v).length≤4 := of_decide_eq_true hh
    have hsize : (c.leaves v).toFinset.card+
        (BlockNumeric.graph (c.exceptions v).toFinset).card≤4 :=
      (Nat.add_le_add (List.toFinset_card_le _)
        (Finset.card_image_le.trans (List.toFinset_card_le _))).trans hsz
    exact iff_of_true (noFiveOfSmallCover _ _ _ _ hsize
      (checked_cover_row c hc.covers v)) hv
  · have hh := (hrow v).2
    simp only [if_neg hv] at hh
    have hlen : 0<(c.witnesses v).length := of_decide_eq_true hh
    obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos hlen
    have hw' := List.all_eq_true.mp
      (List.all_eq_true.mp hc.witnesses v (List.mem_finRange v)) w hw
    exact iff_of_false (not_not_intro (w.five_sound c.edges v hw')) hv

end DenseResidue

/-- A literal saturated seed, with exact edge and deficiency counts and
no degree-ten vertices; hence no isolated complete six-block to delete. -/
def DenseResidueSeed (n m d : ℕ) : Prop :=
  ∃ E : Hypergraph (Fin n), BergeSixStarSaturated E ∧ E.card=m ∧
    deficientCount E=d ∧ ∀ v, degree E v≤9

theorem dense_residue_seed_of_checked {n m d : ℕ} (c : Data n)
    (D : Finset (Fin n)) (hc : c.Checked) (hs : DenseResidue.statusCheck c D = true)
    (hm : c.edges.toFinset.card=m) (hd : D.card=d) : DenseResidueSeed n m d := by
  obtain ⟨hD,hdeg⟩ := DenseResidue.status_sound c D hc hs
  refine ⟨c.graph,c.sound hc,?_,?_,hdeg⟩
  · rw [c.card_eq hc.uniform,hm]
  · unfold deficientCount
    rw [hD,hd]

theorem DenseResidueSeed.realized {n m d : ℕ} (h : DenseResidueSeed n m d) :
    ArbitraryRealized n m := by
  obtain ⟨E,hs,hm,_,_⟩ := h
  exact ⟨E,hs,hm⟩

theorem DenseResidueSeed.full {n m : ℕ} (h : DenseResidueSeed n m 0) :
    ∃ E : Hypergraph (Fin n), BergeSixStarSaturated E ∧ FullRank E ∧ E.card=m := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact ⟨E,hs,(fullRank_iff_deficientCount_zero E).mpr hd,hm⟩

#print axioms dense_residue_seed_of_checked
#print axioms DenseResidueSeed.realized
#print axioms DenseResidueSeed.full

end CampaignII.Berge
