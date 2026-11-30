import CampaignII.BergeBlockCertificate
import Mathlib.Data.List.FinRange

/-! Finite reflection of the block-local certificates. The traversals use
only existing edges, vertex-indexed covers/five-witnesses, and triples
inside a single block. No all-missing-triples witness table is needed. -/

namespace CampaignII.Berge.BlockBoolean

open Padding BlockCertificate Finset

structure Certificate (n : ℕ) where
  edges : List (Finset (Fin n))
  block : Fin n → Fin n
  blockSet : Fin n → Finset (Fin n)
  leaves : Fin n → Finset (Fin n)
  exceptions : Fin n → Hypergraph (Fin n)
  five : Fin n → FiveWitness (Fin n)
  inside : List (Finset (Fin n) × StarWitness (Fin n))

namespace Certificate

variable {n : ℕ}

def graph (c : Certificate n) : Hypergraph (Fin n) := c.edges.toFinset

def uniformCheck (c : Certificate n) : Bool :=
  c.edges.all fun e => decide (e.card = 3)

def coverCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun v =>
    decide ((c.leaves v).card + (c.exceptions v).card ≤ 5) &&
    c.edges.all (fun e => decide
      (v ∈ e → e ∈ c.exceptions v ∨ e ⊆ insert v (c.leaves v)))

private instance (E : Hypergraph (Fin n)) (v : Fin n) (w : FiveWitness (Fin n)) :
    Decidable (w.Valid E v) := by
  unfold FiveWitness.Valid Function.Injective
  infer_instance

def fiveCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun v => decide ((c.five v).Valid c.graph v)

/-- Every existing triple is either internal or meets three distinct blocks. -/
def crossCheck (c : Certificate n) : Bool :=
  c.edges.all fun e => decide
    ((e.image c.block).card = 1 ∨ (e.image c.block).card = 3)

/-- Any distinct existing edges can intersect in vertices of at most one
block; this is exactly the cross-pair uniqueness needed for leaf exchange. -/
def uniqueCheck (c : Certificate n) : Bool :=
  c.edges.all fun e => c.edges.all fun f =>
    decide (e = f ∨ ((e ∩ f).image c.block).card ≤ 1)

def membershipCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun v => decide (v ∈ c.blockSet (c.block v))

def insideCoverageCheck (c : Certificate n) : Bool :=
  (List.finRange n).all fun b =>
    decide ((c.blockSet b).powersetCard 3 \ c.graph ⊆
      (c.inside.map Prod.fst).toFinset)

def insideValidCheck (c : Certificate n) : Bool :=
  c.inside.all fun p => decide (p.2.ValidAfter c.graph p.1)

structure Checked (c : Certificate n) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveCheck = true
  cross : c.crossCheck = true
  unique : c.uniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

theorem uniform_sound (c : Certificate n) (h : c.uniformCheck = true) :
    ThreeUniform c.graph := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_toFinset.mp he))

private theorem cover_row (c : Certificate n) (h : c.coverCheck = true) (v : Fin n) :
    (c.leaves v).card + (c.exceptions v).card ≤ 5 ∧
      ∀ e ∈ c.graph, v ∈ e → e ∈ c.exceptions v ∨ e ⊆ insert v (c.leaves v) := by
  have hv := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h v (List.mem_finRange v))
  refine ⟨of_decide_eq_true hv.1, ?_⟩
  intro e he
  exact of_decide_eq_true
    (List.all_eq_true.mp hv.2 e (List.mem_toFinset.mp he))

theorem free_sound (c : Certificate n) (h : c.coverCheck = true) :
    ¬ HasBergeSixStar c.graph := by
  apply free_of_covers c.graph c.leaves c.exceptions
    (fun v => (cover_row c h v).1)
  intro v e he hv u hu hne
  rcases (cover_row c h v).2 e he hv with ht | hs
  · exact Or.inr ht
  · exact Or.inl ((Finset.mem_insert.mp (hs hu)).resolve_left hne)

theorem fullRank_sound (c : Certificate n) (h : c.fiveCheck = true) :
    FullRank c.graph := by
  intro v
  exact ⟨c.five v, of_decide_eq_true
    (List.all_eq_true.mp h v (List.mem_finRange v))⟩

private theorem two_blocks_le (c : Certificate n) (e : Finset (Fin n))
    (v u : Fin n) (hv : v ∈ e) (hu : u ∈ e)
    (hne : c.block v ≠ c.block u) : 2 ≤ (e.image c.block).card := by
  have hsub : ({c.block v,c.block u} : Finset (Fin n)) ⊆ e.image c.block := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact Finset.mem_image_of_mem c.block hv
    · have hx' := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_image_of_mem c.block hu
  have h := Finset.card_le_card hsub
  simpa [hne] using h

theorem crossUnique_sound (c : Certificate n) (h : c.uniqueCheck = true) :
    CrossUnique c.graph c.block := by
  intro v u hne e he hv hu f hf hv' hu'
  have h' : e = f ∨ ((e ∩ f).image c.block).card ≤ 1 :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h e (List.mem_toFinset.mp he)) f (List.mem_toFinset.mp hf))
  rcases h' with h' | h'
  · exact h'
  · have hc := two_blocks_le c (e ∩ f) v u
      (Finset.mem_inter.mpr ⟨hv,hv'⟩) (Finset.mem_inter.mpr ⟨hu,hu'⟩) hne
    omega

theorem crossThird_sound (c : Certificate n) (hu : c.uniformCheck = true)
    (h : c.crossCheck = true) : CrossThird c.graph c.block := by
  intro v u hne e he hv he'
  have hecard := uniform_sound c hu e he
  have himg : (e.image c.block).card = 1 ∨ (e.image c.block).card = 3 :=
    of_decide_eq_true (List.all_eq_true.mp h e (List.mem_toFinset.mp he))
  have hc := two_blocks_le c e v u hv he' hne
  have h3 : (e.image c.block).card = 3 := by rcases himg with hh | hh <;> omega
  have hinj : Set.InjOn c.block (↑e : Set (Fin n)) :=
    Finset.card_image_iff.mp (h3.trans hecard.symm)
  have hvu : v ≠ u := fun h => hne (congrArg c.block h)
  have hm : u ∈ e.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvu,he'⟩
  have hcard : ((e.erase v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hm,Finset.card_erase_of_mem hv,hecard]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp
    (show 0 < ((e.erase v).erase u).card by omega)
  obtain ⟨htu,ht⟩ := Finset.mem_erase.mp ht
  obtain ⟨htv,ht⟩ := Finset.mem_erase.mp ht
  refine ⟨t,ht,htv,htu,?_⟩
  intro hh
  exact htv (hinj hv ht hh).symm

theorem inside_sound (c : Certificate n) (hm : c.membershipCheck = true)
    (hc : c.insideCoverageCheck = true) (hw : c.insideValidCheck = true)
    (e : Finset (Fin n)) (hcard : e.card = 3) (hne : e ∉ c.graph)
    (hsame : ∀ v ∈ e, ∀ u ∈ e, c.block v = c.block u) :
    HasBergeSixStar (insert e c.graph) := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hsub : e ⊆ c.blockSet (c.block v) := by
    intro u hu
    have hu' : u ∈ c.blockSet (c.block u) := of_decide_eq_true
      (List.all_eq_true.mp hm u (List.mem_finRange u))
    rw [hsame u hu v hv] at hu'
    exact hu'
  have hloc : e ∈ (c.blockSet (c.block v)).powersetCard 3 \ c.graph :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub,hcard⟩,hne⟩
  have hcov : (c.blockSet (c.block v)).powersetCard 3 \ c.graph ⊆
      (c.inside.map Prod.fst).toFinset := of_decide_eq_true
    (List.all_eq_true.mp hc (c.block v) (List.mem_finRange (c.block v)))
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcov hloc))
  have hpw : p.2.ValidAfter c.graph p.1 :=
    of_decide_eq_true (List.all_eq_true.mp hw p hp)
  refine ⟨p.2,(valid_insert_iff c.graph e p.2).mpr ?_⟩
  simpa only [heq] using hpw

/-- All the checks imply saturation and full rank of the literal hypergraph.
This is independent of the process used to obtain the finite rows. -/
theorem sound (c : Certificate n) (h : c.Checked) :
    BergeSixStarSaturated c.graph ∧ FullRank c.graph := by
  have hfull := fullRank_sound c h.five
  exact ⟨saturated_of_local c.graph c.block (uniform_sound c h.uniform)
    (free_sound c h.covers) hfull (crossUnique_sound c h.unique)
    (crossThird_sound c h.uniform h.cross)
    (inside_sound c h.membership h.coverage h.inside), hfull⟩

#print axioms sound

end Certificate
end CampaignII.Berge.BlockBoolean
