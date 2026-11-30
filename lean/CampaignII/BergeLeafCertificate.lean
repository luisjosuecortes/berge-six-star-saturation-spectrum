import CampaignII.BergeBlockNumeric

/-! Compact finite certificates for arbitrary small triple systems.
A five-witness avoiding u at v certifies every missing triple containing
v and u. Only triples whose ordered pairs are all blocked need checking.
No assumption about a block decomposition is needed. -/
namespace CampaignII.Berge.LeafCertificate

open BlockNumeric Padding Finset
variable {n : ℕ}

structure Data (n : ℕ) where
  edges : List (Code n)
  leaves : Fin n → List (Fin n)
  exceptions : Fin n → List (Code n)
  witnesses : Fin n → List (Witness n 5)
  bad : Fin n → List (Fin n)

namespace Data

def base (c : Data n) : BlockNumeric.Certificate n where
  edges := c.edges
  block := id
  blockSet := fun v => [v]
  leaves := c.leaves
  exceptions := c.exceptions
  five := fun v => ⟨fun _ => v, fun _ => (v,v,v)⟩
  inside := []

def graph (c : Data n) : Hypergraph (Fin n) := c.base.graph

def uniformCheck (c : Data n) : Bool := c.base.uniformCheck

def coverCheck (c : Data n) : Bool := c.base.coverCheck

def witnessCheck (c : Data n) : Bool :=
  (List.finRange n).all fun v => (c.witnesses v).all fun w => w.check c.edges none v

def avoidsB (w : Witness n 5) (u : Fin n) : Bool :=
  (List.finRange 5).all fun i => !(w.leaf i == u)

def safeCheck (c : Data n) : Bool :=
  (List.finRange n).all fun v => (List.finRange n).all fun u =>
    (c.bad v).contains u || (c.witnesses v).any (fun w => avoidsB w u)

/-- Only triples all six of whose ordered pairs are blocked can fail
the leaf-avoidance argument. Enumerate them using the bad lists. -/
def blockedCheck (c : Data n) : Bool :=
  (List.finRange n).all fun v =>
    (c.bad v).all fun a => (c.bad v).all fun b =>
      !decide (Sorted (v,a,b)) ||
      !((c.bad a).contains v && (c.bad a).contains b &&
        (c.bad b).contains v && (c.bad b).contains a) ||
      c.edges.contains (v,a,b)

structure Checked (c : Data n) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  witnesses : c.witnessCheck = true
  safe : c.safeCheck = true
  blocked : c.blockedCheck = true

theorem card_eq (c : Data n) (h : c.uniformCheck = true) :
    c.graph.card = c.edges.toFinset.card := c.base.card_eq h

theorem safe_insertion (c : Data n) (hw : c.witnessCheck = true)
    (hs : c.safeCheck = true) (v u : Fin n)
    (hne : u ≠ v) (hu : u ∉ c.bad v) (e : Finset (Fin n))
    (hm : e ∉ c.graph) (hv : v ∈ e) (hue : u ∈ e) :
    HasBergeSixStar (insert e c.graph) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp hs v (List.mem_finRange v)) u (List.mem_finRange u)
  have hf : (c.bad v).contains u = false := by simp [hu]
  rw [hf,Bool.false_or] at h
  obtain ⟨w,hwmem,havoid⟩ := List.any_eq_true.mp h
  have hwcheck := List.all_eq_true.mp
    (List.all_eq_true.mp hw v (List.mem_finRange v)) w hwmem
  obtain ⟨hl,he,hr⟩ := w.checked c.edges none v hwcheck
  let w' : FiveWitness (Fin n) := ⟨w.leaf,fun i => decode (w.edge i)⟩
  have hvalid : w'.Valid c.graph v := by
    refine ⟨hl,he,?_⟩
    intro i
    obtain ⟨hni,hmi,hvi,hui⟩ := hr i
    refine ⟨hni,?_,hvi,hui⟩
    rcases hmi with hmi | hmi
    · cases hmi
    · exact Finset.mem_image_of_mem decode (List.mem_toFinset.mpr hmi)
  have ha : ∀ i, u ≠ w'.leaf i := by
    intro i heq
    have hi := List.all_eq_true.mp havoid i (List.mem_finRange i)
    change (!(w.leaf i == u)) = true at hi
    change u = w.leaf i at heq
    rw [← heq] at hi
    simp at hi
  exact extend_five c.graph v u e w' hvalid hne ha hm hv hue

theorem sound (c : Data n) (h : c.Checked) : BergeSixStarSaturated c.graph := by
  refine ⟨c.base.uniform_sound h.uniform,c.base.free_sound h.covers,?_⟩
  intro e he hm
  obtain ⟨f,hf,rfl⟩ := exists_sorted_code e he
  rcases f with ⟨v,a,b⟩
  have hva : v < a := hf.1
  have hab : a < b := hf.2
  have hvb := lt_trans hva hab
  by_contra hn
  have hb (x y : Fin n) (hx : x ∈ decode (v,a,b)) (hy : y ∈ decode (v,a,b))
      (hxy : y ≠ x) : y ∈ c.bad x := by
    by_contra hnot
    exact hn (safe_insertion c h.witnesses h.safe x y hxy hnot _ hm hx hy)
  have hv : v ∈ decode (v,a,b) := by simp [Has]
  have ha : a ∈ decode (v,a,b) := by simp [Has]
  have hb' : b ∈ decode (v,a,b) := by simp [Has]
  have h1 := hb v a hv ha (ne_of_gt hva)
  have h2 := hb v b hv hb' (ne_of_gt hvb)
  have h3 := hb a v ha hv (ne_of_lt hva)
  have h4 := hb a b ha hb' (ne_of_gt hab)
  have h5 := hb b v hb' hv (ne_of_lt hvb)
  have h6 := hb b a hb' ha (ne_of_lt hab)
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h.blocked v (List.mem_finRange v)) a h1)
    b h2
  have hmem : (v,a,b) ∈ c.edges := by
    simpa [hf,h3,h4,h5,h6] using hc
  exact hm (Finset.mem_image_of_mem decode (List.mem_toFinset.mpr hmem))

/-- Full rank on a prescribed vertex set follows from the same checked
five-witness lists. -/
theorem fullRank_of_nonempty (c : Data n) (h : c.witnessCheck = true)
    (hn : ∀ v, ∃ w, w ∈ c.witnesses v) : FullRank c.graph := by
  intro v
  obtain ⟨w,hw⟩ := hn v
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp h v (List.mem_finRange v)) w hw
  exact w.five_sound c.edges v hc

#print axioms sound
#print axioms fullRank_of_nonempty

end Data
end CampaignII.Berge.LeafCertificate
