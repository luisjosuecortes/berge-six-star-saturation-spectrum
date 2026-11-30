import CampaignII.BergeBlockNumeric

/-! Faster uniqueness certificates: only edges spanning different blocks
can contain a cross-block pair. Internal edges need no pair checks. -/
namespace CampaignII.Berge.BlockNumeric.Certificate

open Padding BlockCertificate Finset
variable {n : ℕ}

def externalB (c : Certificate n) (e : Code n) : Bool :=
  !(c.block e.1 == c.block e.2.1 && c.block e.2.1 == c.block e.2.2)

def fastUniqueCheck (c : Certificate n) : Bool :=
  let L := c.edges.filter c.externalB
  L.all fun e => L.all fun f =>
    (e == f) || decide (((vertices e).filter (fun u => hasB u f)).length ≤ 1)

private theorem external_of_cross (c : Certificate n) (e : Code n)
    (v u : Fin n) (hv : v ∈ decode e) (hu : u ∈ decode e)
    (hne : c.block v ≠ c.block u) : c.externalB e = true := by
  cases h : c.externalB e
  · have hh : c.block e.1 = c.block e.2.1 ∧ c.block e.2.1 = c.block e.2.2 := by
      simpa [externalB] using h
    exfalso
    rcases (mem_decode v e).mp hv with hv' | hv' | hv' <;>
      rcases (mem_decode u e).mp hu with hu' | hu' | hu' <;>
      exact hne (by simp [hv',hu',hh.1,hh.2])
  · rfl

theorem fastUnique_sound (c : Certificate n) (h : c.fastUniqueCheck = true) :
    CrossUnique c.graph c.block := by
  intro v u hne e he hv hu f hf hv' hu'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
  have ha' : a ∈ c.edges.filter c.externalB :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp ha, external_of_cross c a v u hv hu hne⟩
  have hb' : b ∈ c.edges.filter c.externalB :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hb, external_of_cross c b v u hv' hu' hne⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h a ha') b hb'
  simp only [Bool.or_eq_true] at hh
  rcases hh with heq | hc
  · exact congrArg decode (by simpa using heq : a = b)
  · let L := (vertices a).filter (fun x => hasB x b)
    have hlen : L.length ≤ 1 := of_decide_eq_true hc
    have hm (x : Fin n) (hx : x ∈ decode a) (hy : x ∈ decode b) : x ∈ L :=
      List.mem_filter.mpr ⟨(mem_vertices x a).mpr ((mem_decode x a).mp hx),
        (hasB_true x b).mpr ((mem_decode x b).mp hy)⟩
    have hvu : v ≠ u := fun h' => hne (congrArg c.block h')
    have hsub : ({v,u} : Finset (Fin n)) ⊆ L.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact List.mem_toFinset.mpr (hm v hv hv')
      · have hx' := Finset.mem_singleton.mp hx
        subst x
        exact List.mem_toFinset.mpr (hm u hu hu')
    have hcard := Finset.card_le_card hsub
    have hle := List.toFinset_card_le L
    simp [hvu] at hcard
    omega

structure FastExceptChecked (c : Certificate n) (D : Finset (Fin n)) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveExceptCheck D = true
  cross : c.crossCheck = true
  unique : c.fastUniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

structure FastChecked (c : Certificate n) : Prop where
  uniform : c.uniformCheck = true
  covers : c.coverCheck = true
  five : c.fiveCheck = true
  cross : c.crossCheck = true
  unique : c.fastUniqueCheck = true
  membership : c.membershipCheck = true
  coverage : c.insideCoverageCheck = true
  inside : c.insideValidCheck = true

theorem fast_sound_except (c : Certificate n) (D : Finset (Fin n))
    (hD : D.card ≤ 2) (h : c.FastExceptChecked D) :
    BergeSixStarSaturated c.graph ∧ FullExcept c.graph D := by
  have hfull := fullExcept_sound c D h.five
  exact ⟨saturated_of_local_except c.graph c.block D hD
    (uniform_sound c h.uniform) (free_sound c h.covers)
    hfull (fastUnique_sound c h.unique) (crossThird_sound c h.uniform h.cross)
    (inside_sound c h.membership h.coverage h.inside), hfull⟩

theorem fast_sound (c : Certificate n) (h : c.FastChecked) :
    BergeSixStarSaturated c.graph ∧ FullRank c.graph := by
  have hs := fast_sound_except c ∅ (by simp)
    ⟨h.uniform,h.covers,h.five,h.cross,h.unique,h.membership,h.coverage,h.inside⟩
  exact ⟨hs.1,fun v => hs.2 v (by simp)⟩

#print axioms fast_sound
#print axioms fast_sound_except
end CampaignII.Berge.BlockNumeric.Certificate
