import CampaignII.BergeParity

/-! The finite counting/parity assembly for deficit six. The local
structure hypotheses are separated so that their actual incidence proofs
can be checked in independently developed modules. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Four nested degree thresholds give a lower bound on the total defect. -/
theorem residual_degree_budget (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E)
    (Z : Finset V) (hZ : ∀ v ∈ Z, degree E v ≤ 9) :
    Z.card + (Z.filter (fun v => degree E v ≤ 8)).card +
      (Z.filter (fun v => degree E v ≤ 7)).card +
      (Z.filter (fun v => degree E v ≤ 6)).card ≤ totalDefect E := by
  classical
  calc
    _ = ∑ v ∈ Z, (1 + (if degree E v ≤ 8 then 1 else 0) +
        (if degree E v ≤ 7 then 1 else 0) +
        (if degree E v ≤ 6 then 1 else 0) : ℕ) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter]
      simp
    _ ≤ ∑ v ∈ Z, (10-degree E v) := by
      apply Finset.sum_le_sum
      intro v hv
      have h := hZ v hv
      split <;> split <;> split <;> omega
    _ ≤ totalDefect E := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem near_max_defect_bound (D m q : ℕ)
    (hsum : D+3*m=10*(6*q)) (hd : 20*q-6≤m) : D≤18 := by omega

/-- An abstract finite assembly of the local degree facts. Its hypotheses
are actual hypergraph incidence properties, not the target conclusion. -/
theorem first_six_deficits_zero_of_local (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ)
    (hn : Fintype.card V = 6*q) (hd : 20*q-6 ≤ E.card)
    (hcomp : totalDefect E ≤ 18 →
      ∃ r : ℕ, (highVertices E).card = 6*r)
    (hisolate : totalDefect E ≤ 18 →
      IsolatedSet E (Finset.univ \ highVertices E))
    (hwide : ∀ v, degree E v = 9 →
      ∃ u ∈ shadowNeighbors E v, 6 ≤ (shadowNeighbors E u).card)
    (hbound : ∀ u, degree E u ≤ 7 →
      ((shadowNeighbors E u).filter (fun v => degree E v = 9)).card ≤ 4)
    (hpair : ∀ u, degree E u = 7 → 6 ≤ (shadowNeighbors E u).card →
      2 ≤ ((shadowNeighbors E u).filter (fun v => degree E v ≤ 7)).card)
    (R : V → V → Prop) [DecidableRel R]
    (hR_symm : ∀ a b, R a b ↔ R b a)
    (hR_irr : ∀ a, ¬ R a a)
    (hR_shadow : ∀ a b, R a b → b ∈ shadowNeighbors E a)
    (hR_three : ∀ a, degree E a = 9 →
      ((shadowNeighbors E a).filter (R a)).card = 3)
    (hR_none : ∀ a, degree E a = 7 → 6 ≤ (shadowNeighbors E a).card →
      ∀ b, ¬ R a b) :
    E.card = 20*q := by
  classical
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  have hD : totalDefect E ≤ 18 := near_max_defect_bound _ _ _ hsum hd
  let H := highVertices E
  let Z : Finset V := Finset.univ \ H
  obtain ⟨r,hr⟩ := hcomp hD
  change H.card = 6*r at hr
  have hzsum : Z.card + H.card = 6*q := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    simpa [Z,hn] using h
  have hzle : Z.card ≤ totalDefect E := low_residual_card_le_defect E hs.1 hs.2.1
  have hzcases : Z.card = 0 ∨ Z.card = 6 ∨ Z.card = 12 ∨ Z.card = 18 := by omega
  have hi : IsolatedSet E Z := hisolate hD
  have hnine (v : V) (hv : v ∈ Z) : degree E v ≤ 9 := by
    have hle := degree_le_ten E hs.1 hs.2.1 v
    have hne : degree E v ≠ 10 := fun heq => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
    omega
  have hzsmall : Z.card ≠ 6 := by
    intro hz
    have hc := isolated_six_complete E hs Z (by omega) hi
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 Z hz hc v hv
    have h9 := hnine v hv
    omega
  by_cases hz0 : Z.card = 0
  · have hzempty : Z = ∅ := Finset.card_eq_zero.mp hz0
    have hdegrees : ∀ v : V, degree E v = 10 := by
      intro v
      by_cases heq : degree E v = 10
      · exact heq
      · have hm : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
          heq (Finset.mem_filter.mp h).2⟩
        simp [hzempty] at hm
    have hzero : totalDefect E = 0 := by simp [totalDefect,hdegrees]
    omega
  · let W := Z.filter (fun v => degree E v ≤ 8)
    let L := Z.filter (fun v => degree E v ≤ 7)
    let K := Z.filter (fun v => degree E v ≤ 6)
    let N := Z \ W
    let U := L.filter (fun v => 6 ≤ (shadowNeighbors E v).card)
    have hbudget : Z.card+W.card+L.card+K.card ≤ totalDefect E :=
      residual_degree_budget E hs.1 hs.2.1 Z hnine
    have hLW : L ⊆ W := by
      intro v hv
      obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
    have hLcard := Finset.card_le_card hLW
    have hUsub : U ⊆ L := Finset.filter_subset _ _
    have hUcard := Finset.card_le_card hUsub
    have hNsum : N.card+W.card=Z.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hNdeg (v : V) (hv : v ∈ N) : degree E v = 9 := by
      obtain ⟨hvZ,hvW⟩ := Finset.mem_sdiff.mp hv
      have hh := hnine v hvZ
      have hnot : ¬ degree E v ≤ 8 := fun h =>
        hvW (Finset.mem_filter.mpr ⟨hvZ,h⟩)
      omega
    have hshadowZ (v : V) (hv : v ∈ Z) :
        shadowNeighbors E v ⊆ Z := by
      intro u hu
      obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hu
      exact hi v hv e (Finset.mem_filter.mpr ⟨he,hve⟩) hue
    have hcover : N ⊆ U.biUnion (fun u =>
        (shadowNeighbors E u).filter (fun v => degree E v = 9)) := by
      intro v hv
      obtain ⟨u,hu,huwide⟩ := hwide v (hNdeg v hv)
      have huZ := hshadowZ v (Finset.mem_sdiff.mp hv).1 hu
      have hu7 : degree E u ≤ 7 := by
        by_cases h : degree E u ≤ 7
        · exact h
        · have h8 : 8 ≤ degree E u := by omega
          have h5 := high_degree_shadow_five E hs.1 hs.2.1 u h8
          exact False.elim (by rw [h5] at huwide; omega)
      have huL : u ∈ L := Finset.mem_filter.mpr ⟨huZ,hu7⟩
      have huU : u ∈ U := Finset.mem_filter.mpr ⟨huL,huwide⟩
      exact Finset.mem_biUnion.mpr ⟨u,huU,Finset.mem_filter.mpr
        ⟨(shadow_symmetric E v u).mp hu,hNdeg v hv⟩⟩
    have hNY : N.card ≤ 4*U.card := by
      calc
        _ ≤ (U.biUnion (fun u => (shadowNeighbors E u).filter
              (fun v => degree E v = 9))).card := Finset.card_le_card hcover
        _ ≤ ∑ u ∈ U, ((shadowNeighbors E u).filter
              (fun v => degree E v = 9)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U, (4:ℕ) := by
          apply Finset.sum_le_sum
          intro u hu
          exact hbound u (Finset.mem_filter.mp (hUsub hu)).2
        _ = _ := by simp [Nat.mul_comm]
    have hz12 : Z.card = 12 := by omega
    have hlcases : L.card = 2 ∨ L.card = 3 := by omega
    have hUeq : U = L := by
      apply Finset.eq_of_subset_of_card_le hUsub
      rcases hlcases with hh | hh <;> omega
    have hk0 : K.card = 0 := by
      rcases hlcases with hh | hh <;> omega
    have hL7 (v : V) (hv : v ∈ L) : degree E v = 7 := by
      have hvZ := (Finset.mem_filter.mp hv).1
      have hle := (Finset.mem_filter.mp hv).2
      have hnot : ¬ degree E v ≤ 6 := fun h => by
        have hm : v ∈ K := Finset.mem_filter.mpr ⟨hvZ,h⟩
        have hpos := Finset.card_pos.mpr ⟨v,hm⟩
        omega
      omega
    have hLwide (v : V) (hv : v ∈ L) : 6 ≤ (shadowNeighbors E v).card := by
      have hvU : v ∈ U := by rw [hUeq]; exact hv
      exact (Finset.mem_filter.mp hvU).2
    rcases hlcases with hl2 | hl3
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
      have htwo := hpair v (hL7 v hv) (hLwide v hv)
      have hsub : (shadowNeighbors E v).filter (fun u => degree E u ≤ 7) ⊆
          L.erase v := by
        intro u hu
        obtain ⟨huN,hu7⟩ := Finset.mem_filter.mp hu
        have huZ := hshadowZ v (Finset.mem_filter.mp hv).1 huN
        have hne : u ≠ v := fun h => not_mem_own_shadow E v (h ▸ huN)
        exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨huZ,hu7⟩⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv,hl2] at h
      omega
    · have hW3 : W.card = 3 := by omega
      have hWL : W = L := Finset.eq_of_subset_of_card_le hLW (by omega) |>.symm
      have hN9 : N.card = 9 := by omega
      have hNRel (v : V) (hv : v ∈ N) :
          N.filter (R v) = (shadowNeighbors E v).filter (R v) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_,hr⟩
          exact ⟨hR_shadow v u hr,hr⟩
        · rintro ⟨hu,hr⟩
          have huZ := hshadowZ v (Finset.mem_sdiff.mp hv).1 hu
          have huW : u ∉ W := by
            intro hm
            rw [hWL] at hm
            exact hR_none u (hL7 u hm) (hLwide u hm) v ((hR_symm v u).mp hr)
          exact ⟨Finset.mem_sdiff.mpr ⟨huZ,huW⟩,hr⟩
      obtain ⟨k,hk⟩ := symmetric_relation_even_degree_sum N R hR_symm hR_irr
      have hc : (∑ v ∈ N, (N.filter (R v)).card) = N.card*3 := by
        calc
          _ = ∑ _v ∈ N, (3:ℕ) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [hNRel v hv,hR_three v (hNdeg v hv)]
          _ = _ := by simp
      rw [hc,hN9] at hk
      omega

#print axioms residual_degree_budget
#print axioms first_six_deficits_zero_of_local
end CampaignII.Berge
