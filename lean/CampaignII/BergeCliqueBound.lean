import CampaignII.BergeLocalBlockObstruction

/-! Pairwise incompatibility cover certificates for the literal finite
obstructions. Each conflicting pair has an independently checked forbidden
mask contained in the fixed selected set plus that pair. A cover of the
remaining candidates by k such groups proves that at most k can be selected.
No assumption about a graph-coloring or search algorithm is used. -/
namespace CampaignII.Berge.LocalObstruction
open Finset BlockNumeric

structure CliqueGroup where
  mask : ℕ
  witnesses : List ℕ

def groupPairs (N G : ℕ) : List (Fin N × Fin N) :=
  (maskBits N G).flatMap fun i =>
    ((maskBits N G).filter fun j => i.val < j.val).map fun j => (i,j)

theorem mem_groupPairs {N G : ℕ} (i j : Fin N)
    (hi : i ∈ maskSet N G) (hj : j ∈ maskSet N G) (hlt : i.val < j.val) :
    (i,j) ∈ groupPairs N G := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_toFinset.mp hi,?_⟩
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
    ⟨List.mem_toFinset.mp hj,decide_eq_true hlt⟩,rfl⟩

def pairRowsCheck {n N : ℕ} (rules : Array (Rule n)) (I : ℕ) :
    List (Fin N × Fin N) → List ℕ → Bool
  | [], [] => true
  | (i,j)::ps, k::ks =>
    match rules[k]? with
    | none => false
    | some r => decide (r.mask &&& (I ||| 2^i.val ||| 2^j.val) = r.mask) &&
        pairRowsCheck rules I ps ks
  | _, _ => false

theorem pairRows_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I : ℕ)
    (hI : maskSet N I ⊆ F) (ps : List (Fin N × Fin N)) (ks : List ℕ)
    (hc : pairRowsCheck rules I ps ks=true) :
    ∀ p ∈ ps, ¬ (p.1 ∈ F ∧ p.2 ∈ F) := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    cases ks with
    | nil => simp [pairRowsCheck] at hc
    | cons k ks =>
      simp only [pairRowsCheck] at hc
      split at hc
      · contradiction
      · rename_i r hr
        obtain ⟨hc1,hc2⟩ := Bool.and_eq_true_iff.mp hc
        have hmask : (r.mask &&& (I ||| 2^i.val ||| 2^j.val)) = r.mask :=
          of_decide_eq_true hc1
        have hrmem : r ∈ rules.toList := by
          simpa using Array.mem_of_getElem? hr
        have hrc := List.all_eq_true.mp hrules r hrmem
        intro p hp hboth
        rcases List.mem_cons.mp hp with he|ht
        · subst p
          apply rule_sound codes hinj F hF r hrc
          intro v hv
          rcases (mem_mask_union v).mp (maskSubset_sound hmask hv) with h|h
          · rcases (mem_mask_union v).mp h with h|h
            · exact hI h
            · exact (Fin.ext ((mem_mask_singleton v).mp h)) ▸ hboth.1
          · exact (Fin.ext ((mem_mask_singleton v).mp h)) ▸ hboth.2
        · exact ih ks hc2 p ht hboth

def CliqueGroup.check {n : ℕ} (N : ℕ) (rules : Array (Rule n))
    (I : ℕ) (g : CliqueGroup) : Bool :=
  pairRowsCheck rules I (groupPairs N g.mask) g.witnesses

theorem clique_group_card {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I : ℕ) (hI : maskSet N I ⊆ F)
    (g : CliqueGroup) (hg : g.check N rules I = true) :
    (F ∩ maskSet N g.mask).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiF,hiG⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjF,hjG⟩ := Finset.mem_inter.mp hj
  by_contra hn
  have hv : i.val ≠ j.val := fun h => hn (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt|hlt
  · exact pairRows_sound codes hinj rules hrules F hF I hI _ _ hg
      (i,j) (mem_groupPairs i j hiG hjG hlt) ⟨hiF,hjF⟩
  · exact pairRows_sound codes hinj rules hrules F hF I hI _ _ hg
      (j,i) (mem_groupPairs j i hjG hiG hlt) ⟨hjF,hiF⟩

def cliqueCoverMask : List CliqueGroup → ℕ
  | [] => 0
  | g::gs => g.mask ||| cliqueCoverMask gs

theorem clique_cover_card {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I : ℕ) (hI : maskSet N I ⊆ F)
    (gs : List CliqueGroup) (hc : gs.all (fun g => g.check N rules I)=true) :
    (F ∩ maskSet N (cliqueCoverMask gs)).card ≤ gs.length := by
  induction gs with
  | nil =>
    have hz : maskSet N 0 = ∅ := by ext i; simp
    simp [cliqueCoverMask,hz]
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hc
    have he : F ∩ maskSet N (cliqueCoverMask (g::gs)) =
        (F ∩ maskSet N g.mask) ∪ (F ∩ maskSet N (cliqueCoverMask gs)) := by
      ext i
      simp only [cliqueCoverMask,Finset.mem_inter,Finset.mem_union,mem_mask_union]
      tauto
    rw [he]
    have hsum := Finset.card_union_le (F ∩ maskSet N g.mask)
      (F ∩ maskSet N (cliqueCoverMask gs))
    have hg' := clique_group_card codes hinj rules hrules F hF I hI g hg
    have ht' := ih ht
    simp only [List.length_cons]
    omega

def cliqueBoundCheck {n : ℕ} (N m : ℕ) (rules : Array (Rule n))
    (I B : ℕ) (gs : List CliqueGroup) : Bool :=
  decide (maskCount N I+gs.length<m) &&
  decide (B &&& cliqueCoverMask gs=B) &&
  gs.all (fun g => g.check N rules I)

theorem clique_bound_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I B : ℕ)
    (hI : maskSet N I ⊆ F) (hB : F ⊆ maskSet N (I ||| B))
    (gs : List CliqueGroup) (hc : cliqueBoundCheck N m rules I B gs=true) : False := by
  obtain ⟨hc12,hc3⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hc1,hc2⟩ := Bool.and_eq_true_iff.mp hc12
  have hb : maskSet N B ⊆ maskSet N (cliqueCoverMask gs) :=
    maskSubset_sound (of_decide_eq_true hc2)
  have hcov : F ⊆ maskSet N I ∪ (F ∩ maskSet N (cliqueCoverMask gs)) := by
    intro i hi
    rcases (mem_mask_union i).mp (hB hi) with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,hb h⟩)
  have hsum := (Finset.card_le_card hcov).trans
    (Finset.card_union_le _ _)
  rw [hF.1,← maskCount_eq] at hsum
  have hcap := clique_cover_card codes hinj rules hrules F hF I hI gs hc3
  have hlt : maskCount N I+gs.length<m := of_decide_eq_true hc1
  omega

/-- A branch certificate can end in an ordinary cardinality leaf or in
a clique-cover upper bound. The actual branch remains exhaustive. -/
inductive CliqueTree where
  | leaf (rows : List (ℕ×ℕ))
  | clique (rows : List (ℕ×ℕ)) (groups : List CliqueGroup)
  | split (rows : List (ℕ×ℕ)) (i : ℕ) (yes no : CliqueTree)

def cliqueTreeCheck {n : ℕ} (N m : ℕ) (rules : Array (Rule n)) (I A : ℕ) :
    CliqueTree → Bool
  | .leaf rows => match prune rules I A rows with
      | none => false
      | some B => decide (maskCount N (I ||| B)<m)
  | .clique rows gs => match prune rules I A rows with
      | none => false
      | some B => cliqueBoundCheck N m rules I B gs
  | .split rows i yes no => match prune rules I A rows with
      | none => false
      | some B => decide (i<N) &&
          (cliqueTreeCheck N m rules (I ||| 2^i) (maskDrop B i) yes &&
           cliqueTreeCheck N m rules I (maskDrop B i) no)

theorem clique_tree_sound {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i))) (rules : Array (Rule n))
    (hrules : rulesCheck codes cap rules=true) (F : Finset (Fin N))
    (hF : StarFreeModel codes cap m F) (I A : ℕ) (t : CliqueTree)
    (hI : maskSet N I ⊆ F) (hA : F ⊆ maskSet N (I ||| A))
    (hc : cliqueTreeCheck N m rules I A t=true) : False := by
  induction t generalizing I A with
  | leaf rows =>
    simp only [cliqueTreeCheck] at hc
    split at hc
    · contradiction
    · rename_i B hB
      have hsub := prune_sound codes hinj rules hrules F hF I A B rows hI hA hB
      have hcard := Finset.card_le_card hsub
      rw [hF.1,← maskCount_eq] at hcard
      exact (not_lt_of_ge hcard) (of_decide_eq_true hc)
  | clique rows gs =>
    simp only [cliqueTreeCheck] at hc
    split at hc
    · contradiction
    · rename_i B hB
      exact clique_bound_sound codes hinj rules hrules F hF I B hI
        (prune_sound codes hinj rules hrules F hF I A B rows hI hA hB) gs hc
  | split rows i yes no ihy ihn =>
    simp only [cliqueTreeCheck] at hc
    split at hc
    · contradiction
    · rename_i B hB
      have hsub := prune_sound codes hinj rules hrules F hF I A B rows hI hA hB
      obtain ⟨hi,hc⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp hc
      let j : Fin N := ⟨i,of_decide_eq_true hi⟩
      by_cases hj : j ∈ F
      · apply ihy (I ||| 2^i) (maskDrop B i) _ _ hy
        · intro v hv
          rcases (mem_mask_union v).mp hv with h | h
          · exact hI h
          · have he : v=j := Fin.ext ((mem_mask_singleton v).mp h)
            exact he ▸ hj
        · intro v hv
          apply (mem_mask_union v).mpr
          rcases (mem_mask_union v).mp (hsub hv) with h | h
          · exact Or.inl ((mem_mask_union v).mpr (Or.inl h))
          · by_cases he : v.val=i
            · exact Or.inl ((mem_mask_union v).mpr (Or.inr ((mem_mask_singleton v).mpr he)))
            · exact Or.inr ((mem_mask_drop v).mpr ⟨h,he⟩)
      · apply ihn I (maskDrop B i) hI _ hn
        intro v hv
        apply (mem_mask_union v).mpr
        rcases (mem_mask_union v).mp (hsub hv) with h | h
        · exact Or.inl h
        · exact Or.inr ((mem_mask_drop v).mpr ⟨h,fun he => by
            have h' : v=j := Fin.ext he
            exact hj (h' ▸ hv)⟩)

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.pairRows_sound
#print axioms CampaignII.Berge.LocalObstruction.clique_group_card
#print axioms CampaignII.Berge.LocalObstruction.clique_cover_card
#print axioms CampaignII.Berge.LocalObstruction.clique_bound_sound
#print axioms CampaignII.Berge.LocalObstruction.clique_tree_sound
