import CampaignII.BergeCanonicalRootMaskBase
namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
theorem root8_mask_spokes (t : Fin 3) :
    indexGraph subtree8Codes (maskSet 56 (rootMask8 t)) =
      rootSpokes (by decide : 6≤8) t := by
  fin_cases t <;> decide +kernel

theorem root9_mask_spokes (t : Fin 3) :
    indexGraph root9Codes (maskSet 84 (rootMask9 t)) =
      rootSpokes (by decide : 6≤9) t := by
  fin_cases t <;> decide +kernel

theorem root8_mask_optional :
    indexGraph subtree8Codes (maskSet 56 rootOptionalMask8) =
      rootOptional (by decide : 6≤8) := by decide +kernel

theorem root9_mask_optional :
    indexGraph root9Codes (maskSet 84 rootOptionalMask9) =
      rootOptional (by decide : 6≤9) := by decide +kernel

/-- Every literal saturated (8,19) target induces an actual index model
in one of the three exact roots read by the existing certificate. -/
theorem small_target8_exact_masks (E : Hypergraph (Fin 8))
    (hs : BergeSixStarSaturated E) (he : E.card=19) :
    ∃ t : Fin 3, ∃ F : Finset (Fin 56),
      StarFreeModel subtree8Codes (rootCap t) 19 F ∧
      maskSet 56 (rootMask8 t)⊆F ∧
      F⊆maskSet 56 (rootMask8 t ||| rootOptionalMask8) := by
  have ht : SmallTarget E := Or.inl ⟨by simp,he⟩
  obtain ⟨t,G,hg,hc,_,_,hcap,hI,hA⟩ :=
    small_target_root_normalized (by decide : 6≤8) E hs ht
  refine ⟨t,root_model_of_literal subtree8Codes subtree8Codes_inj G (hc.trans he)
    hg.2.1 hcap (rootMask8 t) rootOptionalMask8 ?_ ?_⟩
  · rwa [root8_mask_spokes]
  · rwa [root_index_union,root8_mask_spokes,root8_mask_optional]

/-- Every literal saturated (9,22) target induces an actual index model
in one of the three exact roots read by the existing certificate. -/
theorem small_target9_exact_masks (E : Hypergraph (Fin 9))
    (hs : BergeSixStarSaturated E) (he : E.card=22) :
    ∃ t : Fin 3, ∃ F : Finset (Fin 84),
      StarFreeModel root9Codes (rootCap t) 22 F ∧
      maskSet 84 (rootMask9 t)⊆F ∧
      F⊆maskSet 84 (rootMask9 t ||| rootOptionalMask9) := by
  have ht : SmallTarget E := Or.inr ⟨by simp,he⟩
  obtain ⟨t,G,hg,hc,_,_,hcap,hI,hA⟩ :=
    small_target_root_normalized (by decide : 6≤9) E hs ht
  refine ⟨t,root_model_of_literal root9Codes root9Codes_inj G (hc.trans he)
    hg.2.1 hcap (rootMask9 t) rootOptionalMask9 ?_ ?_⟩
  · rwa [root9_mask_spokes]
  · rwa [root_index_union,root9_mask_spokes,root9_mask_optional]

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.root8_mask_spokes
#print axioms CampaignII.Berge.LocalObstruction.root9_mask_spokes
#print axioms CampaignII.Berge.LocalObstruction.root8_mask_optional
#print axioms CampaignII.Berge.LocalObstruction.root9_mask_optional
#print axioms CampaignII.Berge.LocalObstruction.small_target8_exact_masks
#print axioms CampaignII.Berge.LocalObstruction.small_target9_exact_masks
