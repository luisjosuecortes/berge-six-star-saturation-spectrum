import CampaignII.BergeRUPN8Root
import CampaignII.BergeRUPN8Forbidden
import CampaignII.BergeN8T0CounterBlocks0
import CampaignII.BergeN8T0CounterBlocks1
import CampaignII.BergeN8T0CounterBlocks2
import CampaignII.BergeRUPTaggedBlocks
import CampaignII.BergeLocalObstructionChunks

/-! End-to-end literal obstruction for the eight-vertex, degree-nine
canonical root. All retained input clauses and the entire RUP derivation
are checked in Lean. -/
namespace CampaignII.Berge.RUP
open Std.Sat Finset LocalObstruction
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem n8t0_excluded : Excluded subtree8Codes 9 19 39374 72057594035830784 := by
  intro F hF hI hA
  let a := optionalAssignment 21 35 F
  let b := counterAssignment 35 n8t0CounterStates a
  have hk : 10 ≤ prefixCount a 35 := by
    change 10 ≤ prefixCount (optionalAssignment 21 35 F) 35
    rw [n8t0_optional_count F hF.1 hI hA]
  have ha : ∀ v < 35, b v = optionalAssignment 21 35 F v := by
    intro v hv
    exact counterAssignment_edge 35 n8t0CounterStates a v hv
  have hSat : CNF.eval b n8t0CoreCNF = true := by
    unfold n8t0CoreCNF
    apply tagged_blocks_eval
    intro c hc
    simp only [n8t0InputBlocks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n8t0ForbiddenB00_sat F hF hI b ha
    · exact n8t0ForbiddenB01_sat F hF hI b ha
    · exact n8t0ForbiddenB02_sat F hF hI b ha
    · exact n8t0ForbiddenB03_sat F hF hI b ha
    · exact n8t0ForbiddenB04_sat F hF hI b ha
    · exact n8t0ForbiddenB05_sat F hF hI b ha
    · exact n8t0ForbiddenB06_sat F hF hI b ha
    · exact n8t0ForbiddenB07_sat F hF hI b ha
    · exact n8t0ForbiddenB08_sat F hF hI b ha
    · exact n8t0ForbiddenB09_sat F hF hI b ha
    · exact n8t0ForbiddenB10_sat F hF hI b ha
    · exact n8t0ForbiddenB11_sat F hF hI b ha
    · exact n8t0ForbiddenB12_sat F hF hI b ha
    · exact n8t0ForbiddenB13_sat F hF hI b ha
    · exact n8t0ForbiddenB14_sat F hF hI b ha
    · exact n8t0ForbiddenB15_sat F hF hI b ha
    · exact n8t0ForbiddenB16_sat F hF hI b ha
    · exact n8t0ForbiddenB17_sat F hF hI b ha
    · exact n8t0_counter_B18 a hk
    · exact n8t0_counter_B19 a hk
    · exact n8t0_counter_B20 a hk
    · exact n8t0_counter_B21 a hk
    · exact n8t0_counter_B22 a hk
    · exact n8t0_counter_B23 a hk
    · exact n8t0_counter_B24 a hk
    · exact n8t0_counter_B25 a hk
    · exact n8t0_counter_B26 a hk
    · exact n8t0_counter_B27 a hk
    · exact n8t0_counter_B28 a hk
    · exact n8t0_counter_B29 a hk
    · exact n8t0_counter_B30 a hk
    · exact n8t0_counter_B31 a hk
    · exact n8t0_counter_B32 a hk
    · exact n8t0_counter_B33 a hk
    · exact n8t0_counter_B34 a hk
    · exact n8t0_counter_B35 a hk
  have hu := n8t0_core_unsat b
  rw [hSat] at hu
  contradiction

theorem n8t0_literal_impossible (E : Hypergraph (Fin 8))
    (hm : E.card=19) (hfree : ¬ HasBergeSixStar E)
    (hcap : ∀ v, degree E v ≤ 9)
    (hI : indexGraph subtree8Codes (maskSet 56 39374) ⊆ E)
    (hA : E ⊆ indexGraph subtree8Codes (maskSet 56 (39374 ||| 72057594035830784))) :
    False :=
  excluded_literal subtree8Codes subtree8Codes_inj _ _ n8t0_excluded E hm hfree hcap hI hA

end CampaignII.Berge.RUP
#print axioms CampaignII.Berge.RUP.n8t0_excluded
#print axioms CampaignII.Berge.RUP.n8t0_literal_impossible
