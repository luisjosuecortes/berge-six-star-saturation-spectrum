import CampaignII.BergeN8T0CounterData
namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def n8t0CounterRows18 : List CounterRow := [
CounterRow.stepX 35 none 0 1,
CounterRow.stepX 36 (some 35) 1 1,
CounterRow.stepX 37 none 1 2,
CounterRow.stepY 37 none 35 1 2,
CounterRow.stepX 38 (some 36) 2 1,
CounterRow.stepX 39 (some 37) 2 2,
CounterRow.stepY 39 (some 37) 36 2 2,
CounterRow.stepX 40 none 2 3,
CounterRow.stepY 40 none 37 2 3,
CounterRow.stepX 41 (some 38) 3 1,
CounterRow.stepX 42 (some 39) 3 2,
CounterRow.stepY 42 (some 39) 38 3 2,
CounterRow.stepX 43 (some 40) 3 3,
CounterRow.stepY 43 (some 40) 39 3 3,
CounterRow.stepX 44 none 3 4,
CounterRow.stepY 44 none 40 3 4,
CounterRow.stepX 45 (some 41) 4 1,
CounterRow.stepX 46 (some 42) 4 2,
CounterRow.stepX 47 (some 43) 4 3,
CounterRow.stepY 47 (some 43) 42 4 3,
CounterRow.stepX 48 (some 44) 4 4,
CounterRow.stepY 48 (some 44) 43 4 4,
CounterRow.stepX 49 none 4 5,
CounterRow.stepY 49 none 44 4 5,
CounterRow.stepX 51 (some 46) 5 2,
CounterRow.stepY 51 (some 46) 45 5 2,
CounterRow.stepX 52 (some 47) 5 3,
CounterRow.stepY 52 (some 47) 46 5 3,
CounterRow.stepX 53 (some 48) 5 4,
CounterRow.stepY 53 (some 48) 47 5 4
]
theorem n8t0_counter_check18 :
    n8t0CounterRows18.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B18 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B18.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows18.map CounterRow.clause =
      (n8t0B18.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows18
    n8t0_counter_check18
#print axioms n8t0_counter_B18

def n8t0CounterRows19 : List CounterRow := [
CounterRow.stepX 54 (some 49) 5 5,
CounterRow.stepY 54 (some 49) 48 5 5,
CounterRow.stepX 55 none 5 6,
CounterRow.stepY 55 none 49 5 6,
CounterRow.stepX 57 (some 51) 6 2,
CounterRow.stepX 58 (some 52) 6 3,
CounterRow.stepY 58 (some 52) 51 6 3,
CounterRow.stepX 59 (some 53) 6 4,
CounterRow.stepY 59 (some 53) 52 6 4,
CounterRow.stepX 60 (some 54) 6 5,
CounterRow.stepY 60 (some 54) 53 6 5,
CounterRow.stepX 61 (some 55) 6 6,
CounterRow.stepY 61 (some 55) 54 6 6,
CounterRow.stepX 62 none 6 7,
CounterRow.stepY 62 none 55 6 7,
CounterRow.stepX 64 (some 57) 7 2,
CounterRow.stepX 65 (some 58) 7 3,
CounterRow.stepY 65 (some 58) 57 7 3,
CounterRow.stepX 66 (some 59) 7 4,
CounterRow.stepY 66 (some 59) 58 7 4,
CounterRow.stepX 67 (some 60) 7 5,
CounterRow.stepY 67 (some 60) 59 7 5,
CounterRow.stepX 68 (some 61) 7 6,
CounterRow.stepY 68 (some 61) 60 7 6,
CounterRow.stepX 69 (some 62) 7 7,
CounterRow.stepY 69 (some 62) 61 7 7,
CounterRow.stepX 70 none 7 8,
CounterRow.stepY 70 none 62 7 8
]
theorem n8t0_counter_check19 :
    n8t0CounterRows19.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B19 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B19.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows19.map CounterRow.clause =
      (n8t0B19.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows19
    n8t0_counter_check19
#print axioms n8t0_counter_B19

def n8t0CounterRows20 : List CounterRow := [
CounterRow.stepX 73 (some 65) 8 3,
CounterRow.stepY 73 (some 65) 64 8 3,
CounterRow.stepX 74 (some 66) 8 4,
CounterRow.stepY 74 (some 66) 65 8 4,
CounterRow.stepX 75 (some 67) 8 5,
CounterRow.stepY 75 (some 67) 66 8 5,
CounterRow.stepX 76 (some 68) 8 6,
CounterRow.stepY 76 (some 68) 67 8 6,
CounterRow.stepX 77 (some 69) 8 7,
CounterRow.stepY 77 (some 69) 68 8 7,
CounterRow.stepX 78 (some 70) 8 8,
CounterRow.stepY 78 (some 70) 69 8 8,
CounterRow.stepX 79 none 8 9,
CounterRow.stepY 79 none 70 8 9,
CounterRow.stepX 82 (some 73) 9 3,
CounterRow.stepX 83 (some 74) 9 4,
CounterRow.stepY 83 (some 74) 73 9 4,
CounterRow.stepX 84 (some 75) 9 5,
CounterRow.stepY 84 (some 75) 74 9 5,
CounterRow.stepX 85 (some 76) 9 6,
CounterRow.stepY 85 (some 76) 75 9 6,
CounterRow.stepX 86 (some 77) 9 7,
CounterRow.stepY 86 (some 77) 76 9 7,
CounterRow.stepX 87 (some 78) 9 8,
CounterRow.stepY 87 (some 78) 77 9 8
]
theorem n8t0_counter_check20 :
    n8t0CounterRows20.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B20 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B20.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows20.map CounterRow.clause =
      (n8t0B20.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows20
    n8t0_counter_check20
#print axioms n8t0_counter_B20

def n8t0CounterRows21 : List CounterRow := [
CounterRow.stepX 88 (some 79) 9 9,
CounterRow.stepY 88 (some 79) 78 9 9,
CounterRow.stepY 89 none 79 9 10,
CounterRow.stepX 92 (some 82) 10 3,
CounterRow.stepX 93 (some 83) 10 4,
CounterRow.stepY 93 (some 83) 82 10 4,
CounterRow.stepX 94 (some 84) 10 5,
CounterRow.stepY 94 (some 84) 83 10 5,
CounterRow.stepX 95 (some 85) 10 6,
CounterRow.stepY 95 (some 85) 84 10 6,
CounterRow.stepX 96 (some 86) 10 7,
CounterRow.stepY 96 (some 86) 85 10 7,
CounterRow.stepX 97 (some 87) 10 8,
CounterRow.stepY 97 (some 87) 86 10 8,
CounterRow.stepX 98 (some 88) 10 9,
CounterRow.stepY 98 (some 88) 87 10 9,
CounterRow.stepX 99 (some 89) 10 10,
CounterRow.stepY 99 (some 89) 88 10 10,
CounterRow.stepX 102 (some 92) 11 3,
CounterRow.stepX 103 (some 93) 11 4,
CounterRow.stepY 103 (some 93) 92 11 4,
CounterRow.stepX 104 (some 94) 11 5,
CounterRow.stepY 104 (some 94) 93 11 5
]
theorem n8t0_counter_check21 :
    n8t0CounterRows21.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B21 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B21.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows21.map CounterRow.clause =
      (n8t0B21.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows21
    n8t0_counter_check21
#print axioms n8t0_counter_B21

def n8t0CounterRows22 : List CounterRow := [
CounterRow.stepX 105 (some 95) 11 6,
CounterRow.stepY 105 (some 95) 94 11 6,
CounterRow.stepX 106 (some 96) 11 7,
CounterRow.stepY 106 (some 96) 95 11 7,
CounterRow.stepX 107 (some 97) 11 8,
CounterRow.stepY 107 (some 97) 96 11 8,
CounterRow.stepX 108 (some 98) 11 9,
CounterRow.stepY 108 (some 98) 97 11 9,
CounterRow.stepX 109 (some 99) 11 10,
CounterRow.stepY 109 (some 99) 98 11 10,
CounterRow.stepX 113 (some 103) 12 4,
CounterRow.stepY 113 (some 103) 102 12 4,
CounterRow.stepX 114 (some 104) 12 5,
CounterRow.stepY 114 (some 104) 103 12 5,
CounterRow.stepX 115 (some 105) 12 6,
CounterRow.stepY 115 (some 105) 104 12 6,
CounterRow.stepX 116 (some 106) 12 7,
CounterRow.stepY 116 (some 106) 105 12 7,
CounterRow.stepX 117 (some 107) 12 8,
CounterRow.stepY 117 (some 107) 106 12 8,
CounterRow.stepX 118 (some 108) 12 9,
CounterRow.stepY 118 (some 108) 107 12 9,
CounterRow.stepX 119 (some 109) 12 10,
CounterRow.stepY 119 (some 109) 108 12 10
]
theorem n8t0_counter_check22 :
    n8t0CounterRows22.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B22 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B22.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows22.map CounterRow.clause =
      (n8t0B22.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows22
    n8t0_counter_check22
#print axioms n8t0_counter_B22

def n8t0CounterRows23 : List CounterRow := [
CounterRow.stepX 123 (some 113) 13 4,
CounterRow.stepX 124 (some 114) 13 5,
CounterRow.stepY 124 (some 114) 113 13 5,
CounterRow.stepX 125 (some 115) 13 6,
CounterRow.stepY 125 (some 115) 114 13 6,
CounterRow.stepX 126 (some 116) 13 7,
CounterRow.stepY 126 (some 116) 115 13 7,
CounterRow.stepX 127 (some 117) 13 8,
CounterRow.stepY 127 (some 117) 116 13 8,
CounterRow.stepX 128 (some 118) 13 9,
CounterRow.stepY 128 (some 118) 117 13 9,
CounterRow.stepX 129 (some 119) 13 10,
CounterRow.stepY 129 (some 119) 118 13 10,
CounterRow.stepX 134 (some 124) 14 5,
CounterRow.stepY 134 (some 124) 123 14 5,
CounterRow.stepX 135 (some 125) 14 6,
CounterRow.stepY 135 (some 125) 124 14 6,
CounterRow.stepX 136 (some 126) 14 7,
CounterRow.stepY 136 (some 126) 125 14 7,
CounterRow.stepX 137 (some 127) 14 8,
CounterRow.stepY 137 (some 127) 126 14 8,
CounterRow.stepX 138 (some 128) 14 9
]
theorem n8t0_counter_check23 :
    n8t0CounterRows23.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B23 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B23.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows23.map CounterRow.clause =
      (n8t0B23.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows23
    n8t0_counter_check23
#print axioms n8t0_counter_B23

end CampaignII.Berge.RUP
