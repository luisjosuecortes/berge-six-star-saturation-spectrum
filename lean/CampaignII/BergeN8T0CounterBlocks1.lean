import CampaignII.BergeN8T0CounterData
namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def n8t0CounterRows24 : List CounterRow := [
CounterRow.stepY 138 (some 128) 127 14 9,
CounterRow.stepX 139 (some 129) 14 10,
CounterRow.stepY 139 (some 129) 128 14 10,
CounterRow.stepX 144 (some 134) 15 5,
CounterRow.stepX 145 (some 135) 15 6,
CounterRow.stepY 145 (some 135) 134 15 6,
CounterRow.stepX 146 (some 136) 15 7,
CounterRow.stepY 146 (some 136) 135 15 7,
CounterRow.stepX 147 (some 137) 15 8,
CounterRow.stepY 147 (some 137) 136 15 8,
CounterRow.stepX 148 (some 138) 15 9,
CounterRow.stepY 148 (some 138) 137 15 9,
CounterRow.stepX 149 (some 139) 15 10,
CounterRow.stepY 149 (some 139) 138 15 10,
CounterRow.stepX 154 (some 144) 16 5,
CounterRow.stepX 155 (some 145) 16 6
]
theorem n8t0_counter_check24 :
    n8t0CounterRows24.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B24 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B24.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows24.map CounterRow.clause =
      (n8t0B24.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows24
    n8t0_counter_check24
#print axioms n8t0_counter_B24

def n8t0CounterRows25 : List CounterRow := [
CounterRow.stepY 155 (some 145) 144 16 6,
CounterRow.stepX 156 (some 146) 16 7,
CounterRow.stepY 156 (some 146) 145 16 7,
CounterRow.stepX 157 (some 147) 16 8,
CounterRow.stepY 157 (some 147) 146 16 8,
CounterRow.stepX 158 (some 148) 16 9,
CounterRow.stepY 158 (some 148) 147 16 9,
CounterRow.stepX 159 (some 149) 16 10,
CounterRow.stepY 159 (some 149) 148 16 10,
CounterRow.stepX 164 (some 154) 17 5,
CounterRow.stepX 165 (some 155) 17 6,
CounterRow.stepY 165 (some 155) 154 17 6,
CounterRow.stepX 166 (some 156) 17 7,
CounterRow.stepY 166 (some 156) 155 17 7,
CounterRow.stepX 167 (some 157) 17 8,
CounterRow.stepY 167 (some 157) 156 17 8,
CounterRow.stepX 168 (some 158) 17 9,
CounterRow.stepY 168 (some 158) 157 17 9,
CounterRow.stepX 169 (some 159) 17 10,
CounterRow.stepY 169 (some 159) 158 17 10
]
theorem n8t0_counter_check25 :
    n8t0CounterRows25.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B25 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B25.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows25.map CounterRow.clause =
      (n8t0B25.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows25
    n8t0_counter_check25
#print axioms n8t0_counter_B25

def n8t0CounterRows26 : List CounterRow := [
CounterRow.stepX 174 (some 164) 18 5,
CounterRow.stepX 175 (some 165) 18 6,
CounterRow.stepY 175 (some 165) 164 18 6,
CounterRow.stepX 176 (some 166) 18 7,
CounterRow.stepY 176 (some 166) 165 18 7,
CounterRow.stepX 177 (some 167) 18 8,
CounterRow.stepY 177 (some 167) 166 18 8,
CounterRow.stepX 178 (some 168) 18 9,
CounterRow.stepY 178 (some 168) 167 18 9,
CounterRow.stepX 179 (some 169) 18 10,
CounterRow.stepY 179 (some 169) 168 18 10,
CounterRow.stepX 184 (some 174) 19 5,
CounterRow.stepX 185 (some 175) 19 6,
CounterRow.stepY 185 (some 175) 174 19 6,
CounterRow.stepX 186 (some 176) 19 7,
CounterRow.stepY 186 (some 176) 175 19 7,
CounterRow.stepX 187 (some 177) 19 8,
CounterRow.stepY 187 (some 177) 176 19 8,
CounterRow.stepX 188 (some 178) 19 9,
CounterRow.stepY 188 (some 178) 177 19 9
]
theorem n8t0_counter_check26 :
    n8t0CounterRows26.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B26 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B26.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows26.map CounterRow.clause =
      (n8t0B26.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows26
    n8t0_counter_check26
#print axioms n8t0_counter_B26

def n8t0CounterRows27 : List CounterRow := [
CounterRow.stepX 189 (some 179) 19 10,
CounterRow.stepY 189 (some 179) 178 19 10,
CounterRow.stepX 194 (some 184) 20 5,
CounterRow.stepX 195 (some 185) 20 6,
CounterRow.stepY 195 (some 185) 184 20 6,
CounterRow.stepX 196 (some 186) 20 7,
CounterRow.stepY 196 (some 186) 185 20 7,
CounterRow.stepX 197 (some 187) 20 8,
CounterRow.stepY 197 (some 187) 186 20 8,
CounterRow.stepX 198 (some 188) 20 9,
CounterRow.stepY 198 (some 188) 187 20 9,
CounterRow.stepX 199 (some 189) 20 10,
CounterRow.stepY 199 (some 189) 188 20 10,
CounterRow.stepX 204 (some 194) 21 5,
CounterRow.stepX 205 (some 195) 21 6,
CounterRow.stepY 205 (some 195) 194 21 6
]
theorem n8t0_counter_check27 :
    n8t0CounterRows27.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B27 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B27.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows27.map CounterRow.clause =
      (n8t0B27.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows27
    n8t0_counter_check27
#print axioms n8t0_counter_B27

def n8t0CounterRows28 : List CounterRow := [
CounterRow.stepX 206 (some 196) 21 7,
CounterRow.stepY 206 (some 196) 195 21 7,
CounterRow.stepX 207 (some 197) 21 8,
CounterRow.stepY 207 (some 197) 196 21 8,
CounterRow.stepX 208 (some 198) 21 9,
CounterRow.stepY 208 (some 198) 197 21 9,
CounterRow.stepX 209 (some 199) 21 10,
CounterRow.stepY 209 (some 199) 198 21 10,
CounterRow.stepX 215 (some 205) 22 6,
CounterRow.stepY 215 (some 205) 204 22 6,
CounterRow.stepX 216 (some 206) 22 7,
CounterRow.stepY 216 (some 206) 205 22 7,
CounterRow.stepX 217 (some 207) 22 8,
CounterRow.stepY 217 (some 207) 206 22 8,
CounterRow.stepX 218 (some 208) 22 9,
CounterRow.stepY 218 (some 208) 207 22 9,
CounterRow.stepX 219 (some 209) 22 10,
CounterRow.stepY 219 (some 209) 208 22 10
]
theorem n8t0_counter_check28 :
    n8t0CounterRows28.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B28 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B28.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows28.map CounterRow.clause =
      (n8t0B28.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows28
    n8t0_counter_check28
#print axioms n8t0_counter_B28

def n8t0CounterRows29 : List CounterRow := [
CounterRow.stepX 225 (some 215) 23 6,
CounterRow.stepX 226 (some 216) 23 7,
CounterRow.stepY 226 (some 216) 215 23 7,
CounterRow.stepX 227 (some 217) 23 8,
CounterRow.stepY 227 (some 217) 216 23 8,
CounterRow.stepX 228 (some 218) 23 9,
CounterRow.stepY 228 (some 218) 217 23 9,
CounterRow.stepX 229 (some 219) 23 10,
CounterRow.stepY 229 (some 219) 218 23 10,
CounterRow.stepY 236 (some 226) 225 24 7,
CounterRow.stepY 237 (some 227) 226 24 8,
CounterRow.stepX 238 (some 228) 24 9,
CounterRow.stepY 238 (some 228) 227 24 9,
CounterRow.stepX 239 (some 229) 24 10
]
theorem n8t0_counter_check29 :
    n8t0CounterRows29.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B29 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B29.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows29.map CounterRow.clause =
      (n8t0B29.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows29
    n8t0_counter_check29
#print axioms n8t0_counter_B29

end CampaignII.Berge.RUP
