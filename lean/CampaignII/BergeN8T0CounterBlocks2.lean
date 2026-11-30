import CampaignII.BergeN8T0CounterData
namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def n8t0CounterRows30 : List CounterRow := [
CounterRow.stepY 239 (some 229) 228 24 10,
CounterRow.stepX 246 (some 236) 25 7,
CounterRow.stepX 247 (some 237) 25 8,
CounterRow.stepX 248 (some 238) 25 9,
CounterRow.stepY 248 (some 238) 237 25 9,
CounterRow.stepX 249 (some 239) 25 10,
CounterRow.stepY 249 (some 239) 238 25 10,
CounterRow.stepX 256 (some 246) 26 7
]
theorem n8t0_counter_check30 :
    n8t0CounterRows30.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B30 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B30.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows30.map CounterRow.clause =
      (n8t0B30.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows30
    n8t0_counter_check30
#print axioms n8t0_counter_B30

def n8t0CounterRows31 : List CounterRow := [
CounterRow.stepX 257 (some 247) 26 8,
CounterRow.stepX 258 (some 248) 26 9,
CounterRow.stepY 258 (some 248) 247 26 9,
CounterRow.stepX 259 (some 249) 26 10,
CounterRow.stepY 259 (some 249) 248 26 10,
CounterRow.stepX 266 (some 256) 27 7,
CounterRow.stepX 267 (some 257) 27 8,
CounterRow.stepX 268 (some 258) 27 9,
CounterRow.stepY 268 (some 258) 257 27 9,
CounterRow.stepX 269 (some 259) 27 10,
CounterRow.stepY 269 (some 259) 258 27 10
]
theorem n8t0_counter_check31 :
    n8t0CounterRows31.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B31 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B31.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows31.map CounterRow.clause =
      (n8t0B31.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows31
    n8t0_counter_check31
#print axioms n8t0_counter_B31

def n8t0CounterRows32 : List CounterRow := [
CounterRow.stepX 276 (some 266) 28 7,
CounterRow.stepX 277 (some 267) 28 8,
CounterRow.stepX 278 (some 268) 28 9,
CounterRow.stepY 278 (some 268) 267 28 9,
CounterRow.stepX 279 (some 269) 28 10,
CounterRow.stepY 279 (some 269) 268 28 10,
CounterRow.stepX 286 (some 276) 29 7,
CounterRow.stepX 287 (some 277) 29 8,
CounterRow.stepX 288 (some 278) 29 9,
CounterRow.stepY 288 (some 278) 277 29 9,
CounterRow.stepX 289 (some 279) 29 10,
CounterRow.stepY 289 (some 279) 278 29 10
]
theorem n8t0_counter_check32 :
    n8t0CounterRows32.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B32 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B32.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows32.map CounterRow.clause =
      (n8t0B32.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows32
    n8t0_counter_check32
#print axioms n8t0_counter_B32

def n8t0CounterRows33 : List CounterRow := [
CounterRow.stepX 297 (some 287) 30 8,
CounterRow.stepY 297 (some 287) 286 30 8,
CounterRow.stepX 298 (some 288) 30 9,
CounterRow.stepY 298 (some 288) 287 30 9,
CounterRow.stepX 299 (some 289) 30 10,
CounterRow.stepY 299 (some 289) 288 30 10
]
theorem n8t0_counter_check33 :
    n8t0CounterRows33.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B33 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B33.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows33.map CounterRow.clause =
      (n8t0B33.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows33
    n8t0_counter_check33
#print axioms n8t0_counter_B33

def n8t0CounterRows34 : List CounterRow := [
CounterRow.stepX 307 (some 297) 31 8,
CounterRow.stepX 308 (some 298) 31 9,
CounterRow.stepX 309 (some 299) 31 10,
CounterRow.stepY 309 (some 299) 298 31 10,
CounterRow.stepX 317 (some 307) 32 8,
CounterRow.stepX 318 (some 308) 32 9,
CounterRow.stepX 319 (some 309) 32 10,
CounterRow.stepY 319 (some 309) 308 32 10
]
theorem n8t0_counter_check34 :
    n8t0CounterRows34.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B34 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B34.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows34.map CounterRow.clause =
      (n8t0B34.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows34
    n8t0_counter_check34
#print axioms n8t0_counter_B34

def n8t0CounterRows35 : List CounterRow := [
CounterRow.stepX 328 (some 318) 33 9,
CounterRow.stepY 328 (some 318) 317 33 9,
CounterRow.stepX 329 (some 319) 33 10,
CounterRow.stepY 329 (some 319) 318 33 10,
CounterRow.stepX 339 (some 329) 34 10,
CounterRow.stepY 339 (some 329) 328 34 10,
CounterRow.goal 339
]
theorem n8t0_counter_check35 :
    n8t0CounterRows35.all (fun r => decide (r.Valid 35 10 n8t0CounterStates)) = true := by rfl

theorem n8t0_counter_B35 (a : Nat → Bool) (hk : 10 ≤ prefixCount a 35) :
    CNF.eval (counterAssignment 35 n8t0CounterStates a)
      ((n8t0B35.filter Prod.fst).map Prod.snd) = true := by
  rw [← show n8t0CounterRows35.map CounterRow.clause =
      (n8t0B35.filter Prod.fst).map Prod.snd from rfl]
  exact counterRows_sound 35 10 n8t0CounterStates a hk n8t0CounterRows35
    n8t0_counter_check35
#print axioms n8t0_counter_B35

end CampaignII.Berge.RUP
