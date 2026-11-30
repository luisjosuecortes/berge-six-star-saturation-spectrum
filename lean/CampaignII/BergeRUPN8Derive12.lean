import CampaignII.BergeRUPN8Derive11

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1348 : Clause := [(125, true), (11, true), (12, false)]
def n8t0H1348 : List Clause := [n8t0C1271, n8t0C1272, n8t0C1259, n8t0C1258, n8t0C1254, n8t0C1152, n8t0C0046, n8t0C0083, n8t0C0118, n8t0C0119, n8t0C0120, n8t0C0121, n8t0C0122, n8t0C0123, n8t0C0124, n8t0C0125, n8t0C0126, n8t0C0127, n8t0C0128, n8t0C1150, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0667, n8t0C0687, n8t0C1342, n8t0C0689, n8t0C0708, n8t0C1343, n8t0C0804, n8t0C0710, n8t0C0731, n8t0C0749, n8t0C0729, n8t0C1225, n8t0C0769, n8t0C0788, n8t0C0806, n8t0C1229, n8t0C1344, n8t0C0705, n8t0C0727, n8t0C0745, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0824, n8t0C0845, n8t0C0863, n8t0C1336, n8t0C1347, n8t0C0100, n8t0C0101, n8t0C0556, n8t0C1339, n8t0C0762, n8t0C0918, n8t0C0781, n8t0C0899, n8t0C0800, n8t0C0880, n8t0C0822, n8t0C0861, n8t0C0843]
theorem n8t0Check1348 : check n8t0C1348 n8t0H1348 = true := by rfl
theorem n8t0S1348 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1348.eval a = true := by
  have hh : CNF.eval a n8t0H1348 = true :=
    (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1272 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0120 a h) (n8t0_hint_cons (n8t0S0121 a h) (n8t0_hint_cons (n8t0S0122 a h) (n8t0_hint_cons (n8t0S0123 a h) (n8t0_hint_cons (n8t0S0124 a h) (n8t0_hint_cons (n8t0S0125 a h) (n8t0_hint_cons (n8t0S0126 a h) (n8t0_hint_cons (n8t0S0127 a h) (n8t0_hint_cons (n8t0S0128 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S1342 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S1343 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1229 a h) (n8t0_hint_cons (n8t0S1344 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S1336 a h) (n8t0_hint_cons (n8t0S1347 a h) (n8t0_hint_cons (n8t0S0100 a h) (n8t0_hint_cons (n8t0S0101 a h) (n8t0_hint_cons (n8t0S0556 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0843 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1348 n8t0H1348 n8t0Check1348 a hh2

def n8t0C1349 : Clause := [(94, false), (12, false)]
def n8t0H1349 : List Clause := [n8t0C1210, n8t0C1254, n8t0C0046, n8t0C0083, n8t0C0019, n8t0C0584, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0685, n8t0C0030, n8t0C0483, n8t0C0520, n8t0C0663, n8t0C0607, n8t0C0589, n8t0C0596, n8t0C0646, n8t0C0618, n8t0C0605, n8t0C0632, n8t0C0616]
theorem n8t0Check1349 : check n8t0C1349 n8t0H1349 = true := by rfl
theorem n8t0S1349 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1349.eval a = true := by
  have hh : CNF.eval a n8t0H1349 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0019 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0685 a h) (n8t0_hint_cons (n8t0S0030 a h) (n8t0_hint_cons (n8t0S0483 a h) (n8t0_hint_cons (n8t0S0520 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0632 a h) (n8t0_hint_cons (n8t0S0616 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1349 n8t0H1349 n8t0Check1349 a hh2

def n8t0C1350 : Clause := [(11, true), (12, false)]
def n8t0H1350 : List Clause := [n8t0C1254, n8t0C1258, n8t0C0118, n8t0C1349, n8t0C0083, n8t0C0667, n8t0C0046, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0687, n8t0C0706, n8t0C1348, n8t0C0703, n8t0C0743, n8t0C0725]
theorem n8t0Check1350 : check n8t0C1350 n8t0H1350 = true := by rfl
theorem n8t0S1350 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1350.eval a = true := by
  have hh : CNF.eval a n8t0H1350 = true :=
    (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S1349 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0706 a h) (n8t0_hint_cons (n8t0S1348 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0725 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1350 n8t0H1350 n8t0Check1350 a hh2

def n8t0C1351 : Clause := [(12, false)]
def n8t0H1351 : List Clause := [n8t0C1258, n8t0C1228, n8t0C1152, n8t0C1254, n8t0C1259, n8t0C1271, n8t0C1272, n8t0C0046, n8t0C0083, n8t0C0118, n8t0C0119, n8t0C0120, n8t0C0121, n8t0C0122, n8t0C0123, n8t0C0124, n8t0C0125, n8t0C0126, n8t0C0127, n8t0C0128, n8t0C1342, n8t0C1335, n8t0C0667, n8t0C0922, n8t0C0941, n8t0C1150, n8t0C0648, n8t0C0689, n8t0C0665, n8t0C0710, n8t0C0687, n8t0C0731, n8t0C0708, n8t0C0749, n8t0C0729, n8t0C1225, n8t0C1343, n8t0C0769, n8t0C0804, n8t0C0788, n8t0C0806, n8t0C1229, n8t0C1344, n8t0C1349, n8t0C0706, n8t0C0727, n8t0C0745, n8t0C1350, n8t0C0110, n8t0C0111, n8t0C0113, n8t0C0558, n8t0C0764, n8t0C0783, n8t0C0802, n8t0C0824, n8t0C0845, n8t0C0863, n8t0C1339, n8t0C0918, n8t0C0899, n8t0C1345, n8t0C0880, n8t0C0163, n8t0C0861, n8t0C0821, n8t0C0843]
theorem n8t0Check1351 : check n8t0C1351 n8t0H1351 = true := by rfl
theorem n8t0S1351 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1351.eval a = true := by
  have hh : CNF.eval a n8t0H1351 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1272 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0120 a h) (n8t0_hint_cons (n8t0S0121 a h) (n8t0_hint_cons (n8t0S0122 a h) (n8t0_hint_cons (n8t0S0123 a h) (n8t0_hint_cons (n8t0S0124 a h) (n8t0_hint_cons (n8t0S0125 a h) (n8t0_hint_cons (n8t0S0126 a h) (n8t0_hint_cons (n8t0S0127 a h) (n8t0_hint_cons (n8t0S0128 a h) (n8t0_hint_cons (n8t0S1342 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S1343 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1229 a h) (n8t0_hint_cons (n8t0S1344 a h) (n8t0_hint_cons (n8t0S1349 a h) (n8t0_hint_cons (n8t0S0706 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1350 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0558 a h) (n8t0_hint_cons (n8t0S0764 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1345 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0843 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1351 n8t0H1351 n8t0Check1351 a hh2

def n8t0C1352 : Clause := [(118, false)]
def n8t0H1352 : List Clause := [n8t0C1351, n8t0C1272, n8t0C0730]
theorem n8t0Check1352 : check n8t0C1352 n8t0H1352 = true := by rfl
theorem n8t0S1352 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1352.eval a = true := by
  have hh : CNF.eval a n8t0H1352 = true :=
    (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1272 a h) (n8t0_hint_cons (n8t0S0730 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1352 n8t0H1352 n8t0Check1352 a hh2

def n8t0C1353 : Clause := [(29, true), (289, true), (278, true), (267, true), (33, true), (32, true), (31, true)]
def n8t0H1353 : List Clause := [n8t0C1152, n8t0C1053, n8t0C1075, n8t0C1093, n8t0C1112, n8t0C1131, n8t0C1150, n8t0C1151, n8t0C0239, n8t0C1129, n8t0C1032, n8t0C1110, n8t0C1051, n8t0C1091, n8t0C1073]
theorem n8t0Check1353 : check n8t0C1353 n8t0H1353 = true := by rfl
theorem n8t0S1353 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1353.eval a = true := by
  have hh : CNF.eval a n8t0H1353 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S1075 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1151 a h) (n8t0_hint_cons (n8t0S0239 a h) (n8t0_hint_cons (n8t0S1129 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S1110 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S1091 a h) (n8t0_hint_cons (n8t0S1073 a h) (show CNF.eval a [] = true from rfl))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1353 n8t0H1353 n8t0Check1353 a hh2

def n8t0C1354 : Clause := [(289, true), (278, true), (31, true), (267, true), (33, true), (32, true)]
def n8t0H1354 : List Clause := [n8t0C1152, n8t0C1353, n8t0C0240, n8t0C0243, n8t0C1074, n8t0C1150, n8t0C1093, n8t0C1131, n8t0C1112]
theorem n8t0Check1354 : check n8t0C1354 n8t0H1354 = true := by rfl
theorem n8t0S1354 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1354.eval a = true := by
  have hh : CNF.eval a n8t0H1354 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1353 a h) (n8t0_hint_cons (n8t0S0240 a h) (n8t0_hint_cons (n8t0S0243 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1354 n8t0H1354 n8t0Check1354 a hh2

def n8t0C1355 : Clause := [(267, true), (279, true), (268, true), (33, true), (32, true), (31, true)]
def n8t0H1355 : List Clause := [n8t0C1035, n8t0C1056, n8t0C1354]
theorem n8t0Check1355 : check n8t0C1355 n8t0H1355 = true := by rfl
theorem n8t0S1355 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1355.eval a = true := by
  have hh : CNF.eval a n8t0H1355 = true :=
    (n8t0_hint_cons (n8t0S1035 a h) (n8t0_hint_cons (n8t0S1056 a h) (n8t0_hint_cons (n8t0S1354 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1355 n8t0H1355 n8t0Check1355 a hh2

def n8t0C1356 : Clause := [(22, true), (207, true), (166, true), (188, true), (136, true), (33, true), (32, true), (31, true), (27, true), (26, true), (25, true), (21, true), (20, true), (19, true)]
def n8t0H1356 : List Clause := [n8t0C1228, n8t0C1152, n8t0C0882, n8t0C0901, n8t0C0921, n8t0C0923, n8t0C0942, n8t0C0918, n8t0C1308, n8t0C0940, n8t0C0840, n8t0C0961, n8t0C0859, n8t0C0979, n8t0C0878, n8t0C0998, n8t0C0897, n8t0C1017, n8t0C0916, n8t0C0938, n8t0C0959, n8t0C0977, n8t0C0996, n8t0C1015, n8t0C1037, n8t0C1355, n8t0C1013, n8t0C0994, n8t0C0975, n8t0C0957, n8t0C0935, n8t0C0208, n8t0C0209, n8t0C0212, n8t0C1310, n8t0C1150, n8t0C1093, n8t0C1131, n8t0C1112]
theorem n8t0Check1356 : check n8t0C1356 n8t0H1356 = true := by rfl
theorem n8t0S1356 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1356.eval a = true := by
  have hh : CNF.eval a n8t0H1356 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0916 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S1037 a h) (n8t0_hint_cons (n8t0S1355 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0994 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S0935 a h) (n8t0_hint_cons (n8t0S0208 a h) (n8t0_hint_cons (n8t0S0209 a h) (n8t0_hint_cons (n8t0S0212 a h) (n8t0_hint_cons (n8t0S1310 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1356 n8t0H1356 n8t0Check1356 a hh2

def n8t0C1357 : Clause := [(16, true), (4, true), (3, true), (58, true), (93, true), (6, true), (188, true), (167, true), (145, true), (124, true), (13, true), (136, true), (37, true), (33, true), (32, true), (31, true), (27, true), (26, true), (25, true), (21, true), (20, true), (19, true), (15, true), (10, true), (9, true), (5, true)]
def n8t0H1357 : List Clause := [n8t0C1228, n8t0C1152, n8t0C1254, n8t0C1351, n8t0C0783, n8t0C0803, n8t0C0882, n8t0C0901, n8t0C0923, n8t0C0800, n8t0C0822, n8t0C0843, n8t0C0861, n8t0C0880, n8t0C0899, n8t0C0921, n8t0C0942, n8t0C1356, n8t0C0021, n8t0C0202, n8t0C0203, n8t0C0206, n8t0C0582, n8t0C1150, n8t0C0587, n8t0C1131, n8t0C0594, n8t0C1112, n8t0C0603, n8t0C1093, n8t0C0614, n8t0C0630, n8t0C0644, n8t0C0661, n8t0C0680, n8t0C0702, n8t0C0720, n8t0C0739, n8t0C0761, n8t0C0779, n8t0C0798, n8t0C0820, n8t0C0841, n8t0C0859, n8t0C0878, n8t0C0897, n8t0C0919, n8t0C0940, n8t0C0961, n8t0C1273, n8t0C0958, n8t0C0959, n8t0C0568, n8t0C0938, n8t0C0817, n8t0C0917, n8t0C0839, n8t0C0895, n8t0C0857, n8t0C0876]
theorem n8t0Check1357 : check n8t0C1357 n8t0H1357 = true := by rfl
theorem n8t0S1357 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1357.eval a = true := by
  have hh : CNF.eval a n8t0H1357 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0021 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0206 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0603 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0614 a h) (n8t0_hint_cons (n8t0S0630 a h) (n8t0_hint_cons (n8t0S0644 a h) (n8t0_hint_cons (n8t0S0661 a h) (n8t0_hint_cons (n8t0S0680 a h) (n8t0_hint_cons (n8t0S0702 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0820 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0568 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0839 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0876 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1357 n8t0H1357 n8t0Check1357 a hh2

def n8t0C1358 : Clause := [(16, false), (188, true), (167, true), (156, true), (136, true), (33, true), (32, true), (31, true), (27, true), (26, true), (25, true), (21, true), (20, true), (19, true)]
def n8t0H1358 : List Clause := [n8t0C1228, n8t0C1152, n8t0C0882, n8t0C0901, n8t0C0923, n8t0C0151, n8t0C0152, n8t0C0153, n8t0C0154, n8t0C0157, n8t0C0158, n8t0C0162, n8t0C0821, n8t0C1356, n8t0C0941, n8t0C1150, n8t0C0899, n8t0C1345]
theorem n8t0Check1358 : check n8t0C1358 n8t0H1358 = true := by rfl
theorem n8t0S1358 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1358.eval a = true := by
  have hh : CNF.eval a n8t0H1358 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0151 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0154 a h) (n8t0_hint_cons (n8t0S0157 a h) (n8t0_hint_cons (n8t0S0158 a h) (n8t0_hint_cons (n8t0S0162 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1345 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1358 n8t0H1358 n8t0Check1358 a hh2

def n8t0C1359 : Clause := [(4, false), (229, true), (22, false), (218, true), (207, true), (166, true), (155, true), (16, true), (124, true), (11, false)]
def n8t0H1359 : List Clause := [n8t0C1152, n8t0C0108, n8t0C0109, n8t0C0110, n8t0C0111, n8t0C0113, n8t0C0114, n8t0C0202, n8t0C0203, n8t0C0115, n8t0C0116, n8t0C0117, n8t0C0206, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C0524, n8t0C0760, n8t0C0779, n8t0C0798, n8t0C0820, n8t0C0841, n8t0C0534, n8t0C0859, n8t0C0817, n8t0C0878, n8t0C0839, n8t0C0897, n8t0C0857, n8t0C0919, n8t0C0876, n8t0C0940, n8t0C0895, n8t0C0961, n8t0C0917, n8t0C1273, n8t0C0938, n8t0C0959]
theorem n8t0Check1359 : check n8t0C1359 n8t0H1359 = true := by rfl
theorem n8t0S1359 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1359.eval a = true := by
  have hh : CNF.eval a n8t0H1359 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0114 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0115 a h) (n8t0_hint_cons (n8t0S0116 a h) (n8t0_hint_cons (n8t0S0117 a h) (n8t0_hint_cons (n8t0S0206 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0524 a h) (n8t0_hint_cons (n8t0S0760 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0820 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0534 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0839 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0959 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1359 n8t0H1359 n8t0Check1359 a hh2

#print axioms n8t0S1359
end CampaignII.Berge.RUP
