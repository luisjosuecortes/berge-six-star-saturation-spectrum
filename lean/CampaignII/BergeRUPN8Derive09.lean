import CampaignII.BergeRUPN8Derive08

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1309 : Clause := [(9, false), (11, true), (21, true), (19, true), (217, true), (22, true)]
def n8t0H1309 : List Clause := [n8t0C1228, n8t0C1152, n8t0C0922, n8t0C0081, n8t0C0083, n8t0C0084, n8t0C0085, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C1220, n8t0C0941, n8t0C0937, n8t0C1150, n8t0C0863, n8t0C1131, n8t0C0882, n8t0C1112, n8t0C0901, n8t0C1093, n8t0C0920, n8t0C0940, n8t0C0961, n8t0C0959, n8t0C1273]
theorem n8t0Check1309 : check n8t0C1309 n8t0H1309 = true := by rfl
theorem n8t0S1309 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1309.eval a = true := by
  have hh : CNF.eval a n8t0H1309 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1273 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1309 n8t0H1309 n8t0Check1309 a hh2

def n8t0C1310 : Clause := [(20, true), (228, true), (299, false), (136, true), (188, true), (27, true), (28, true), (29, true), (26, true), (21, true), (19, true), (217, true), (18, true), (22, true)]
def n8t0H1310 : List Clause := [n8t0C1228, n8t0C0922, n8t0C0882, n8t0C0901, n8t0C0920, n8t0C0942, n8t0C0961, n8t0C1273, n8t0C0959, n8t0C0937, n8t0C0938, n8t0C0154, n8t0C0207, n8t0C0916, n8t0C0979, n8t0C0897, n8t0C0998, n8t0C0878, n8t0C1017, n8t0C0859, n8t0C1036, n8t0C0840, n8t0C1055, n8t0C1074, n8t0C0147, n8t0C0169, n8t0C0783, n8t0C0821, n8t0C0802]
theorem n8t0Check1310 : check n8t0C1310 n8t0H1310 = true := by rfl
theorem n8t0S1310 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1310.eval a = true := by
  have hh : CNF.eval a n8t0H1310 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0154 a h) (n8t0_hint_cons (n8t0S0207 a h) (n8t0_hint_cons (n8t0S0916 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0147 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0802 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1310 n8t0H1310 n8t0Check1310 a hh2

def n8t0C1311 : Clause := [(228, true), (299, false), (12, true), (13, true), (188, true), (27, true), (28, true), (29, true), (26, true), (10, true), (11, true), (21, true), (19, true), (217, true), (18, true), (22, true)]
def n8t0H1311 : List Clause := [n8t0C1271, n8t0C1258, n8t0C1259, n8t0C1228, n8t0C0922, n8t0C1309, n8t0C0667, n8t0C0689, n8t0C0707, n8t0C0686, n8t0C0705, n8t0C0727, n8t0C0745, n8t0C0724, n8t0C0743, n8t0C0765, n8t0C0709, n8t0C0729, n8t0C1225, n8t0C0767, n8t0C0786, n8t0C1310, n8t0C0141, n8t0C0783, n8t0C0805, n8t0C1269, n8t0C0861, n8t0C1232, n8t0C0920, n8t0C0942, n8t0C0961, n8t0C1273, n8t0C0958, n8t0C0959, n8t0C0565, n8t0C0562, n8t0C0802, n8t0C0821, n8t0C0840, n8t0C1292, n8t0C1276]
theorem n8t0Check1311 : check n8t0C1311 n8t0H1311 = true := by rfl
theorem n8t0S1311 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1311.eval a = true := by
  have hh : CNF.eval a n8t0H1311 = true :=
    (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1310 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0565 a h) (n8t0_hint_cons (n8t0S0562 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1292 a h) (n8t0_hint_cons (n8t0S1276 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1311 n8t0H1311 n8t0Check1311 a hh2

def n8t0C1312 : Clause := [(208, false), (147, true), (136, true), (12, true), (13, true), (188, true), (10, true), (11, true), (19, true)]
def n8t0H1312 : List Clause := [n8t0C1232, n8t0C1234, n8t0C0861, n8t0C0783, n8t0C0805, n8t0C1269]
theorem n8t0Check1312 : check n8t0C1312 n8t0H1312 = true := by rfl
theorem n8t0S1312 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1312.eval a = true := by
  have hh : CNF.eval a n8t0H1312 = true :=
    (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S1234 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1312 n8t0H1312 n8t0Check1312 a hh2

def n8t0C1313 : Clause := [(20, false), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (239, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (146, true), (15, true), (19, true), (22, true)]
def n8t0H1313 : List Clause := [n8t0C1210, n8t0C1206, n8t0C1152, n8t0C1254, n8t0C1309, n8t0C1308, n8t0C0034, n8t0C0189, n8t0C0192, n8t0C0193, n8t0C0194, n8t0C0607, n8t0C0979, n8t0C1093, n8t0C0621, n8t0C0998, n8t0C1112, n8t0C1017, n8t0C1131, n8t0C1299, n8t0C1150, n8t0C1151, n8t0C0802, n8t0C0059, n8t0C0212, n8t0C1129, n8t0C0618, n8t0C0937, n8t0C1110, n8t0C0634, n8t0C0959, n8t0C1091, n8t0C0648, n8t0C0977, n8t0C0665, n8t0C0996, n8t0C0684, n8t0C1015, n8t0C0703, n8t0C1034, n8t0C0722, n8t0C1053, n8t0C0741, n8t0C1072, n8t0C1073, n8t0C0763, n8t0C0169, n8t0C1051, n8t0C0781, n8t0C0821, n8t0C1032, n8t0C0800, n8t0C0840, n8t0C1013, n8t0C0819, n8t0C0859, n8t0C0994, n8t0C0838, n8t0C0975, n8t0C0857, n8t0C0957, n8t0C0879, n8t0C0935, n8t0C0897, n8t0C0916]
theorem n8t0Check1313 : check n8t0C1313 n8t0H1313 = true := by rfl
theorem n8t0S1313 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1313.eval a = true := by
  have hh : CNF.eval a n8t0H1313 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0189 a h) (n8t0_hint_cons (n8t0S0192 a h) (n8t0_hint_cons (n8t0S0193 a h) (n8t0_hint_cons (n8t0S0194 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1299 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1151 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0059 a h) (n8t0_hint_cons (n8t0S0212 a h) (n8t0_hint_cons (n8t0S1129 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1110 a h) (n8t0_hint_cons (n8t0S0634 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1091 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S1072 a h) (n8t0_hint_cons (n8t0S1073 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0994 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S0879 a h) (n8t0_hint_cons (n8t0S0935 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0916 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1313 n8t0H1313 n8t0Check1313 a hh2

def n8t0C1314 : Clause := [(25, true), (288, true), (237, true), (23, true), (16, true), (17, true), (216, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true), (22, true)]
def n8t0H1314 : List Clause := [n8t0C1206, n8t0C1254, n8t0C1152, n8t0C1309, n8t0C1308, n8t0C0935, n8t0C1242, n8t0C0975, n8t0C0056, n8t0C0070, n8t0C0994, n8t0C0620, n8t0C0633, n8t0C1013, n8t0C0648, n8t0C1032, n8t0C0665, n8t0C1051, n8t0C0684, n8t0C1073, n8t0C0703, n8t0C1094, n8t0C1241, n8t0C0722, n8t0C1240, n8t0C0741, n8t0C1150, n8t0C1151, n8t0C0763, n8t0C0246, n8t0C0248, n8t0C0781, n8t0C1091, n8t0C0800, n8t0C1110, n8t0C0819, n8t0C1130, n8t0C0838, n8t0C1108, n8t0C0857, n8t0C1089, n8t0C0876, n8t0C1071, n8t0C0895, n8t0C1049, n8t0C0914, n8t0C1030, n8t0C0933, n8t0C1011, n8t0C0955, n8t0C0992, n8t0C0973]
theorem n8t0Check1314 : check n8t0C1314 n8t0H1314 = true := by rfl
theorem n8t0S1314 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1314.eval a = true := by
  have hh : CNF.eval a n8t0H1314 = true :=
    (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S0935 a h) (n8t0_hint_cons (n8t0S1242 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S0994 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S1073 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S1094 a h) (n8t0_hint_cons (n8t0S1241 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S1240 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1151 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0246 a h) (n8t0_hint_cons (n8t0S0248 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S1091 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S1110 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S1130 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S1108 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S1089 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S1071 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S1049 a h) (n8t0_hint_cons (n8t0S0914 a h) (n8t0_hint_cons (n8t0S1030 a h) (n8t0_hint_cons (n8t0S0933 a h) (n8t0_hint_cons (n8t0S1011 a h) (n8t0_hint_cons (n8t0S0955 a h) (n8t0_hint_cons (n8t0S0992 a h) (n8t0_hint_cons (n8t0S0973 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1314 n8t0H1314 n8t0Check1314 a hh2

def n8t0C1315 : Clause := [(288, true), (237, true), (22, true), (23, true), (16, true), (17, true), (216, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true)]
def n8t0H1315 : List Clause := [n8t0C1152, n8t0C1314, n8t0C0217, n8t0C0218, n8t0C0220, n8t0C0221, n8t0C1072, n8t0C1093, n8t0C1150, n8t0C1241, n8t0C1131]
theorem n8t0Check1315 : check n8t0C1315 n8t0H1315 = true := by rfl
theorem n8t0S1315 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1315.eval a = true := by
  have hh : CNF.eval a n8t0H1315 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1314 a h) (n8t0_hint_cons (n8t0S0217 a h) (n8t0_hint_cons (n8t0S0218 a h) (n8t0_hint_cons (n8t0S0220 a h) (n8t0_hint_cons (n8t0S0221 a h) (n8t0_hint_cons (n8t0S1072 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1241 a h) (n8t0_hint_cons (n8t0S1131 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1315 n8t0H1315 n8t0Check1315 a hh2

def n8t0C1316 : Clause := [(23, true), (16, true), (17, true), (216, true), (227, true), (238, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true), (22, true)]
def n8t0H1316 : List Clause := [n8t0C0935, n8t0C0957, n8t0C0978, n8t0C0996, n8t0C1015, n8t0C1034, n8t0C1053, n8t0C1315]
theorem n8t0Check1316 : check n8t0C1316 n8t0H1316 = true := by rfl
theorem n8t0S1316 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1316.eval a = true := by
  have hh : CNF.eval a n8t0H1316 = true :=
    (n8t0_hint_cons (n8t0S0935 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S0978 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S1315 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1316 n8t0H1316 n8t0Check1316 a hh2

def n8t0C1317 : Clause := [(16, true), (17, true), (216, true), (227, true), (238, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true), (22, true)]
def n8t0H1317 : List Clause := [n8t0C1206, n8t0C1152, n8t0C1254, n8t0C1309, n8t0C1308, n8t0C1316, n8t0C0051, n8t0C0207, n8t0C0210, n8t0C0211, n8t0C0212, n8t0C0620, n8t0C0977, n8t0C1242, n8t0C1093, n8t0C1150, n8t0C0996, n8t0C0070, n8t0C1112, n8t0C1015, n8t0C0633, n8t0C1240, n8t0C1034, n8t0C0648, n8t0C1053, n8t0C0665, n8t0C1073, n8t0C0684, n8t0C1051, n8t0C0703, n8t0C1032, n8t0C0722, n8t0C1013, n8t0C0741, n8t0C0994, n8t0C0763, n8t0C0975, n8t0C0781, n8t0C0957, n8t0C0800, n8t0C0936, n8t0C0819, n8t0C0914, n8t0C0838, n8t0C0895, n8t0C0857, n8t0C0876]
theorem n8t0Check1317 : check n8t0C1317 n8t0H1317 = true := by rfl
theorem n8t0S1317 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1317.eval a = true := by
  have hh : CNF.eval a n8t0H1317 = true :=
    (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S1316 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0207 a h) (n8t0_hint_cons (n8t0S0210 a h) (n8t0_hint_cons (n8t0S0211 a h) (n8t0_hint_cons (n8t0S0212 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S1242 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S1240 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S1073 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0994 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0936 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0914 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0876 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1317 n8t0H1317 n8t0Check1317 a hh2

def n8t0C1319 : Clause := [(16, true), (216, true), (22, true), (227, true), (238, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true)]
def n8t0H1319 : List Clause := [n8t0C1317, n8t0C0164, n8t0C0169, n8t0C1242]
theorem n8t0Check1319 : check n8t0C1319 n8t0H1319 = true := by rfl
theorem n8t0S1319 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1319.eval a = true := by
  have hh : CNF.eval a n8t0H1319 = true :=
    (n8t0_hint_cons (n8t0S1317 a h) (n8t0_hint_cons (n8t0S0164 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S1242 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1319 n8t0H1319 n8t0Check1319 a hh2

def n8t0C1321 : Clause := [(166, false), (16, true), (9, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true)]
def n8t0H1321 : List Clause := [n8t0C1259, n8t0C1206, n8t0C1254, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0821, n8t0C0822, n8t0C0048, n8t0C0063, n8t0C0800, n8t0C0620, n8t0C0781, n8t0C0633, n8t0C0763, n8t0C0648, n8t0C0741, n8t0C0665, n8t0C0722, n8t0C0684, n8t0C0703]
theorem n8t0Check1321 : check n8t0C1321 n8t0H1321 = true := by rfl
theorem n8t0S1321 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1321.eval a = true := by
  have hh : CNF.eval a n8t0H1321 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1321 n8t0H1321 n8t0Check1321 a hh2

def n8t0C1322 : Clause := [(16, true), (20, true), (299, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true), (22, true)]
def n8t0H1322 : List Clause := [n8t0C1309, n8t0C1308, n8t0C1321, n8t0C0840, n8t0C0859, n8t0C0878, n8t0C0897, n8t0C0916, n8t0C0938, n8t0C0959, n8t0C1319]
theorem n8t0Check1322 : check n8t0C1322 n8t0H1322 = true := by rfl
theorem n8t0S1322 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1322.eval a = true := by
  have hh : CNF.eval a n8t0H1322 = true :=
    (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S1321 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0916 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1319 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1322 n8t0H1322 n8t0Check1322 a hh2

def n8t0C1323 : Clause := [(20, true), (299, true), (22, true), (27, true), (28, true), (29, true), (26, true), (21, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (19, true)]
def n8t0H1323 : List Clause := [n8t0C1152, n8t0C1322, n8t0C0154, n8t0C0159, n8t0C0160, n8t0C0161, n8t0C0162, n8t0C0937, n8t0C1093, n8t0C1150, n8t0C0959, n8t0C1112, n8t0C1240, n8t0C1131, n8t0C1072, n8t0C0220, n8t0C1053, n8t0C0977, n8t0C1034, n8t0C0996, n8t0C1015]
theorem n8t0Check1323 : check n8t0C1323 n8t0H1323 = true := by rfl
theorem n8t0S1323 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1323.eval a = true := by
  have hh : CNF.eval a n8t0H1323 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1322 a h) (n8t0_hint_cons (n8t0S0154 a h) (n8t0_hint_cons (n8t0S0159 a h) (n8t0_hint_cons (n8t0S0160 a h) (n8t0_hint_cons (n8t0S0161 a h) (n8t0_hint_cons (n8t0S0162 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1240 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1072 a h) (n8t0_hint_cons (n8t0S0220 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1015 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1323 n8t0H1323 n8t0Check1323 a hh2

def n8t0C1324 : Clause := [(299, true), (27, true), (22, true), (28, true), (29, true), (26, true), (21, true), (239, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (146, true), (15, true), (19, true)]
def n8t0H1324 : List Clause := [n8t0C1313, n8t0C1323]
theorem n8t0Check1324 : check n8t0C1324 n8t0H1324 = true := by rfl
theorem n8t0S1324 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1324.eval a = true := by
  have hh : CNF.eval a n8t0H1324 = true :=
    (n8t0_hint_cons (n8t0S1313 a h) (n8t0_hint_cons (n8t0S1323 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1324 n8t0H1324 n8t0Check1324 a hh2

def n8t0C1325 : Clause := [(27, true), (28, true), (29, true), (26, true), (21, true), (239, true), (228, true), (217, true), (125, true), (12, true), (13, true), (10, true), (11, true), (15, true), (188, true), (19, true), (22, true)]
def n8t0H1325 : List Clause := [n8t0C1259, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C0765, n8t0C0783, n8t0C1308, n8t0C1311, n8t0C1324]
theorem n8t0Check1325 : check n8t0C1325 n8t0H1325 = true := by rfl
theorem n8t0S1325 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1325.eval a = true := by
  have hh : CNF.eval a n8t0H1325 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S1311 a h) (n8t0_hint_cons (n8t0S1324 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1325 n8t0H1325 n8t0Check1325 a hh2

#print axioms n8t0S1325
end CampaignII.Berge.RUP
