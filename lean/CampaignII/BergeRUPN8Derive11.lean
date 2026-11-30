import CampaignII.BergeRUPN8Derive10

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1334 : Clause := [(12, true), (13, true), (10, true), (11, true), (15, true), (19, true), (22, true)]
def n8t0H1334 : List Clause := [n8t0C1271, n8t0C1259, n8t0C1228, n8t0C1258, n8t0C1152, n8t0C1254, n8t0C0922, n8t0C0688, n8t0C0707, n8t0C0709, n8t0C0729, n8t0C1225, n8t0C1220, n8t0C0726, n8t0C0863, n8t0C0745, n8t0C0767, n8t0C0785, n8t0C1333, n8t0C0743, n8t0C0724, n8t0C0705, n8t0C0686, n8t0C0667, n8t0C0085, n8t0C0086, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C0882, n8t0C1309, n8t0C0941, n8t0C1150, n8t0C0901, n8t0C0918, n8t0C1131, n8t0C0920, n8t0C0899, n8t0C1112, n8t0C0939, n8t0C0880, n8t0C1093, n8t0C0961, n8t0C0861, n8t0C1281, n8t0C1197, n8t0C0783, n8t0C0805, n8t0C1269]
theorem n8t0Check1334 : check n8t0C1334 n8t0H1334 = true := by rfl
theorem n8t0S1334 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1334.eval a = true := by
  have hh : CNF.eval a n8t0H1334 = true :=
    (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S1333 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S1309 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1281 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1334 n8t0H1334 n8t0Check1334 a hh2

def n8t0C1335 : Clause := [(67, false), (6, true)]
def n8t0H1335 : List Clause := [n8t0C1206, n8t0C1210, n8t0C0620, n8t0C0633, n8t0C0634, n8t0C0028, n8t0C0618, n8t0C0607]
theorem n8t0Check1335 : check n8t0C1335 n8t0H1335 = true := by rfl
theorem n8t0S1335 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1335.eval a = true := by
  have hh : CNF.eval a n8t0H1335 = true :=
    (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0634 a h) (n8t0_hint_cons (n8t0S0028 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0607 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1335 n8t0H1335 n8t0Check1335 a hh2

def n8t0C1336 : Clause := [(7, false), (167, true), (156, true), (125, true), (188, true), (12, false), (15, true), (19, true)]
def n8t0H1336 : List Clause := [n8t0C1228, n8t0C0119, n8t0C0121, n8t0C0122, n8t0C0123, n8t0C0124, n8t0C0125, n8t0C0922, n8t0C0941, n8t0C0063, n8t0C0064, n8t0C0066, n8t0C0067, n8t0C0070, n8t0C0547, n8t0C0821, n8t0C0842, n8t0C0762, n8t0C0840, n8t0C0861, n8t0C0781, n8t0C0859, n8t0C1276, n8t0C1232, n8t0C0800, n8t0C1303, n8t0C1293, n8t0C0920, n8t0C0819, n8t0C0918, n8t0C0939, n8t0C0838, n8t0C0961, n8t0C0857, n8t0C1281, n8t0C0879, n8t0C1242, n8t0C0897, n8t0C0916]
theorem n8t0Check1336 : check n8t0C1336 n8t0H1336 = true := by rfl
theorem n8t0S1336 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1336.eval a = true := by
  have hh : CNF.eval a n8t0H1336 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0121 a h) (n8t0_hint_cons (n8t0S0122 a h) (n8t0_hint_cons (n8t0S0123 a h) (n8t0_hint_cons (n8t0S0124 a h) (n8t0_hint_cons (n8t0S0125 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0066 a h) (n8t0_hint_cons (n8t0S0067 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S0547 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S1293 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S1281 a h) (n8t0_hint_cons (n8t0S0879 a h) (n8t0_hint_cons (n8t0S1242 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0916 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1336 n8t0H1336 n8t0Check1336 a hh2

def n8t0C1337 : Clause := [(27, true), (26, true), (238, true), (239, true), (18, true), (227, true), (21, true), (156, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true)]
def n8t0H1337 : List Clause := [n8t0C0977, n8t0C0996, n8t0C1273, n8t0C1015, n8t0C1093, n8t0C1034, n8t0C1112, n8t0C1053, n8t0C1131, n8t0C1240, n8t0C1073, n8t0C0194, n8t0C1072, n8t0C1051, n8t0C0169, n8t0C1032, n8t0C0821, n8t0C1013, n8t0C0840, n8t0C0994, n8t0C0859, n8t0C0975, n8t0C0878, n8t0C0957, n8t0C0897, n8t0C0935, n8t0C0916]
theorem n8t0Check1337 : check n8t0C1337 n8t0H1337 = true := by rfl
theorem n8t0S1337 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1337.eval a = true := by
  have hh : CNF.eval a n8t0H1337 = true :=
    (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1240 a h) (n8t0_hint_cons (n8t0S1073 a h) (n8t0_hint_cons (n8t0S0194 a h) (n8t0_hint_cons (n8t0S1072 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0994 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0935 a h) (n8t0_hint_cons (n8t0S0916 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1337 n8t0H1337 n8t0Check1337 a hh2

def n8t0C1338 : Clause := [(26, true), (238, true), (239, true), (18, true), (227, true), (21, true), (156, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true)]
def n8t0H1338 : List Clause := [n8t0C0977, n8t0C0979, n8t0C0999, n8t0C0996, n8t0C1018, n8t0C1036, n8t0C1055, n8t0C1337, n8t0C0231, n8t0C0234, n8t0C1074, n8t0C1131, n8t0C1093, n8t0C1112]
theorem n8t0Check1338 : check n8t0C1338 n8t0H1338 = true := by rfl
theorem n8t0S1338 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1338.eval a = true := by
  have hh : CNF.eval a n8t0H1338 = true :=
    (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0999 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1018 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1337 a h) (n8t0_hint_cons (n8t0S0231 a h) (n8t0_hint_cons (n8t0S0234 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl)))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1338 n8t0H1338 n8t0Check1338 a hh2

def n8t0C1339 : Clause := [(217, true), (21, true), (167, true), (156, true), (188, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true)]
def n8t0H1339 : List Clause := [n8t0C1228, n8t0C0922, n8t0C0941, n8t0C0937, n8t0C1308, n8t0C0842, n8t0C0861, n8t0C1232, n8t0C0920, n8t0C0939, n8t0C0961, n8t0C0959, n8t0C0979, n8t0C0977, n8t0C0999, n8t0C1338, n8t0C0222, n8t0C0225, n8t0C0228, n8t0C1017, n8t0C1131, n8t0C1036, n8t0C1112, n8t0C1055, n8t0C1093, n8t0C1074]
theorem n8t0Check1339 : check n8t0C1339 n8t0H1339 = true := by rfl
theorem n8t0S1339 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1339.eval a = true := by
  have hh : CNF.eval a n8t0H1339 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0999 a h) (n8t0_hint_cons (n8t0S1338 a h) (n8t0_hint_cons (n8t0S0222 a h) (n8t0_hint_cons (n8t0S0225 a h) (n8t0_hint_cons (n8t0S0228 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1074 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1339 n8t0H1339 n8t0Check1339 a hh2

def n8t0C1340 : Clause := [(26, false), (21, true), (84, true), (329, false), (60, true), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (16, true), (13, true), (9, true), (19, true)]
def n8t0H1340 : List Clause := [n8t0C1272, n8t0C1271, n8t0C1259, n8t0C1258, n8t0C0667, n8t0C0687, n8t0C0689, n8t0C0708, n8t0C0710, n8t0C0729, n8t0C1225, n8t0C0731, n8t0C0749, n8t0C0769, n8t0C0103, n8t0C0113, n8t0C0143, n8t0C0165, n8t0C0171, n8t0C0190, n8t0C0684, n8t0C0705, n8t0C0787, n8t0C0703, n8t0C0727, n8t0C0806, n8t0C0725, n8t0C0745, n8t0C0825, n8t0C0743, n8t0C0767, n8t0C1223, n8t0C0765, n8t0C0785, n8t0C0863, n8t0C0783, n8t0C0804, n8t0C0802, n8t0C0823, n8t0C1339, n8t0C0842, n8t0C0918, n8t0C0861, n8t0C0899, n8t0C0880]
theorem n8t0Check1340 : check n8t0C1340 n8t0H1340 = true := by rfl
theorem n8t0S1340 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1340.eval a = true := by
  have hh : CNF.eval a n8t0H1340 = true :=
    (n8t0_hint_cons (n8t0S1272 a h) (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0103 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0143 a h) (n8t0_hint_cons (n8t0S0165 a h) (n8t0_hint_cons (n8t0S0171 a h) (n8t0_hint_cons (n8t0S0190 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0725 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S1223 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1340 n8t0H1340 n8t0Check1340 a hh2

def n8t0C1341 : Clause := [(187, true), (18, true), (156, true), (197, false), (26, true), (329, false), (229, true), (32, true), (31, true), (29, true), (28, true), (25, true)]
def n8t0H1341 : List Clause := [n8t0C0880, n8t0C1276, n8t0C0191, n8t0C0194, n8t0C0840, n8t0C1131, n8t0C0821, n8t0C1112, n8t0C0169, n8t0C0565, n8t0C1093, n8t0C0960, n8t0C1074, n8t0C0979, n8t0C1055, n8t0C0998, n8t0C1036, n8t0C1017]
theorem n8t0Check1341 : check n8t0C1341 n8t0H1341 = true := by rfl
theorem n8t0S1341 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1341.eval a = true := by
  have hh : CNF.eval a n8t0H1341 = true :=
    (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S0191 a h) (n8t0_hint_cons (n8t0S0194 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S0565 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1341 n8t0H1341 n8t0Check1341 a hh2

def n8t0C1342 : Clause := [(137, false), (12, false)]
def n8t0H1342 : List Clause := [n8t0C1271, n8t0C1259, n8t0C1254, n8t0C1258, n8t0C0118, n8t0C0083, n8t0C0667, n8t0C0046, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0687, n8t0C0689, n8t0C0708, n8t0C0710, n8t0C0729, n8t0C1225, n8t0C0766, n8t0C0767, n8t0C0558, n8t0C0745, n8t0C0705, n8t0C0727]
theorem n8t0Check1342 : check n8t0C1342 n8t0H1342 = true := by rfl
theorem n8t0S1342 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1342.eval a = true := by
  have hh : CNF.eval a n8t0H1342 = true :=
    (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0766 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0558 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1342 n8t0H1342 n8t0Check1342 a hh2

def n8t0C1343 : Clause := [(147, false), (137, true), (106, true), (95, true), (84, true), (13, true)]
def n8t0H1343 : List Clause := [n8t0C0785, n8t0C0786, n8t0C0098, n8t0C0108, n8t0C0684, n8t0C0705, n8t0C0703, n8t0C0727, n8t0C0725, n8t0C0745, n8t0C0743, n8t0C0765]
theorem n8t0Check1343 : check n8t0C1343 n8t0H1343 = true := by rfl
theorem n8t0S1343 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1343.eval a = true := by
  have hh : CNF.eval a n8t0H1343 = true :=
    (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0098 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0725 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0765 a h) (show CNF.eval a [] = true from rfl)))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1343 n8t0H1343 n8t0Check1343 a hh2

def n8t0C1344 : Clause := [(15, false), (168, true), (157, true), (106, true), (95, true), (84, true), (329, false), (32, true), (31, true), (29, true), (28, true), (23, true), (22, true), (19, true), (13, true)]
def n8t0H1344 : List Clause := [n8t0C0098, n8t0C0108, n8t0C0139, n8t0C0140, n8t0C0141, n8t0C0142, n8t0C0143, n8t0C0144, n8t0C0150, n8t0C0684, n8t0C0705, n8t0C0823, n8t0C0844, n8t0C0842, n8t0C1131, n8t0C0703, n8t0C0727, n8t0C0863, n8t0C0861, n8t0C1112, n8t0C0725, n8t0C0745, n8t0C0880, n8t0C1232, n8t0C1093, n8t0C0743, n8t0C0899, n8t0C0920, n8t0C0765, n8t0C0918, n8t0C0939, n8t0C1310]
theorem n8t0Check1344 : check n8t0C1344 n8t0H1344 = true := by rfl
theorem n8t0S1344 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1344.eval a = true := by
  have hh : CNF.eval a n8t0H1344 = true :=
    (n8t0_hint_cons (n8t0S0098 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0139 a h) (n8t0_hint_cons (n8t0S0140 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0142 a h) (n8t0_hint_cons (n8t0S0143 a h) (n8t0_hint_cons (n8t0S0144 a h) (n8t0_hint_cons (n8t0S0150 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0725 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1310 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1344 n8t0H1344 n8t0Check1344 a hh2

def n8t0C1345 : Clause := [(18, true), (197, false), (26, true), (167, true), (156, true), (329, false), (229, true), (32, true), (31, true), (29, true), (28, true), (25, true), (19, true)]
def n8t0H1345 : List Clause := [n8t0C0842, n8t0C1341, n8t0C0861]
theorem n8t0Check1345 : check n8t0C1345 n8t0H1345 = true := by rfl
theorem n8t0S1345 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1345.eval a = true := by
  have hh : CNF.eval a n8t0H1345 = true :=
    (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S1341 a h) (n8t0_hint_cons (n8t0S0861 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1345 n8t0H1345 n8t0Check1345 a hh2

def n8t0C1346 : Clause := [(21, true), (10, true), (7, true), (188, true), (167, true), (125, true), (11, true), (15, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true), (16, true), (13, true), (9, true), (6, true)]
def n8t0H1346 : List Clause := [n8t0C1258, n8t0C1259, n8t0C1228, n8t0C1206, n8t0C1210, n8t0C1254, n8t0C0620, n8t0C0922, n8t0C0941, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0667, n8t0C0689, n8t0C0687, n8t0C0708, n8t0C0705, n8t0C0727, n8t0C0745, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0684, n8t0C0703, n8t0C1340, n8t0C1339, n8t0C0918, n8t0C0899, n8t0C1345, n8t0C0033, n8t0C0163, n8t0C0607, n8t0C0821, n8t0C0618, n8t0C0843, n8t0C0631, n8t0C0861, n8t0C0646, n8t0C1276, n8t0C0663, n8t0C0841, n8t0C0682, n8t0C0819, n8t0C0701, n8t0C0800, n8t0C0723, n8t0C0781, n8t0C0741, n8t0C0763]
theorem n8t0Check1346 : check n8t0C1346 n8t0H1346 = true := by rfl
theorem n8t0S1346 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1346.eval a = true := by
  have hh : CNF.eval a n8t0H1346 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S1340 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1345 a h) (n8t0_hint_cons (n8t0S0033 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0723 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1346 n8t0H1346 n8t0Check1346 a hh2

def n8t0C1347 : Clause := [(10, true), (7, true), (188, true), (167, true), (125, true), (11, true), (15, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true), (16, true), (13, true), (9, true), (6, true)]
def n8t0H1347 : List Clause := [n8t0C1258, n8t0C1259, n8t0C1210, n8t0C1254, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0667, n8t0C0689, n8t0C0687, n8t0C0708, n8t0C0705, n8t0C0727, n8t0C0745, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0684, n8t0C0703, n8t0C1346, n8t0C0035, n8t0C0188, n8t0C0607, n8t0C0618, n8t0C0631, n8t0C0646, n8t0C0663, n8t0C0682, n8t0C0701, n8t0C0723, n8t0C0741, n8t0C0763, n8t0C0781, n8t0C0800, n8t0C0822, n8t0C0843, n8t0C0861, n8t0C0880, n8t0C1303, n8t0C0840, n8t0C0841, n8t0C0163, n8t0C0819]
theorem n8t0Check1347 : check n8t0C1347 n8t0H1347 = true := by rfl
theorem n8t0S1347 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1347.eval a = true := by
  have hh : CNF.eval a n8t0H1347 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S1346 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0723 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0819 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1347 n8t0H1347 n8t0Check1347 a hh2

#print axioms n8t0S1347
end CampaignII.Berge.RUP
