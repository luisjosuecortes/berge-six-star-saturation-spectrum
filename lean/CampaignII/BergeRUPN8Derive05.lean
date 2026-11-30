import CampaignII.BergeRUPN8Derive04

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1262 : Clause := [(30, true), (66, false), (125, true), (9, false)]
def n8t0H1262 : List Clause := [n8t0C1256, n8t0C1259, n8t0C1152, n8t0C1228, n8t0C1210, n8t0C0085, n8t0C0086, n8t0C0087, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0082, n8t0C0084, n8t0C0083, n8t0C0081, n8t0C1220, n8t0C0922, n8t0C0941, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C0765, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0767, n8t0C0786, n8t0C1074, n8t0C1055, n8t0C1036, n8t0C1017, n8t0C0998, n8t0C1260, n8t0C0065, n8t0C0164, n8t0C0170, n8t0C0631, n8t0C1261, n8t0C0762, n8t0C0784, n8t0C0805, n8t0C0823, n8t0C0842, n8t0C0864, n8t0C0882, n8t0C0901, n8t0C0920, n8t0C0939, n8t0C0961, n8t0C0980, n8t0C0958, n8t0C0959, n8t0C0937, n8t0C0918, n8t0C0899, n8t0C0880, n8t0C0861, n8t0C0394, n8t0C0455, n8t0C0501, n8t0C0538, n8t0C0579, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0587, n8t0C0596, n8t0C0594, n8t0C0608, n8t0C0606, n8t0C0619]
theorem n8t0Check1262 : check n8t0C1262 n8t0H1262 = true := by rfl
theorem n8t0S1262 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1262.eval a = true := by
  have hh : CNF.eval a n8t0H1262 = true :=
    (n8t0_hint_cons (n8t0S1256 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1260 a h) (n8t0_hint_cons (n8t0S0065 a h) (n8t0_hint_cons (n8t0S0164 a h) (n8t0_hint_cons (n8t0S0170 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S1261 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0980 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0394 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0501 a h) (n8t0_hint_cons (n8t0S0538 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0619 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1262 n8t0H1262 n8t0Check1262 a hh2

def n8t0C1263 : Clause := [(66, false), (125, true), (9, false)]
def n8t0H1263 : List Clause := [n8t0C1210, n8t0C1262, n8t0C0040, n8t0C0056, n8t0C0070, n8t0C0607, n8t0C0631, n8t0C0618]
theorem n8t0Check1263 : check n8t0C1263 n8t0H1263 = true := by rfl
theorem n8t0S1263 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1263.eval a = true := by
  have hh : CNF.eval a n8t0H1263 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1262 a h) (n8t0_hint_cons (n8t0S0040 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0618 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1263 n8t0H1263 n8t0Check1263 a hh2

def n8t0C1265 : Clause := [(6, false), (249, false), (7, true), (157, true), (146, true), (135, true), (124, true), (74, true), (23, true), (22, true), (21, true), (20, true), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1265 : List Clause := [n8t0C1228, n8t0C1254, n8t0C1220, n8t0C0922, n8t0C0941, n8t0C0048, n8t0C0049, n8t0C0823, n8t0C0842, n8t0C0864, n8t0C0882, n8t0C0901, n8t0C0920, n8t0C0939, n8t0C0961, n8t0C0980, n8t0C0958, n8t0C0959, n8t0C0937, n8t0C0918, n8t0C0899, n8t0C0880, n8t0C0861, n8t0C0862, n8t0C0319, n8t0C0394, n8t0C0455, n8t0C0501, n8t0C0538, n8t0C0840, n8t0C0577, n8t0C0579, n8t0C0578, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0821, n8t0C0581, n8t0C0587, n8t0C0596, n8t0C0803, n8t0C0586, n8t0C0594, n8t0C0782, n8t0C0593, n8t0C0606, n8t0C0761, n8t0C0604, n8t0C0739, n8t0C0617, n8t0C0720, n8t0C0629, n8t0C0701, n8t0C0644, n8t0C0682, n8t0C0664]
theorem n8t0Check1265 : check n8t0C1265 n8t0H1265 = true := by rfl
theorem n8t0S1265 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1265.eval a = true := by
  have hh : CNF.eval a n8t0H1265 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0049 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0980 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S0319 a h) (n8t0_hint_cons (n8t0S0394 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0501 a h) (n8t0_hint_cons (n8t0S0538 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0578 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0581 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0586 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0593 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0604 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0617 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0629 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0644 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0664 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1265 n8t0H1265 n8t0Check1265 a hh2

def n8t0C1266 : Clause := [(188, true), (30, true), (7, true), (157, true), (146, true), (135, true), (124, true), (74, true), (9, false)]
def n8t0H1266 : List Clause := [n8t0C1152, n8t0C1228, n8t0C1254, n8t0C0081, n8t0C0082, n8t0C0083, n8t0C0084, n8t0C0085, n8t0C0086, n8t0C0087, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0922, n8t0C0941, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C1074, n8t0C1055, n8t0C1036, n8t0C1017, n8t0C0998, n8t0C1265, n8t0C1249, n8t0C0882, n8t0C0164, n8t0C0170, n8t0C0901, n8t0C0823, n8t0C0920, n8t0C0842, n8t0C0939, n8t0C0961, n8t0C0980, n8t0C0958, n8t0C0959, n8t0C0937, n8t0C0918, n8t0C0899, n8t0C0880, n8t0C0861, n8t0C0862, n8t0C0394, n8t0C0455, n8t0C0501, n8t0C0538, n8t0C0840, n8t0C0579, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0821, n8t0C0587, n8t0C0596, n8t0C0803, n8t0C0594, n8t0C0782, n8t0C0606, n8t0C0761, n8t0C0616, n8t0C0739, n8t0C0629, n8t0C0720, n8t0C0644, n8t0C0701, n8t0C0664, n8t0C0682]
theorem n8t0Check1266 : check n8t0C1266 n8t0H1266 = true := by rfl
theorem n8t0S1266 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1266.eval a = true := by
  have hh : CNF.eval a n8t0H1266 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1265 a h) (n8t0_hint_cons (n8t0S1249 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0164 a h) (n8t0_hint_cons (n8t0S0170 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0980 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S0394 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0501 a h) (n8t0_hint_cons (n8t0S0538 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0629 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0644 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0664 a h) (n8t0_hint_cons (n8t0S0682 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1266 n8t0H1266 n8t0Check1266 a hh2

def n8t0C1268 : Clause := [(17, true), (177, false), (157, true), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1268 : List Clause := [n8t0C1259, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C0823, n8t0C0842, n8t0C0140, n8t0C0152, n8t0C1231]
theorem n8t0Check1268 : check n8t0C1268 n8t0H1268 = true := by rfl
theorem n8t0S1268 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1268.eval a = true := by
  have hh : CNF.eval a n8t0H1268 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0140 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S1231 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1268 n8t0H1268 n8t0Check1268 a hh2

def n8t0C1269 : Clause := [(177, false), (157, true), (146, true), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1269 : List Clause := [n8t0C1268, n8t0C0151, n8t0C0163, n8t0C0802, n8t0C0842, n8t0C0824]
theorem n8t0Check1269 : check n8t0C1269 n8t0H1269 = true := by rfl
theorem n8t0S1269 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1269.eval a = true := by
  have hh : CNF.eval a n8t0H1269 = true :=
    (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0151 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0824 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1269 n8t0H1269 n8t0Check1269 a hh2

def n8t0C1270 : Clause := [(124, true), (125, true), (7, true), (74, true), (9, false)]
def n8t0H1270 : List Clause := [n8t0C1256, n8t0C1259, n8t0C1254, n8t0C1152, n8t0C1228, n8t0C0081, n8t0C0082, n8t0C0083, n8t0C0084, n8t0C0085, n8t0C0086, n8t0C0087, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C1220, n8t0C0922, n8t0C0941, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0767, n8t0C0786, n8t0C0763, n8t0C0784, n8t0C0805, n8t0C1269, n8t0C0864, n8t0C0882, n8t0C1266, n8t0C0901, n8t0C0159, n8t0C0169, n8t0C0175, n8t0C0217, n8t0C0920, n8t0C0802, n8t0C0939, n8t0C0821, n8t0C0961, n8t0C0840, n8t0C0979, n8t0C0862, n8t0C0998, n8t0C0880, n8t0C1017, n8t0C0899, n8t0C1036, n8t0C0918, n8t0C1055, n8t0C0937, n8t0C1075, n8t0C0959, n8t0C1053, n8t0C0977, n8t0C1034, n8t0C0996, n8t0C1015]
theorem n8t0Check1270 : check n8t0C1270 n8t0H1270 = true := by rfl
theorem n8t0S1270 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1270.eval a = true := by
  have hh : CNF.eval a n8t0H1270 = true :=
    (n8t0_hint_cons (n8t0S1256 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S1266 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0159 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S0175 a h) (n8t0_hint_cons (n8t0S0217 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1075 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1015 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1270 n8t0H1270 n8t0Check1270 a hh2

def n8t0C1271 : Clause := [(97, false)]
def n8t0H1271 : List Clause := [n8t0C1259, n8t0C1256, n8t0C0691]
theorem n8t0Check1271 : check n8t0C1271 n8t0H1271 = true := by rfl
theorem n8t0S1271 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1271.eval a = true := by
  have hh : CNF.eval a n8t0H1271 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1256 a h) (n8t0_hint_cons (n8t0S0691 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1271 n8t0H1271 n8t0Check1271 a hh2

def n8t0C1272 : Clause := [(108, false)]
def n8t0H1272 : List Clause := [n8t0C1271, n8t0C1257, n8t0C0712]
theorem n8t0Check1272 : check n8t0C1272 n8t0H1272 = true := by rfl
theorem n8t0S1272 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1272.eval a = true := by
  have hh : CNF.eval a n8t0H1272 = true :=
    (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1257 a h) (n8t0_hint_cons (n8t0S0712 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1272 n8t0H1272 n8t0Check1272 a hh2

def n8t0C1273 : Clause := [(238, true), (239, true), (299, false), (29, true), (28, true), (27, true), (26, true)]
def n8t0H1273 : List Clause := [n8t0C0980, n8t0C0998, n8t0C1017, n8t0C1036, n8t0C1055, n8t0C1074, n8t0C1075, n8t0C0217, n8t0C1053, n8t0C0977, n8t0C1034, n8t0C0996, n8t0C1015]
theorem n8t0Check1273 : check n8t0C1273 n8t0H1273 = true := by rfl
theorem n8t0S1273 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1273.eval a = true := by
  have hh : CNF.eval a n8t0H1273 = true :=
    (n8t0_hint_cons (n8t0S0980 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1075 a h) (n8t0_hint_cons (n8t0S0217 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1015 a h) (show CNF.eval a [] = true from rfl))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1273 n8t0H1273 n8t0Check1273 a hh2

def n8t0C1274 : Clause := [(9, false), (146, true), (17, true), (18, true), (177, true), (188, true)]
def n8t0H1274 : List Clause := [n8t0C1228, n8t0C1152, n8t0C1210, n8t0C1206, n8t0C1254, n8t0C1258, n8t0C0081, n8t0C0082, n8t0C0083, n8t0C0084, n8t0C0085, n8t0C0086, n8t0C0087, n8t0C0088, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C0882, n8t0C0922, n8t0C0941, n8t0C1150, n8t0C0901, n8t0C1131, n8t0C0920, n8t0C1112, n8t0C0939, n8t0C1093, n8t0C0961, n8t0C1273, n8t0C0958, n8t0C0959, n8t0C0937, n8t0C0918, n8t0C0899, n8t0C0880, n8t0C0861, n8t0C0862, n8t0C0394, n8t0C0455, n8t0C0501, n8t0C0538, n8t0C0840, n8t0C0579, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0821, n8t0C0587, n8t0C0596, n8t0C0802, n8t0C0594, n8t0C0608, n8t0C0062, n8t0C0606, n8t0C0621, n8t0C0619, n8t0C0633, n8t0C0631, n8t0C0648, n8t0C0646, n8t0C0668, n8t0C0666, n8t0C0686, n8t0C0684, n8t0C0705, n8t0C0703, n8t0C0724, n8t0C0722, n8t0C0743, n8t0C0741, n8t0C1270]
theorem n8t0Check1274 : check n8t0C1274 n8t0H1274 = true := by rfl
theorem n8t0S1274 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1274.eval a = true := by
  have hh : CNF.eval a n8t0H1274 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S0394 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0501 a h) (n8t0_hint_cons (n8t0S0538 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0666 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S1270 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1274 n8t0H1274 n8t0Check1274 a hh2

#print axioms n8t0S1274
end CampaignII.Berge.RUP
