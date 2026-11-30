import CampaignII.BergeRUPN8Derive05

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1275 : Clause := [(16, false), (11, true), (12, true), (10, true), (13, true), (299, false), (27, true), (28, true), (29, true), (227, false), (24, false), (26, true), (239, true), (9, true), (146, true), (17, true), (18, true), (177, true)]
def n8t0H1275 : List Clause := [n8t0C1258, n8t0C1210, n8t0C1206, n8t0C1254, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C0062, n8t0C0153, n8t0C0154, n8t0C0159, n8t0C0494, n8t0C0446, n8t0C0385, n8t0C0531, n8t0C0562, n8t0C0937, n8t0C1074, n8t0C0584, n8t0C0579, n8t0C0918, n8t0C1055, n8t0C0589, n8t0C0582, n8t0C1036, n8t0C0596, n8t0C0587, n8t0C1017, n8t0C0608, n8t0C0594, n8t0C0998, n8t0C0621, n8t0C0606, n8t0C0979, n8t0C0633, n8t0C0619, n8t0C0195, n8t0C0648, n8t0C0631, n8t0C0899, n8t0C0665, n8t0C0646, n8t0C0880, n8t0C0684, n8t0C0663, n8t0C0862, n8t0C0703, n8t0C0682, n8t0C0840, n8t0C0722, n8t0C0701, n8t0C0821, n8t0C0741, n8t0C0720, n8t0C0803, n8t0C0763, n8t0C0739, n8t0C0782, n8t0C0761]
theorem n8t0Check1275 : check n8t0C1275 n8t0H1275 = true := by rfl
theorem n8t0S1275 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1275.eval a = true := by
  have hh : CNF.eval a n8t0H1275 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0154 a h) (n8t0_hint_cons (n8t0S0159 a h) (n8t0_hint_cons (n8t0S0494 a h) (n8t0_hint_cons (n8t0S0446 a h) (n8t0_hint_cons (n8t0S0385 a h) (n8t0_hint_cons (n8t0S0531 a h) (n8t0_hint_cons (n8t0S0562 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S0195 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0761 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1275 n8t0H1275 n8t0Check1275 a hh2

def n8t0C1276 : Clause := [(197, false), (187, true), (176, true)]
def n8t0H1276 : List Clause := [n8t0C0880, n8t0C0881, n8t0C0176, n8t0C0859]
theorem n8t0Check1276 : check n8t0C1276 n8t0H1276 = true := by rfl
theorem n8t0S1276 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1276.eval a = true := by
  have hh : CNF.eval a n8t0H1276 = true :=
    (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0881 a h) (n8t0_hint_cons (n8t0S0176 a h) (n8t0_hint_cons (n8t0S0859 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1276 n8t0H1276 n8t0Check1276 a hh2

def n8t0C1277 : Clause := [(20, false), (7, true), (123, true), (197, true), (176, true), (16, true), (11, true), (12, true), (10, true), (13, true), (227, false), (9, true), (17, true), (18, true)]
def n8t0H1277 : List Clause := [n8t0C1258, n8t0C1210, n8t0C1206, n8t0C1254, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C0034, n8t0C0141, n8t0C0176, n8t0C0188, n8t0C0607, n8t0C0859, n8t0C0899, n8t0C0621, n8t0C0633, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0761, n8t0C0781, n8t0C0779, n8t0C0800, n8t0C0798, n8t0C0819, n8t0C0817, n8t0C0838, n8t0C0836, n8t0C0857, n8t0C0855, n8t0C0879, n8t0C0877, n8t0C0897, n8t0C0895, n8t0C0919, n8t0C0917, n8t0C0938]
theorem n8t0Check1277 : check n8t0C1277 n8t0H1277 = true := by rfl
theorem n8t0S1277 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1277.eval a = true := by
  have hh : CNF.eval a n8t0H1277 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0176 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0836 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0855 a h) (n8t0_hint_cons (n8t0S0879 a h) (n8t0_hint_cons (n8t0S0877 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0938 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1277 n8t0H1277 n8t0Check1277 a hh2

def n8t0C1278 : Clause := [(21, true), (207, true), (196, true), (19, true), (20, true), (7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (227, false), (24, false), (9, true), (17, true), (18, true)]
def n8t0H1278 : List Clause := [n8t0C1258, n8t0C1206, n8t0C1254, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C0897, n8t0C0919, n8t0C0937, n8t0C0938, n8t0C0051, n8t0C0916, n8t0C0917, n8t0C0620, n8t0C0561, n8t0C0895, n8t0C0633, n8t0C0876, n8t0C0648, n8t0C0857, n8t0C0665, n8t0C0838, n8t0C0684, n8t0C0819, n8t0C0703, n8t0C0800, n8t0C0722, n8t0C0781, n8t0C0741, n8t0C0763]
theorem n8t0Check1278 : check n8t0C1278 n8t0H1278 = true := by rfl
theorem n8t0S1278 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1278.eval a = true := by
  have hh : CNF.eval a n8t0H1278 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0916 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0561 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1278 n8t0H1278 n8t0Check1278 a hh2

def n8t0C1279 : Clause := [(19, true), (7, true), (123, true), (197, true), (176, true), (16, true), (11, true), (12, true), (10, true), (13, true), (227, false), (24, false), (9, true), (17, true), (18, true)]
def n8t0H1279 : List Clause := [n8t0C1258, n8t0C1210, n8t0C1206, n8t0C1254, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1277, n8t0C0859, n8t0C0878, n8t0C0900, n8t0C1278, n8t0C0035, n8t0C0142, n8t0C0607, n8t0C0621, n8t0C0633, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0761, n8t0C0781, n8t0C0779, n8t0C0800, n8t0C0798, n8t0C0819, n8t0C0817, n8t0C0838, n8t0C0836, n8t0C0857, n8t0C0855, n8t0C0876, n8t0C0874, n8t0C0898, n8t0C0896, n8t0C0919, n8t0C0917, n8t0C0938]
theorem n8t0Check1279 : check n8t0C1279 n8t0H1279 = true := by rfl
theorem n8t0S1279 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1279.eval a = true := by
  have hh : CNF.eval a n8t0H1279 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1277 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0900 a h) (n8t0_hint_cons (n8t0S1278 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0142 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0836 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0855 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0874 a h) (n8t0_hint_cons (n8t0S0898 a h) (n8t0_hint_cons (n8t0S0896 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0938 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1279 n8t0H1279 n8t0Check1279 a hh2

def n8t0C1280 : Clause := [(19, false), (197, true), (227, false)]
def n8t0H1280 : List Clause := [n8t0C0177, n8t0C0178, n8t0C0179, n8t0C0899, n8t0C0918, n8t0C0937]
theorem n8t0Check1280 : check n8t0C1280 n8t0H1280 = true := by rfl
theorem n8t0S1280 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1280.eval a = true := by
  have hh : CNF.eval a n8t0H1280 = true :=
    (n8t0_hint_cons (n8t0S0177 a h) (n8t0_hint_cons (n8t0S0178 a h) (n8t0_hint_cons (n8t0S0179 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1280 n8t0H1280 n8t0Check1280 a hh2

def n8t0C1281 : Clause := [(7, false), (299, false), (27, true), (28, true), (29, true), (26, true), (239, true)]
def n8t0H1281 : List Clause := [n8t0C0065, n8t0C0070, n8t0C0979, n8t0C1074, n8t0C0998, n8t0C1055, n8t0C1017, n8t0C1036]
theorem n8t0Check1281 : check n8t0C1281 n8t0H1281 = true := by rfl
theorem n8t0S1281 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1281.eval a = true := by
  have hh : CNF.eval a n8t0H1281 = true :=
    (n8t0_hint_cons (n8t0S0065 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S1036 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1281 n8t0H1281 n8t0Check1281 a hh2

def n8t0C1282 : Clause := [(30, false), (59, false)]
def n8t0H1282 : List Clause := [n8t0C1210, n8t0C0040, n8t0C0056, n8t0C0607, n8t0C0618]
theorem n8t0Check1282 : check n8t0C1282 n8t0H1282 = true := by rfl
theorem n8t0S1282 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1282.eval a = true := by
  have hh : CNF.eval a n8t0H1282 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0040 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1282 n8t0H1282 n8t0Check1282 a hh2

def n8t0C1283 : Clause := [(25, false), (227, false), (197, true)]
def n8t0H1283 : List Clause := [n8t0C0195, n8t0C0201, n8t0C0207, n8t0C0899, n8t0C0918, n8t0C0937]
theorem n8t0Check1283 : check n8t0C1283 n8t0H1283 = true := by rfl
theorem n8t0S1283 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1283.eval a = true := by
  have hh : CNF.eval a n8t0H1283 = true :=
    (n8t0_hint_cons (n8t0S0195 a h) (n8t0_hint_cons (n8t0S0201 a h) (n8t0_hint_cons (n8t0S0207 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1283 n8t0H1283 n8t0Check1283 a hh2

def n8t0C1284 : Clause := [(20, true), (207, true), (21, true), (24, false), (7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (17, true), (227, false), (9, true), (186, true), (19, true), (18, true)]
def n8t0H1284 : List Clause := [n8t0C0878, n8t0C1278]
theorem n8t0Check1284 : check n8t0C1284 n8t0H1284 = true := by rfl
theorem n8t0S1284 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1284.eval a = true := by
  have hh : CNF.eval a n8t0H1284 = true :=
    (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S1278 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1284 n8t0H1284 n8t0Check1284 a hh2

def n8t0C1285 : Clause := [(21, true), (59, false), (24, false), (7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (17, true), (227, false), (9, true), (186, true), (19, true), (197, true), (18, true)]
def n8t0H1285 : List Clause := [n8t0C1210, n8t0C0899, n8t0C1284, n8t0C0034, n8t0C0607, n8t0C0618, n8t0C0050, n8t0C0051, n8t0C0918, n8t0C0937]
theorem n8t0Check1285 : check n8t0C1285 n8t0H1285 = true := by rfl
theorem n8t0S1285 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1285.eval a = true := by
  have hh : CNF.eval a n8t0H1285 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1284 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1285 n8t0H1285 n8t0Check1285 a hh2

def n8t0C1286 : Clause := [(59, false), (24, false), (18, true), (7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (17, true), (227, false), (9, true), (186, true), (19, true), (197, true)]
def n8t0H1286 : List Clause := [n8t0C1210, n8t0C1285, n8t0C0035, n8t0C0188, n8t0C0607, n8t0C0878, n8t0C0618, n8t0C0900, n8t0C0050, n8t0C0051, n8t0C0918, n8t0C0937]
theorem n8t0Check1286 : check n8t0C1286 n8t0H1286 = true := by rfl
theorem n8t0S1286 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1286.eval a = true := by
  have hh : CNF.eval a n8t0H1286 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1285 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0900 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl)))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1286 n8t0H1286 n8t0Check1286 a hh2

def n8t0C1287 : Clause := [(24, false), (7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (17, true), (227, false), (9, true), (19, true), (176, true), (197, true), (18, true)]
def n8t0H1287 : List Clause := [n8t0C1254, n8t0C0859, n8t0C1279, n8t0C0739, n8t0C0720, n8t0C0701, n8t0C0682, n8t0C0663, n8t0C0646, n8t0C0631, n8t0C1286]
theorem n8t0Check1287 : check n8t0C1287 n8t0H1287 = true := by rfl
theorem n8t0S1287 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1287.eval a = true := by
  have hh : CNF.eval a n8t0H1287 = true :=
    (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S1279 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S1286 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1287 n8t0H1287 n8t0Check1287 a hh2

def n8t0C1288 : Clause := [(21, false), (59, false), (227, false), (186, true), (197, true)]
def n8t0H1288 : List Clause := [n8t0C1210, n8t0C0035, n8t0C0188, n8t0C0607, n8t0C0878, n8t0C0618, n8t0C0900, n8t0C0050, n8t0C0051, n8t0C0918, n8t0C0937]
theorem n8t0Check1288 : check n8t0C1288 n8t0H1288 = true := by rfl
theorem n8t0S1288 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1288.eval a = true := by
  have hh : CNF.eval a n8t0H1288 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0900 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1288 n8t0H1288 n8t0Check1288 a hh2

def n8t0C1289 : Clause := [(6, false), (207, true), (227, false)]
def n8t0H1289 : List Clause := [n8t0C0050, n8t0C0051, n8t0C0918, n8t0C0937]
theorem n8t0Check1289 : check n8t0C1289 n8t0H1289 = true := by rfl
theorem n8t0S1289 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1289.eval a = true := by
  have hh : CNF.eval a n8t0H1289 = true :=
    (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0937 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1289 n8t0H1289 n8t0Check1289 a hh2

def n8t0C1290 : Clause := [(59, false), (24, true), (208, true), (227, false), (186, true), (197, true)]
def n8t0H1290 : List Clause := [n8t0C1228, n8t0C1210, n8t0C1152, n8t0C0923, n8t0C1283, n8t0C1282, n8t0C1288, n8t0C0899, n8t0C0921, n8t0C0942, n8t0C0960, n8t0C0979, n8t0C1289, n8t0C0618, n8t0C0607, n8t0C0034, n8t0C0036, n8t0C0037, n8t0C0038, n8t0C0039, n8t0C0041, n8t0C0042, n8t0C0043, n8t0C0878, n8t0C0998, n8t0C0897, n8t0C1017, n8t0C0919, n8t0C1036, n8t0C0937, n8t0C1055, n8t0C0212, n8t0C1074, n8t0C1150, n8t0C1093, n8t0C1131, n8t0C1112]
theorem n8t0Check1290 : check n8t0C1290 n8t0H1290 = true := by rfl
theorem n8t0S1290 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1290.eval a = true := by
  have hh : CNF.eval a n8t0H1290 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S1283 a h) (n8t0_hint_cons (n8t0S1282 a h) (n8t0_hint_cons (n8t0S1288 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S1289 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0036 a h) (n8t0_hint_cons (n8t0S0037 a h) (n8t0_hint_cons (n8t0S0038 a h) (n8t0_hint_cons (n8t0S0039 a h) (n8t0_hint_cons (n8t0S0041 a h) (n8t0_hint_cons (n8t0S0042 a h) (n8t0_hint_cons (n8t0S0043 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0212 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1290 n8t0H1290 n8t0Check1290 a hh2

def n8t0C1291 : Clause := [(7, true), (16, true), (11, true), (12, true), (10, true), (13, true), (17, true), (227, false), (9, true), (19, true), (176, true), (197, true), (18, true)]
def n8t0H1291 : List Clause := [n8t0C1228, n8t0C1259, n8t0C1271, n8t0C1258, n8t0C1206, n8t0C1254, n8t0C1152, n8t0C0859, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1220, n8t0C0863, n8t0C0689, n8t0C0710, n8t0C0708, n8t0C0729, n8t0C1225, n8t0C0726, n8t0C0745, n8t0C0767, n8t0C0765, n8t0C0786, n8t0C0804, n8t0C1268, n8t0C0862, n8t0C1232, n8t0C0923, n8t0C1287, n8t0C1290, n8t0C0631, n8t0C0646, n8t0C0663, n8t0C0682, n8t0C0701, n8t0C0720, n8t0C0739, n8t0C1277, n8t0C0878, n8t0C0900, n8t0C0921, n8t0C1289, n8t0C0942, n8t0C0620, n8t0C0960, n8t0C0633, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0761, n8t0C0782, n8t0C0800, n8t0C0819, n8t0C0838, n8t0C0857, n8t0C0876, n8t0C0898, n8t0C0919, n8t0C0940, n8t0C0937, n8t0C0938, n8t0C0958, n8t0C0208, n8t0C0209, n8t0C0210, n8t0C0211, n8t0C0212, n8t0C0917, n8t0C1150, n8t0C0895, n8t0C0196, n8t0C0197, n8t0C0200, n8t0C1273, n8t0C1131, n8t0C1093, n8t0C1112]
theorem n8t0Check1291 : check n8t0C1291 n8t0H1291 = true := by rfl
theorem n8t0S1291 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1291.eval a = true := by
  have hh : CNF.eval a n8t0H1291 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S1287 a h) (n8t0_hint_cons (n8t0S1290 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S1277 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0900 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S1289 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0898 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0208 a h) (n8t0_hint_cons (n8t0S0209 a h) (n8t0_hint_cons (n8t0S0210 a h) (n8t0_hint_cons (n8t0S0211 a h) (n8t0_hint_cons (n8t0S0212 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0196 a h) (n8t0_hint_cons (n8t0S0197 a h) (n8t0_hint_cons (n8t0S0200 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1291 n8t0H1291 n8t0Check1291 a hh2

#print axioms n8t0S1291
end CampaignII.Berge.RUP
