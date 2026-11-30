import CampaignII.BergeRUPN8Derive01

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1221 : Clause := [(12, true), (199, false)]
def n8t0H1221 : List Clause := [n8t0C1204, n8t0C1206, n8t0C1203, n8t0C1187, n8t0C1201, n8t0C1202, n8t0C1210, n8t0C1214, n8t0C1215, n8t0C0692, n8t0C0711, n8t0C1219, n8t0C0730, n8t0C1220, n8t0C0047, n8t0C0084, n8t0C0129, n8t0C0130, n8t0C0620, n8t0C0671, n8t0C0865, n8t0C0636, n8t0C0690, n8t0C0884, n8t0C0653, n8t0C0709, n8t0C0034, n8t0C0141, n8t0C0669, n8t0C0728, n8t0C0607, n8t0C0688, n8t0C0750, n8t0C0618, n8t0C0707, n8t0C0634, n8t0C0726, n8t0C0651, n8t0C0748, n8t0C0667, n8t0C0769, n8t0C0686, n8t0C0787, n8t0C0705, n8t0C0806, n8t0C0724, n8t0C0746, n8t0C0767, n8t0C0785, n8t0C0804, n8t0C0826, n8t0C0844, n8t0C0845, n8t0C0163, n8t0C0823]
theorem n8t0Check1221 : check n8t0C1221 n8t0H1221 = true := by rfl
theorem n8t0S1221 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1221.eval a = true := by
  have hh : CNF.eval a n8t0H1221 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S1187 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1214 a h) (n8t0_hint_cons (n8t0S1215 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S1219 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0129 a h) (n8t0_hint_cons (n8t0S0130 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0865 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0884 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0634 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0651 a h) (n8t0_hint_cons (n8t0S0748 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0823 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1221 n8t0H1221 n8t0Check1221 a hh2

def n8t0C1222 : Clause := [(199, false)]
def n8t0H1222 : List Clause := [n8t0C1204, n8t0C1206, n8t0C1203, n8t0C1187, n8t0C1201, n8t0C1202, n8t0C1210, n8t0C1214, n8t0C1215, n8t0C0692, n8t0C0711, n8t0C1219, n8t0C1221, n8t0C0046, n8t0C0083, n8t0C0118, n8t0C0119, n8t0C0120, n8t0C0620, n8t0C0671, n8t0C0865, n8t0C0636, n8t0C0690, n8t0C0884, n8t0C0653, n8t0C0709, n8t0C0034, n8t0C0141, n8t0C0669, n8t0C0731, n8t0C0607, n8t0C0688, n8t0C0749, n8t0C0618, n8t0C0707, n8t0C0634, n8t0C0729, n8t0C0651, n8t0C0747, n8t0C0667, n8t0C0769, n8t0C0686, n8t0C0787, n8t0C0705, n8t0C0806, n8t0C0727, n8t0C0745, n8t0C0767, n8t0C0785, n8t0C0804, n8t0C0826, n8t0C0844, n8t0C0845, n8t0C0163, n8t0C0823]
theorem n8t0Check1222 : check n8t0C1222 n8t0H1222 = true := by rfl
theorem n8t0S1222 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1222.eval a = true := by
  have hh : CNF.eval a n8t0H1222 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S1187 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1214 a h) (n8t0_hint_cons (n8t0S1215 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S1219 a h) (n8t0_hint_cons (n8t0S1221 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0120 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0865 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0884 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0634 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S0651 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0823 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1222 n8t0H1222 n8t0Check1222 a hh2

def n8t0C1223 : Clause := [(168, true), (178, false), (60, true), (15, true), (11, true), (10, true), (9, true)]
def n8t0H1223 : List Clause := [n8t0C1203, n8t0C1202, n8t0C1201, n8t0C0636, n8t0C0653, n8t0C0669, n8t0C0688, n8t0C0707, n8t0C0671, n8t0C0690, n8t0C0709, n8t0C0729, n8t0C0844, n8t0C0845, n8t0C0064, n8t0C0074, n8t0C0152, n8t0C0163, n8t0C0633, n8t0C0650, n8t0C0648, n8t0C0823, n8t0C0667, n8t0C0665, n8t0C0804, n8t0C0686, n8t0C0684, n8t0C0785, n8t0C0705, n8t0C0703, n8t0C0727, n8t0C0725, n8t0C0748, n8t0C0746, n8t0C0767]
theorem n8t0Check1223 : check n8t0C1223 n8t0H1223 = true := by rfl
theorem n8t0S1223 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1223.eval a = true := by
  have hh : CNF.eval a n8t0H1223 = true :=
    (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S0725 a h) (n8t0_hint_cons (n8t0S0748 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0767 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1223 n8t0H1223 n8t0Check1223 a hh2

def n8t0C1224 : Clause := [(18, false), (168, false), (128, true), (117, true), (15, true), (11, true), (10, true)]
def n8t0H1224 : List Clause := [n8t0C0064, n8t0C0074, n8t0C0152, n8t0C0163, n8t0C0825, n8t0C0806, n8t0C0787, n8t0C1168, n8t0C0769, n8t0C0118, n8t0C0747]
theorem n8t0Check1224 : check n8t0C1224 n8t0H1224 = true := by rfl
theorem n8t0S1224 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1224.eval a = true := by
  have hh : CNF.eval a n8t0H1224 = true :=
    (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S1168 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0747 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1224 n8t0H1224 n8t0Check1224 a hh2

def n8t0C1225 : Clause := [(127, false), (117, true), (106, true)]
def n8t0H1225 : List Clause := [n8t0C0747, n8t0C0748, n8t0C0118, n8t0C0726]
theorem n8t0Check1225 : check n8t0C1225 n8t0H1225 = true := by rfl
theorem n8t0S1225 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1225.eval a = true := by
  have hh : CNF.eval a n8t0H1225 = true :=
    (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0748 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0726 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1225 n8t0H1225 n8t0Check1225 a hh2

def n8t0C1226 : Clause := [(12, true), (116, true), (105, true), (148, true), (127, true), (168, false), (178, false), (15, true), (11, true), (10, true)]
def n8t0H1226 : List Clause := [n8t0C1220, n8t0C0724, n8t0C0129, n8t0C0746, n8t0C0806, n8t0C0767, n8t0C0826, n8t0C0785, n8t0C0804]
theorem n8t0Check1226 : check n8t0C1226 n8t0H1226 = true := by rfl
theorem n8t0S1226 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1226.eval a = true := by
  have hh : CNF.eval a n8t0H1226 = true :=
    (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0129 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (show CNF.eval a [] = true from rfl))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1226 n8t0H1226 n8t0Check1226 a hh2

def n8t0C1227 : Clause := [(116, true), (10, true), (105, true), (148, true), (127, true), (168, false), (178, false), (15, true), (11, true)]
def n8t0H1227 : List Clause := [n8t0C1226, n8t0C0118, n8t0C0119, n8t0C0745, n8t0C0806, n8t0C0767, n8t0C0826, n8t0C0785, n8t0C0804]
theorem n8t0Check1227 : check n8t0C1227 n8t0H1227 = true := by rfl
theorem n8t0S1227 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1227.eval a = true := by
  have hh : CNF.eval a n8t0H1227 = true :=
    (n8t0_hint_cons (n8t0S1226 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (show CNF.eval a [] = true from rfl))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1227 n8t0H1227 n8t0Check1227 a hh2

def n8t0C1228 : Clause := [(209, false)]
def n8t0H1228 : List Clause := [n8t0C1222, n8t0C1210, n8t0C1203, n8t0C1204, n8t0C1206, n8t0C1201, n8t0C1202, n8t0C0903, n8t0C0904, n8t0C0035, n8t0C0086, n8t0C0101, n8t0C0111, n8t0C0142, n8t0C0177, n8t0C0188, n8t0C0607, n8t0C0671, n8t0C0692, n8t0C0882, n8t0C0621, n8t0C0690, n8t0C0711, n8t0C0863, n8t0C0636, n8t0C0709, n8t0C0653, n8t0C0731, n8t0C0669, n8t0C0688, n8t0C0707, n8t0C0729, n8t0C0750, n8t0C1223, n8t0C1225, n8t0C0769, n8t0C1190, n8t0C0787, n8t0C0633, n8t0C0651, n8t0C0667, n8t0C0686, n8t0C0705, n8t0C0727, n8t0C1227]
theorem n8t0Check1228 : check n8t0C1228 n8t0H1228 = true := by rfl
theorem n8t0S1228 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1228.eval a = true := by
  have hh : CNF.eval a n8t0H1228 = true :=
    (n8t0_hint_cons (n8t0S1222 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S0903 a h) (n8t0_hint_cons (n8t0S0904 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0101 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0142 a h) (n8t0_hint_cons (n8t0S0177 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S1223 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0651 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (n8t0_hint_cons (n8t0S1227 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1228 n8t0H1228 n8t0Check1228 a hh2

def n8t0C1229 : Clause := [(168, false), (158, true), (137, true), (16, true)]
def n8t0H1229 : List Clause := [n8t0C0825, n8t0C0826, n8t0C0139, n8t0C0804, n8t0C0785]
theorem n8t0Check1229 : check n8t0C1229 n8t0H1229 = true := by rfl
theorem n8t0S1229 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1229.eval a = true := by
  have hh : CNF.eval a n8t0H1229 = true :=
    (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0139 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0785 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1229 n8t0H1229 n8t0Check1229 a hh2

def n8t0C1230 : Clause := [(17, false), (15, true), (126, true), (11, true), (208, false), (22, false)]
def n8t0H1230 : List Clause := [n8t0C1204, n8t0C1206, n8t0C1201, n8t0C1202, n8t0C1203, n8t0C0121, n8t0C0131, n8t0C0153, n8t0C0178, n8t0C0087, n8t0C0671, n8t0C0050, n8t0C0620, n8t0C0636, n8t0C0653, n8t0C0669, n8t0C0691, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0767, n8t0C0693, n8t0C0712, n8t0C0730, n8t0C0749, n8t0C0769, n8t0C0788, n8t0C0806, n8t0C1229, n8t0C0785, n8t0C0804, n8t0C0063, n8t0C0073, n8t0C0163, n8t0C0566, n8t0C0844, n8t0C0901, n8t0C0863, n8t0C0882, n8t0C0883, n8t0C0100, n8t0C0861, n8t0C1197, n8t0C0842, n8t0C0783, n8t0C0824, n8t0C0802]
theorem n8t0Check1230 : check n8t0C1230 n8t0H1230 = true := by rfl
theorem n8t0S1230 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1230.eval a = true := by
  have hh : CNF.eval a n8t0H1230 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S0121 a h) (n8t0_hint_cons (n8t0S0131 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0178 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1229 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0073 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0566 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0883 a h) (n8t0_hint_cons (n8t0S0100 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0802 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1230 n8t0H1230 n8t0Check1230 a hh2

def n8t0C1231 : Clause := [(177, false), (10, true), (167, true), (17, true), (15, true), (126, true), (11, true), (16, true), (13, true), (12, true)]
def n8t0H1231 : List Clause := [n8t0C0842, n8t0C0843, n8t0C0064, n8t0C0074, n8t0C0821, n8t0C1197, n8t0C0802, n8t0C0783]
theorem n8t0Check1231 : check n8t0C1231 n8t0H1231 = true := by rfl
theorem n8t0S1231 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1231.eval a = true := by
  have hh : CNF.eval a n8t0H1231 = true :=
    (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0783 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1231 n8t0H1231 n8t0Check1231 a hh2

def n8t0C1232 : Clause := [(187, true), (188, true), (208, false)]
def n8t0H1232 : List Clause := [n8t0C0883, n8t0C0901, n8t0C0902, n8t0C0188, n8t0C0880]
theorem n8t0Check1232 : check n8t0C1232 n8t0H1232 = true := by rfl
theorem n8t0S1232 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1232.eval a = true := by
  have hh : CNF.eval a n8t0H1232 = true :=
    (n8t0_hint_cons (n8t0S0883 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0902 a h) (n8t0_hint_cons (n8t0S0188 a h) (n8t0_hint_cons (n8t0S0880 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1232 n8t0H1232 n8t0Check1232 a hh2

def n8t0C1233 : Clause := [(15, true), (126, true), (11, true), (208, false), (22, false)]
def n8t0H1233 : List Clause := [n8t0C1204, n8t0C1206, n8t0C1201, n8t0C1202, n8t0C1203, n8t0C0121, n8t0C0131, n8t0C0153, n8t0C0178, n8t0C0087, n8t0C0671, n8t0C0050, n8t0C0620, n8t0C0636, n8t0C0653, n8t0C0669, n8t0C0691, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0767, n8t0C0693, n8t0C0712, n8t0C0730, n8t0C0749, n8t0C0769, n8t0C0788, n8t0C0806, n8t0C1229, n8t0C0785, n8t0C0804, n8t0C1230, n8t0C0823, n8t0C0845, n8t0C0863, n8t0C1232, n8t0C0861, n8t0C0842, n8t0C1231, n8t0C0570, n8t0C0100, n8t0C0901, n8t0C0882]
theorem n8t0Check1233 : check n8t0C1233 n8t0H1233 = true := by rfl
theorem n8t0S1233 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1233.eval a = true := by
  have hh : CNF.eval a n8t0H1233 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S0121 a h) (n8t0_hint_cons (n8t0S0131 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0178 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1229 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S1230 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S1231 a h) (n8t0_hint_cons (n8t0S0570 a h) (n8t0_hint_cons (n8t0S0100 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0882 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1233 n8t0H1233 n8t0Check1233 a hh2

def n8t0C1234 : Clause := [(15, false), (11, true), (19, true), (13, true), (12, true), (208, false)]
def n8t0H1234 : List Clause := [n8t0C0098, n8t0C0141, n8t0C0142, n8t0C1220, n8t0C0901, n8t0C0863, n8t0C0882]
theorem n8t0Check1234 : check n8t0C1234 n8t0H1234 = true := by rfl
theorem n8t0S1234 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1234.eval a = true := by
  have hh : CNF.eval a n8t0H1234 = true :=
    (n8t0_hint_cons (n8t0S0098 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0142 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0882 a h) (show CNF.eval a [] = true from rfl))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1234 n8t0H1234 n8t0Check1234 a hh2

def n8t0C1235 : Clause := [(76, false), (60, true)]
def n8t0H1235 : List Clause := [n8t0C1201, n8t0C0636, n8t0C0650, n8t0C0651, n8t0C0060, n8t0C0633]
theorem n8t0Check1235 : check n8t0C1235 n8t0H1235 = true := by rfl
theorem n8t0S1235 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1235.eval a = true := by
  have hh : CNF.eval a n8t0H1235 = true :=
    (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S0636 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0651 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0633 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1235 n8t0H1235 n8t0Check1235 a hh2

def n8t0C1236 : Clause := [(137, false), (127, true), (106, true), (8, false)]
def n8t0H1236 : List Clause := [n8t0C0766, n8t0C0767, n8t0C0555, n8t0C0554, n8t0C0745, n8t0C0726]
theorem n8t0Check1236 : check n8t0C1236 n8t0H1236 = true := by rfl
theorem n8t0S1236 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1236.eval a = true := by
  have hh : CNF.eval a n8t0H1236 = true :=
    (n8t0_hint_cons (n8t0S0766 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0555 a h) (n8t0_hint_cons (n8t0S0554 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0726 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1236 n8t0H1236 n8t0Check1236 a hh2

def n8t0C1237 : Clause := [(12, true), (126, false), (106, true), (95, true), (84, true), (8, false)]
def n8t0H1237 : List Clause := [n8t0C0726, n8t0C0745, n8t0C0746, n8t0C0550, n8t0C0724, n8t0C0684, n8t0C0706]
theorem n8t0Check1237 : check n8t0C1237 n8t0H1237 = true := by rfl
theorem n8t0S1237 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1237.eval a = true := by
  have hh : CNF.eval a n8t0H1237 = true :=
    (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0550 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0706 a h) (show CNF.eval a [] = true from rfl))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1237 n8t0H1237 n8t0Check1237 a hh2

def n8t0C1238 : Clause := [(126, false), (106, true), (8, false), (95, true), (84, true)]
def n8t0H1238 : List Clause := [n8t0C1237, n8t0C0118, n8t0C0552, n8t0C0745, n8t0C0705, n8t0C0727]
theorem n8t0Check1238 : check n8t0C1238 n8t0H1238 = true := by rfl
theorem n8t0S1238 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1238.eval a = true := by
  have hh : CNF.eval a n8t0H1238 = true :=
    (n8t0_hint_cons (n8t0S1237 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0552 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0727 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1238 n8t0H1238 n8t0Check1238 a hh2

#print axioms n8t0S1238
end CampaignII.Berge.RUP
