import CampaignII.BergeRUPN8Derive03

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1249 : Clause := [(9, false), (188, true), (30, true), (29, true), (28, true), (27, true), (26, true), (25, true)]
def n8t0H1249 : List Clause := [n8t0C1228, n8t0C1152, n8t0C0085, n8t0C0086, n8t0C0087, n8t0C0088, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C0882, n8t0C0922, n8t0C0941, n8t0C1150, n8t0C0901, n8t0C1131, n8t0C0920, n8t0C1112, n8t0C0939, n8t0C1093, n8t0C0961, n8t0C1074, n8t0C0979, n8t0C1055, n8t0C0998, n8t0C1036, n8t0C1017]
theorem n8t0Check1249 : check n8t0C1249 n8t0H1249 = true := by rfl
theorem n8t0S1249 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1249.eval a = true := by
  have hh : CNF.eval a n8t0H1249 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0085 a h) (n8t0_hint_cons (n8t0S0086 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1249 n8t0H1249 n8t0Check1249 a hh2

def n8t0C1250 : Clause := [(13, true), (126, true), (8, false)]
def n8t0H1250 : List Clause := [n8t0C1204, n8t0C1201, n8t0C1202, n8t0C1210, n8t0C1206, n8t0C0060, n8t0C0071, n8t0C0072, n8t0C0073, n8t0C0074, n8t0C0075, n8t0C0076, n8t0C0077, n8t0C0078, n8t0C0079, n8t0C0080, n8t0C0045, n8t0C0620, n8t0C0633, n8t0C0029, n8t0C0607, n8t0C0618, n8t0C0631, n8t0C0649, n8t0C1235, n8t0C0668, n8t0C1239, n8t0C1177, n8t0C0635, n8t0C0653, n8t0C0670, n8t0C0691, n8t0C0689, n8t0C0710, n8t0C0728, n8t0C0693, n8t0C0712, n8t0C0731, n8t0C0750, n8t0C0747, n8t0C0769, n8t0C0767, n8t0C1192, n8t0C0785, n8t0C0806, n8t0C0804, n8t0C0825, n8t0C0823, n8t0C0844, n8t0C0842, n8t0C0864, n8t0C1249, n8t0C0665, n8t0C1248, n8t0C0687]
theorem n8t0Check1250 : check n8t0C1250 n8t0H1250 = true := by rfl
theorem n8t0S1250 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1250.eval a = true := by
  have hh : CNF.eval a n8t0H1250 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0071 a h) (n8t0_hint_cons (n8t0S0072 a h) (n8t0_hint_cons (n8t0S0073 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0075 a h) (n8t0_hint_cons (n8t0S0076 a h) (n8t0_hint_cons (n8t0S0077 a h) (n8t0_hint_cons (n8t0S0078 a h) (n8t0_hint_cons (n8t0S0079 a h) (n8t0_hint_cons (n8t0S0080 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0029 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0649 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S1239 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S1192 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1249 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S1248 a h) (n8t0_hint_cons (n8t0S0687 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1250 n8t0H1250 n8t0Check1250 a hh2

def n8t0C1251 : Clause := [(126, true), (8, false)]
def n8t0H1251 : List Clause := [n8t0C1204, n8t0C1201, n8t0C1202, n8t0C1206, n8t0C1210, n8t0C0029, n8t0C0045, n8t0C0060, n8t0C0071, n8t0C0072, n8t0C0073, n8t0C0074, n8t0C0075, n8t0C0076, n8t0C0077, n8t0C0078, n8t0C0079, n8t0C0080, n8t0C0002, n8t0C0577, n8t0C0580, n8t0C0585, n8t0C0607, n8t0C0618, n8t0C0631, n8t0C0620, n8t0C0633, n8t0C0649, n8t0C1235, n8t0C0668, n8t0C0635, n8t0C0653, n8t0C0670, n8t0C0689, n8t0C1177, n8t0C0691, n8t0C0710, n8t0C0693, n8t0C0712, n8t0C0731, n8t0C1239, n8t0C0728, n8t0C0750, n8t0C1250, n8t0C0020, n8t0C0084, n8t0C0130, n8t0C0550, n8t0C0517, n8t0C0481, n8t0C0555, n8t0C0582, n8t0C0665, n8t0C0686, n8t0C0589, n8t0C0768, n8t0C0764, n8t0C0587, n8t0C0684, n8t0C0708, n8t0C0596, n8t0C0787, n8t0C0783, n8t0C0594, n8t0C0706, n8t0C1225, n8t0C1236, n8t0C0605, n8t0C0806, n8t0C0802, n8t0C0603, n8t0C0724, n8t0C0785, n8t0C0616, n8t0C0825, n8t0C0821, n8t0C0614, n8t0C0804, n8t0C0629, n8t0C0844, n8t0C0840, n8t0C0627, n8t0C0823, n8t0C0647, n8t0C0863, n8t0C0859, n8t0C0645, n8t0C0842, n8t0C0663, n8t0C0661, n8t0C0861, n8t0C0682, n8t0C0680, n8t0C1232, n8t0C0881, n8t0C0704, n8t0C0702, n8t0C0722, n8t0C0720, n8t0C0744, n8t0C0742, n8t0C0762, n8t0C0760, n8t0C0781, n8t0C0779, n8t0C0800, n8t0C0798, n8t0C0819, n8t0C0817, n8t0C0838, n8t0C0836, n8t0C1244]
theorem n8t0Check1251 : check n8t0C1251 n8t0H1251 = true := by rfl
theorem n8t0S1251 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1251.eval a = true := by
  have hh : CNF.eval a n8t0H1251 = true :=
    (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0029 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0071 a h) (n8t0_hint_cons (n8t0S0072 a h) (n8t0_hint_cons (n8t0S0073 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0075 a h) (n8t0_hint_cons (n8t0S0076 a h) (n8t0_hint_cons (n8t0S0077 a h) (n8t0_hint_cons (n8t0S0078 a h) (n8t0_hint_cons (n8t0S0079 a h) (n8t0_hint_cons (n8t0S0080 a h) (n8t0_hint_cons (n8t0S0002 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0580 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0649 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S1239 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S1250 a h) (n8t0_hint_cons (n8t0S0020 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0130 a h) (n8t0_hint_cons (n8t0S0550 a h) (n8t0_hint_cons (n8t0S0517 a h) (n8t0_hint_cons (n8t0S0481 a h) (n8t0_hint_cons (n8t0S0555 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0768 a h) (n8t0_hint_cons (n8t0S0764 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0706 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S1236 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0603 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0614 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0629 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0627 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0647 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0645 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0661 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0680 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0881 a h) (n8t0_hint_cons (n8t0S0704 a h) (n8t0_hint_cons (n8t0S0702 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0742 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0760 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0836 a h) (n8t0_hint_cons (n8t0S1244 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1251 n8t0H1251 n8t0Check1251 a hh2

def n8t0C1252 : Clause := [(13, false), (8, false)]
def n8t0H1252 : List Clause := [n8t0C1201, n8t0C1202, n8t0C1210, n8t0C1206, n8t0C0060, n8t0C0045, n8t0C0620, n8t0C0633, n8t0C0029, n8t0C0607, n8t0C0618, n8t0C0631, n8t0C0649, n8t0C1235, n8t0C0668, n8t0C0635, n8t0C0653, n8t0C0670, n8t0C0689, n8t0C1251, n8t0C0084, n8t0C0550, n8t0C0665, n8t0C0686, n8t0C0708, n8t0C1238]
theorem n8t0Check1252 : check n8t0C1252 n8t0H1252 = true := by rfl
theorem n8t0S1252 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1252.eval a = true := by
  have hh : CNF.eval a n8t0H1252 = true :=
    (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0029 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0649 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S1251 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0550 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S1238 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1252 n8t0H1252 n8t0Check1252 a hh2

def n8t0C1253 : Clause := [(84, true), (8, false)]
def n8t0H1253 : List Clause := [n8t0C1201, n8t0C1202, n8t0C1210, n8t0C1206, n8t0C0045, n8t0C0620, n8t0C1235, n8t0C0060, n8t0C0633, n8t0C0029, n8t0C0607, n8t0C0618, n8t0C0631, n8t0C0649, n8t0C0668, n8t0C0635, n8t0C0653, n8t0C0670, n8t0C0689, n8t0C1251, n8t0C0687, n8t0C0708, n8t0C1238]
theorem n8t0Check1253 : check n8t0C1253 n8t0H1253 = true := by rfl
theorem n8t0S1253 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1253.eval a = true := by
  have hh : CNF.eval a n8t0H1253 = true :=
    (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0029 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0649 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S1251 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S1238 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1253 n8t0H1253 n8t0Check1253 a hh2

def n8t0C1254 : Clause := [(8, false)]
def n8t0H1254 : List Clause := [n8t0C1210, n8t0C1206, n8t0C1201, n8t0C1202, n8t0C0029, n8t0C0045, n8t0C0060, n8t0C0607, n8t0C0620, n8t0C0635, n8t0C0618, n8t0C1235, n8t0C0633, n8t0C0653, n8t0C0631, n8t0C0670, n8t0C0649, n8t0C0668, n8t0C0689, n8t0C1251, n8t0C1252, n8t0C0745, n8t0C1253, n8t0C0665, n8t0C0082, n8t0C0083, n8t0C0707, n8t0C0726]
theorem n8t0Check1254 : check n8t0C1254 n8t0H1254 = true := by rfl
theorem n8t0S1254 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1254.eval a = true := by
  have hh : CNF.eval a n8t0H1254 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S0029 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0649 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S1251 a h) (n8t0_hint_cons (n8t0S1252 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1253 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1254 n8t0H1254 n8t0Check1254 a hh2

def n8t0C1255 : Clause := [(77, false)]
def n8t0H1255 : List Clause := [n8t0C1254, n8t0C1202, n8t0C0652]
theorem n8t0Check1255 : check n8t0C1255 n8t0H1255 = true := by rfl
theorem n8t0S1255 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1255.eval a = true := by
  have hh : CNF.eval a n8t0H1255 = true :=
    (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S0652 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1255 n8t0H1255 n8t0Check1255 a hh2

def n8t0C1256 : Clause := [(87, false)]
def n8t0H1256 : List Clause := [n8t0C1255, n8t0C1203, n8t0C0672]
theorem n8t0Check1256 : check n8t0C1256 n8t0H1256 = true := by rfl
theorem n8t0S1256 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1256.eval a = true := by
  have hh : CNF.eval a n8t0H1256 = true :=
    (n8t0_hint_cons (n8t0S1255 a h) (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S0672 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1256 n8t0H1256 n8t0Check1256 a hh2

def n8t0C1257 : Clause := [(98, false)]
def n8t0H1257 : List Clause := [n8t0C1256, n8t0C1204, n8t0C0693]
theorem n8t0Check1257 : check n8t0C1257 n8t0H1257 = true := by rfl
theorem n8t0S1257 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1257.eval a = true := by
  have hh : CNF.eval a n8t0H1257 = true :=
    (n8t0_hint_cons (n8t0S1256 a h) (n8t0_hint_cons (n8t0S1204 a h) (n8t0_hint_cons (n8t0S0693 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1257 n8t0H1257 n8t0Check1257 a hh2

def n8t0C1258 : Clause := [(76, false)]
def n8t0H1258 : List Clause := [n8t0C1254, n8t0C1201, n8t0C1206, n8t0C0650, n8t0C1235, n8t0C0635, n8t0C0620, n8t0C0044]
theorem n8t0Check1258 : check n8t0C1258 n8t0H1258 = true := by rfl
theorem n8t0S1258 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1258.eval a = true := by
  have hh : CNF.eval a n8t0H1258 = true :=
    (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S1235 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0044 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1258 n8t0H1258 n8t0Check1258 a hh2

def n8t0C1259 : Clause := [(86, false)]
def n8t0H1259 : List Clause := [n8t0C1258, n8t0C1255, n8t0C0670]
theorem n8t0Check1259 : check n8t0C1259 n8t0H1259 = true := by rfl
theorem n8t0S1259 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1259.eval a = true := by
  have hh : CNF.eval a n8t0H1259 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1255 a h) (n8t0_hint_cons (n8t0S0670 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1259 n8t0H1259 n8t0Check1259 a hh2

def n8t0C1260 : Clause := [(25, true), (30, true), (66, false), (9, false)]
def n8t0H1260 : List Clause := [n8t0C1152, n8t0C1228, n8t0C1210, n8t0C0089, n8t0C0090, n8t0C0091, n8t0C0092, n8t0C0082, n8t0C0084, n8t0C0083, n8t0C0081, n8t0C1220, n8t0C0087, n8t0C0922, n8t0C0088, n8t0C0941, n8t0C0093, n8t0C0094, n8t0C0095, n8t0C0096, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C1074, n8t0C1055, n8t0C1036, n8t0C1017, n8t0C0998, n8t0C1249, n8t0C0979, n8t0C0863, n8t0C0960, n8t0C0319, n8t0C0394, n8t0C0455, n8t0C0501, n8t0C0538, n8t0C0577, n8t0C0579, n8t0C0578, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0581, n8t0C0587, n8t0C0596, n8t0C0586, n8t0C0594, n8t0C0608, n8t0C0593, n8t0C0606, n8t0C0604, n8t0C0619, n8t0C0617, n8t0C0632]
theorem n8t0Check1260 : check n8t0C1260 n8t0H1260 = true := by rfl
theorem n8t0S1260 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1260.eval a = true := by
  have hh : CNF.eval a n8t0H1260 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0089 a h) (n8t0_hint_cons (n8t0S0090 a h) (n8t0_hint_cons (n8t0S0091 a h) (n8t0_hint_cons (n8t0S0092 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0088 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0093 a h) (n8t0_hint_cons (n8t0S0094 a h) (n8t0_hint_cons (n8t0S0095 a h) (n8t0_hint_cons (n8t0S0096 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1249 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S0319 a h) (n8t0_hint_cons (n8t0S0394 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0501 a h) (n8t0_hint_cons (n8t0S0538 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0578 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0581 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0586 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0593 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0604 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S0617 a h) (n8t0_hint_cons (n8t0S0632 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1260 n8t0H1260 n8t0Check1260 a hh2

def n8t0C1261 : Clause := [(14, false), (59, false), (9, false)]
def n8t0H1261 : List Clause := [n8t0C1210, n8t0C0379, n8t0C0440, n8t0C0482, n8t0C0519, n8t0C0579, n8t0C0584, n8t0C0582, n8t0C0589, n8t0C0587, n8t0C0596, n8t0C0594, n8t0C0608, n8t0C0606, n8t0C0619]
theorem n8t0Check1261 : check n8t0C1261 n8t0H1261 = true := by rfl
theorem n8t0S1261 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1261.eval a = true := by
  have hh : CNF.eval a n8t0H1261 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0379 a h) (n8t0_hint_cons (n8t0S0440 a h) (n8t0_hint_cons (n8t0S0482 a h) (n8t0_hint_cons (n8t0S0519 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0619 a h) (show CNF.eval a [] = true from rfl))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1261 n8t0H1261 n8t0Check1261 a hh2

#print axioms n8t0S1261
end CampaignII.Berge.RUP
