import CampaignII.BergeRUPChecker
open Std.Sat
namespace CampaignII.Berge.RUP
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def example1153Target : Clause := [(79, false)]
def example1153Hints : List Clause := [
[(79, false), (8, true)],
[(79, false), (70, true)],
[(7, false), (8, false)],
[(70, false), (7, true)]
]
theorem example1153_check : check example1153Target example1153Hints = true := by rfl
theorem example1153_sound (a : Nat → Bool) (h : ∀ c ∈ example1153Hints, c.eval a = true) : example1153Target.eval a = true :=
  checked_rup _ _ example1153_check a h
#print axioms example1153_sound

def example1302Target : Clause := [(18, true), (21, false), (19, true), (176, true), (197, true)]
def example1302Hints : List Clause := [
[(209, false)],
[(108, false)],
[(86, false)],
[(97, false)],
[(54, false)],
[(76, false)],
[(48, false)],
[(8, false)],
[(339, true)],
[(1, false), (21, false)],
[(5, false), (21, false)],
[(9, false), (21, false)],
[(10, false), (21, false)],
[(11, false), (21, false)],
[(15, false), (21, false)],
[(20, false), (21, false)],
[(21, false), (25, false)],
[(21, false), (26, false)],
[(21, false), (27, false)],
[(21, false), (31, false)],
[(21, false), (32, false)],
[(21, false), (33, false)],
[(37, false), (1, true)],
[(53, false), (48, true), (5, true)],
[(85, false), (76, true), (9, true)],
[(95, false), (85, true), (10, true)],
[(105, false), (95, true), (11, true)],
[(186, false), (176, true), (19, true)],
[(196, false), (186, true), (20, true)],
[(40, false), (37, true)],
[(60, false), (54, true), (53, true)],
[(107, false), (97, true), (11, true)],
[(96, false), (86, true), (10, true)],
[(106, false), (96, true), (11, true)],
[(117, false), (107, true), (106, true)],
[(127, false), (117, true), (106, true)],
[(116, false), (106, true), (105, true)],
[(118, false), (108, true), (107, true)],
[(128, false), (118, true), (117, true)],
[(138, false), (128, true), (127, true)],
[(148, false), (138, true), (15, true)],
[(207, false), (186, true), (197, true)],
[(217, false), (196, true), (21, false), (207, true), (19, true)],
[(22, false), (21, false), (19, true), (176, true), (197, true)],
[(219, false), (209, true), (22, true)],
[(17, true), (18, true), (22, true), (217, true), (53, true), (33, true), (32, true), (31, true), (27, true), (26, true), (25, true), (20, true), (15, true), (11, true), (10, true), (9, true), (19, true), (176, true), (197, true)],
[(0, false), (17, false)],
[(6, false), (17, false)],
[(7, false), (17, false)],
[(16, false), (17, false)],
[(17, false), (28, false)],
[(17, false), (29, false)],
[(17, false), (30, false)],
[(2, false), (17, false), (21, false)],
[(35, false), (0, true)],
[(59, false), (53, true), (6, true)],
[(67, false), (60, true), (7, true)],
[(66, false), (59, true), (7, true)],
[(158, false), (148, true), (16, true)],
[(39, false), (37, true), (2, true)],
[(36, false), (35, true), (1, true)],
[(75, false), (67, true), (8, true)],
[(74, false), (66, true), (8, true)],
[(43, false), (40, true), (39, true)],
[(38, false), (36, true), (2, true)],
[(84, false), (75, true), (9, true)],
[(83, false), (74, true), (9, true)],
[(42, false), (39, true), (38, true)],
[(94, false), (84, true), (10, true)],
[(93, false), (83, true), (10, true)],
[(47, false), (43, true), (42, true)],
[(104, false), (94, true), (11, true)],
[(103, false), (93, true), (11, true)],
[(52, false), (47, true), (5, true)],
[(115, false), (105, true), (104, true)],
[(114, false), (104, true), (103, true)],
[(58, false), (52, true), (6, true)],
[(126, false), (116, true), (115, true)],
[(125, false), (115, true), (114, true)],
[(65, false), (58, true), (7, true)],
[(137, false), (127, true), (126, true)],
[(73, false), (65, true), (8, true)],
[(168, false), (158, true), (137, true), (16, true)],
[(82, false), (73, true), (9, true)],
[(178, false), (168, true), (18, true)],
[(92, false), (82, true), (10, true)],
[(188, false), (178, true), (19, true)],
[(102, false), (92, true), (11, true)],
[(198, false), (188, true), (20, true)],
[(113, false), (103, true), (102, true)],
[(208, false), (198, true), (197, true)],
[(124, false), (114, true), (113, true)],
[(218, false), (208, true), (22, true)],
[(135, false), (125, true), (124, true)],
[(229, false), (219, true), (218, true)],
[(228, false), (218, true), (217, true)],
[(145, false), (135, true), (15, true)],
[(239, false), (229, true), (228, true)],
[(155, false), (145, true), (16, true)],
[(249, false), (239, true), (25, true)],
[(259, false), (249, true), (26, true)],
[(269, false), (259, true), (27, true)],
[(279, false), (269, true), (28, true)],
[(289, false), (279, true), (29, true)],
[(299, false), (289, true), (30, true)],
[(309, false), (299, true), (31, true)],
[(216, true), (299, true), (228, true), (217, true), (30, true), (29, true), (28, true), (27, true), (26, true), (25, true)],
[(319, false), (309, true), (32, true)],
[(216, false), (206, true), (22, true)],
[(329, false), (319, true), (33, true)],
[(206, false), (196, true), (195, true)],
[(339, false), (329, true), (34, true)],
[(195, false), (185, true), (20, true)],
[(13, false), (34, false)],
[(185, false), (175, true), (19, true)],
[(123, false), (113, true), (13, true)],
[(175, false), (165, true), (18, true)],
[(134, false), (124, true), (123, true)],
[(165, false), (155, true), (154, true)],
[(144, false), (134, true), (15, true)],
[(154, false), (144, true), (16, true)]
]
theorem example1302_check : check example1302Target example1302Hints = true := by rfl
theorem example1302_sound (a : Nat → Bool) (h : ∀ c ∈ example1302Hints, c.eval a = true) : example1302Target.eval a = true :=
  checked_rup _ _ example1302_check a h
#print axioms example1302_sound

def example1511Target : Clause := []
def example1511Hints : List Clause := [
[(156, false)],
[(166, true)],
[(17, false)],
[(166, false), (156, true), (17, true)]
]
theorem example1511_check : check example1511Target example1511Hints = true := by rfl
theorem example1511_sound (a : Nat → Bool) (h : ∀ c ∈ example1511Hints, c.eval a = true) : example1511Target.eval a = true :=
  checked_rup _ _ example1511_check a h
#print axioms example1511_sound

end CampaignII.Berge.RUP
