import Submission.Local3Leaf
import Submission.Local3Objective

/-! # Coefficient 5 in the local triple inequality
Each decision leaf proves the same packed objective, under its binary path
assumptions, by a checked nonnegative combination of local constraints.
-/

set_option Elab.async false

namespace Erdos1020.Local3.Coeff5
open Packed
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def obj : Row 220 := ⟨[(21,8),(22,8),(23,8),(24,8),(25,8),(26,8),(28,8),(29,8),(30,8),(31,8),(32,8),(33,8),(34,8),(35,8),(36,8),(37,8),(38,8),(39,8),(42,8),(43,8),(44,8),(46,8),(47,8),(48,8),(49,8),(50,8),(51,8),(151,15),(152,15),(153,15),(155,15),(156,15),(157,15),(158,15),(159,15),(160,15),(172,15),(173,15),(174,15),(176,15),(177,15),(178,15),(179,15),(180,15),(181,15),(187,15),(188,15),(189,15),(191,15),(192,15),(193,15),(194,15),(195,15),(196,15)], [], 405⟩

private def ff0 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.up 6),([32],[177]),8),
  ((.up 6),([33],[178]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 6),([38],[192]),8),
  ((.up 9),([39],[199]),8),
  ((.up 3),([47],[177]),8),
  ((.up 3),([48],[178]),8),
  ((.up 6),([50],[211]),8),
  ((.up 9),([51],[218]),8),
  ((.shift 4 3),([57],[56]),76),
  ((.shift 7 6),([60],[59]),76),
  ((.shift 10 9),([63],[62]),61),
  ((.edgeArm 3 6 9),([177],[56,59,62]),62),
  ((.shift 10 9),([178],[177]),31),
  ((.edgeArm 3 7 9),([180],[56,60,62]),15),
  ((.edgeArm 3 7 10),([181],[56,60,63]),15),
  ((.edgeArm 4 6 9),([192],[57,59,62]),23),
  ((.edgeArm 4 6 10),([193],[57,59,63]),15),
  ((.edgeArm 4 7 9),([195],[57,60,62]),15),
  ((.edgeArm 4 7 10),([196],[57,60,63]),15),
  ((.edgeArm 4 9 10),([199],[57,62,63]),8),
  ((.edgeArm 6 7 9),([211],[59,60,62]),8),
  ((.edgeArm 7 9 10),([218],[60,62,63]),8)]
private def bs0 : List BranchFact := [(29,false,32),(22,false,16),(56,false,168),(59,false,184),(62,false,200)]
private def up0 : Terms 220 := [(21,8),(24,8),(25,8),(26,8),(28,8),(31,8),(34,8),(37,8),(42,8),(43,8),(44,8),(46,8),(49,8),(151,15),(152,15),(153,15),(155,15),(156,15),(157,15),(158,15),(159,15),(160,15),(172,15),(173,15),(174,15),(176,15),(179,15),(187,15),(188,15),(189,15),(191,15),(194,15)]
private def lo0 : Terms 220 := []
private theorem chk0 : checkedLeaf obj ff0 bs0 12 1 up0 lo0 = true := by decide +kernel
private theorem leaf0 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs0) : obj.Holds (val L R) :=
  frameLeaf h obj ff0 bs0 12 1 up0 lo0 chk0 hb

private def ff1 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.up 6),([33],[178]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 10),([37],[198]),8),
  ((.shift 4 3),([38],[32]),8),
  ((.up 10),([38],[199]),1),
  ((.up 6),([39],[193]),8),
  ((.up 3),([48],[178]),8),
  ((.up 10),([50],[218]),2),
  ((.up 6),([51],[212]),8),
  ((.shift 4 3),([57],[56]),38),
  ((.shift 7 6),([60],[59]),38),
  ((.edgeArm 3 6 10),([178],[56,59,63]),31),
  ((.edgeArm 3 7 10),([181],[56,60,63]),15),
  ((.edgeArm 4 6 10),([193],[57,59,63]),23),
  ((.edgeArm 4 7 10),([196],[57,60,63]),15),
  ((.shift 9 8),([199],[198]),1),
  ((.edgeArm 6 7 10),([212],[59,60,63]),8),
  ((.block 0),([],[136]),1),
  ((.arm 0),([],[55]),48),
  ((.block 1),([],[200]),9),
  ((.arm 1),([],[58]),24),
  ((.arm 2),([],[61]),8),
  (.noPartition,([26,58,180,191],[]),8),
  (.noPartition,([28,61,160,192],[]),1),
  (.noPartition,([28,62,157,194],[]),7),
  (.noPartition,([31,58,157,195],[]),8),
  (.noPartition,([32,55,198,200],[]),9),
  (.noPartition,([32,58,160,191],[]),7),
  (.noPartition,([34,55,176,218],[]),1),
  (.noPartition,([34,61,160,177],[]),7),
  (.noPartition,([44,55,179,192],[]),8),
  (.noPartition,([46,55,174,195],[]),7),
  (.noPartition,([46,55,180,189],[]),1),
  (.noPartition,([46,58,136,218],[]),1),
  (.noPartition,([47,55,174,194],[]),8),
  (.noPartition,([49,55,177,189],[]),8),
  (.noPartition,([50,55,176,189],[]),7)]
private def bs1 : List BranchFact := [(29,false,32),(22,false,16),(56,false,84),(59,false,100),(62,true,7),(63,false,92)]
private def up1 : Terms 220 := [(21,8),(24,8),(25,8),(42,8),(43,8),(151,15),(152,15),(153,15),(155,15),(156,15),(158,15),(159,15),(172,15),(173,15),(176,7),(179,7),(180,6),(187,15),(188,15),(192,6)]
private def lo1 : Terms 220 := [(38,1),(46,1),(50,1),(55,1),(189,1)]
private theorem chk1 : checkedLeaf obj ff1 bs1 12 1 up1 lo1 = true := by decide +kernel
private theorem leaf1 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs1) : obj.Holds (val L R) :=
  frameLeaf h obj ff1 bs1 12 1 up1 lo1 chk1 hb

private def ff2 : List FrameFact := [
  ((.shift 7 6),([23],[22]),16),
  ((.shift 7 6),([30],[29]),16),
  ((.shift 10 9),([33],[32]),16),
  ((.shift 4 3),([34],[28]),5),
  ((.shift 4 3),([35],[29]),32),
  ((.shift 7 6),([36],[35]),16),
  ((.shift 4 3),([38],[32]),32),
  ((.shift 10 9),([39],[38]),16),
  ((.shift 6 5),([46],[42]),7),
  ((.shift 10 9),([48],[47]),16),
  ((.shift 7 6),([50],[47]),32),
  ((.shift 10 9),([51],[50]),16),
  ((.arm 0),([],[55]),81),
  ((.arm 1),([],[58]),80),
  ((.arm 2),([],[61]),11),
  (.noPartition,([21,62,178,194],[]),7),
  (.noPartition,([21,63,180,191],[]),9),
  (.noPartition,([24,58,177,196],[]),16),
  (.noPartition,([25,58,176,196],[]),14),
  (.noPartition,([25,58,178,194],[]),2),
  (.noPartition,([26,58,176,195],[]),16),
  (.noPartition,([28,62,160,191],[]),21),
  (.noPartition,([31,58,157,195],[]),14),
  (.noPartition,([31,58,159,193],[]),2),
  (.noPartition,([34,61,156,181],[]),11),
  (.noPartition,([37,58,156,181],[]),7),
  (.noPartition,([37,58,160,177],[]),9),
  (.noPartition,([42,55,180,193],[]),12),
  (.noPartition,([42,55,181,192],[]),12),
  (.noPartition,([43,55,178,194],[]),16),
  (.noPartition,([44,55,177,194],[]),5),
  (.noPartition,([44,55,179,192],[]),11),
  (.noPartition,([46,55,180,189],[]),9),
  (.noPartition,([49,55,173,193],[]),16)]
private def bs2 : List BranchFact := [(29,false,64),(22,false,32),(62,true,28),(63,true,9),(32,false,64),(47,false,64)]
private def up2 : Terms 220 := [(151,30),(152,30),(153,30),(155,30),(156,12),(157,16),(158,30),(159,28),(172,30),(173,14),(174,30),(178,5),(179,19),(187,30),(188,30),(189,21),(192,7)]
private def lo2 : Terms 220 := [(42,1)]
private theorem chk2 : checkedLeaf obj ff2 bs2 12 2 up2 lo2 = true := by decide +kernel
private theorem leaf2 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs2) : obj.Holds (val L R) :=
  frameLeaf h obj ff2 bs2 12 2 up2 lo2 chk2 hb

private def ff3 : List FrameFact := [
  ((.shift 9 8),([47],[46]),1),
  ((.up 7),([47],[211]),1),
  ((.shift 6 5),([211],[205]),1),
  ((.block 0),([],[136]),1),
  (.noPartition,([46,63,136,205],[]),1)]
private def bs3 : List BranchFact := [(63,true,1),(47,true,2)]
private def up3 : Terms 220 := []
private def lo3 : Terms 220 := []
private theorem chk3 : checkedLeaf obj ff3 bs3 4 0 up3 lo3 = true := by decide +kernel
private theorem leaf3 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs3) : obj.Holds (val L R) :=
  frameLeaf h obj ff3 bs3 4 0 up3 lo3 chk3 hb

private def ff4 : List FrameFact := [
  ((.shift 9 8),([32],[31]),1),
  ((.up 4),([32],[168]),1),
  ((.shift 3 2),([168],[147]),1),
  ((.block 1),([],[200]),1),
  (.noPartition,([31,63,147,200],[]),1)]
private def bs4 : List BranchFact := [(63,true,1),(32,true,2)]
private def up4 : Terms 220 := []
private def lo4 : Terms 220 := []
private theorem chk4 : checkedLeaf obj ff4 bs4 4 0 up4 lo4 = true := by decide +kernel
private theorem leaf4 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs4) : obj.Holds (val L R) :=
  frameLeaf h obj ff4 bs4 4 0 up4 lo4 chk4 hb

private def ff5 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.shift 10 9),([48],[47]),8),
  ((.shift 7 6),([50],[47]),16),
  ((.shift 10 9),([51],[50]),8),
  ((.arm 0),([],[55]),40),
  ((.arm 1),([],[58]),35),
  ((.arm 2),([],[61]),24),
  (.noPartition,([21,61,177,196],[]),8),
  (.noPartition,([24,58,178,195],[]),8),
  (.noPartition,([25,59,174,194],[]),8),
  (.noPartition,([26,58,176,195],[]),5),
  (.noPartition,([26,59,173,194],[]),3),
  (.noPartition,([28,61,157,195],[]),1),
  (.noPartition,([28,61,160,192],[]),7),
  (.noPartition,([31,58,156,196],[]),2),
  (.noPartition,([31,59,160,188],[]),6),
  (.noPartition,([32,58,157,194],[]),4),
  (.noPartition,([32,59,158,189],[]),4),
  (.noPartition,([33,59,159,187],[]),8),
  (.noPartition,([34,61,156,181],[]),7),
  (.noPartition,([34,61,160,177],[]),1),
  (.noPartition,([37,58,159,178],[]),7),
  (.noPartition,([37,58,160,177],[]),1),
  (.noPartition,([38,59,153,179],[]),8),
  (.noPartition,([39,58,155,180],[]),4),
  (.noPartition,([39,58,158,177],[]),4),
  (.noPartition,([42,55,180,193],[]),8),
  (.noPartition,([43,55,181,191],[]),8),
  (.noPartition,([44,55,176,195],[]),1),
  (.noPartition,([44,55,179,192],[]),7),
  (.noPartition,([46,55,173,196],[]),5),
  (.noPartition,([46,55,180,189],[]),3),
  (.noPartition,([49,55,173,193],[]),7),
  (.noPartition,([49,55,174,192],[]),1)]
private def bs5 : List BranchFact := [(29,false,32),(22,false,16),(59,true,37),(47,false,32)]
private def up5 : Terms 220 := [(151,15),(152,15),(153,7),(155,11),(156,6),(157,10),(158,7),(172,15),(174,6),(176,9),(177,1),(187,7),(188,9),(189,8),(191,7)]
private def lo5 : Terms 220 := []
private theorem chk5 : checkedLeaf obj ff5 bs5 11 1 up5 lo5 = true := by decide +kernel
private theorem leaf5 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs5) : obj.Holds (val L R) :=
  frameLeaf h obj ff5 bs5 11 1 up5 lo5 chk5 hb

private def ff6 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 7),([44],[206]),8),
  ((.shift 6 5),([47],[43]),29),
  ((.shift 9 8),([47],[46]),7),
  ((.up 3),([47],[177]),5),
  ((.up 4),([47],[192]),5),
  ((.up 7),([47],[211]),37),
  ((.up 10),([47],[215]),8),
  ((.up 7),([48],[212]),8),
  ((.up 10),([49],[217]),8),
  ((.up 10),([50],[218]),8),
  ((.up 5),([51],[206]),8),
  ((.shift 9 8),([177],[176]),12),
  ((.shift 9 8),([192],[191]),8),
  ((.shift 6 5),([210],[204]),8),
  ((.shift 6 5),([211],[205]),16),
  ((.shift 9 8),([211],[210]),8),
  ((.shift 6 5),([212],[206]),8),
  ((.shift 9 8),([218],[217]),8),
  ((.block 0),([],[136]),40),
  ((.arm 0),([],[55]),106),
  ((.arm 1),([],[58]),31),
  ((.arm 2),([],[61]),40),
  (.noPartition,([21,61,178,195],[]),8),
  (.noPartition,([26,58,177,194],[]),8),
  (.noPartition,([28,61,160,192],[]),8),
  (.noPartition,([31,55,189,211],[]),5),
  (.noPartition,([31,58,160,192],[]),4),
  (.noPartition,([32,55,193,204],[]),8),
  (.noPartition,([33,55,191,205],[]),8),
  (.noPartition,([34,55,179,215],[]),8),
  (.noPartition,([37,55,174,211],[]),8),
  (.noPartition,([38,58,160,176],[]),4),
  (.noPartition,([38,59,153,179],[]),5),
  (.noPartition,([39,55,176,205],[]),8),
  (.noPartition,([42,55,180,193],[]),7),
  (.noPartition,([43,55,176,196],[]),15),
  (.noPartition,([43,55,178,194],[]),7),
  (.noPartition,([43,55,181,191],[]),15),
  (.noPartition,([46,55,174,195],[]),7),
  (.noPartition,([46,55,180,189],[]),8),
  (.noPartition,([47,55,179,189],[]),3),
  (.noPartition,([47,58,136,217],[]),16),
  (.noPartition,([47,61,136,206],[]),24)]
private def bs6 : List BranchFact := [(29,false,32),(22,false,16),(59,true,5),(47,true,124)]
private def up6 : Terms 220 := [(24,8),(25,8),(42,1),(151,15),(152,15),(153,10),(155,15),(156,15),(157,15),(158,15),(159,15),(172,15),(173,15),(187,15),(188,15)]
private def lo6 : Terms 220 := [(31,1),(38,1),(47,2),(55,1),(58,1),(160,1),(179,1),(189,1)]
private theorem chk6 : checkedLeaf obj ff6 bs6 12 1 up6 lo6 = true := by decide +kernel
private theorem leaf6 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs6) : obj.Holds (val L R) :=
  frameLeaf h obj ff6 bs6 12 1 up6 lo6 chk6 hb

private def ff7 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 10 9),([33],[32]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.shift 4 3),([38],[32]),16),
  ((.shift 10 9),([39],[38]),8),
  ((.shift 10 9),([178],[177]),1),
  ((.shift 7 6),([196],[193]),1),
  ((.arm 0),([],[55]),48),
  ((.arm 1),([],[58]),40),
  ((.arm 2),([],[61]),24),
  (.noPartition,([21,61,177,196],[]),1),
  (.noPartition,([21,61,180,193],[]),7),
  (.noPartition,([24,58,177,196],[]),6),
  (.noPartition,([24,58,181,192],[]),2),
  (.noPartition,([25,58,178,194],[]),7),
  (.noPartition,([25,58,179,193],[]),1),
  (.noPartition,([26,58,176,195],[]),7),
  (.noPartition,([26,58,179,192],[]),1),
  (.noPartition,([28,61,159,193],[]),8),
  (.noPartition,([31,58,156,196],[]),1),
  (.noPartition,([31,58,160,192],[]),7),
  (.noPartition,([34,61,160,177],[]),8),
  (.noPartition,([37,58,157,180],[]),8),
  (.noPartition,([42,55,181,192],[]),5),
  (.noPartition,([42,56,156,196],[]),3),
  (.noPartition,([43,55,181,191],[]),8),
  (.noPartition,([44,56,156,194],[]),8),
  (.noPartition,([46,55,173,196],[]),3),
  (.noPartition,([46,56,159,189],[]),5),
  (.noPartition,([47,55,179,189],[]),8),
  (.noPartition,([48,55,172,195],[]),8),
  (.noPartition,([49,55,177,189],[]),1),
  (.noPartition,([49,55,178,188],[]),7),
  (.noPartition,([50,56,153,191],[]),7),
  (.noPartition,([50,56,155,189],[]),1),
  (.noPartition,([51,55,176,188],[]),8)]
private def bs7 : List BranchFact := [(29,false,32),(22,false,16),(56,true,24),(32,false,32)]
private def up7 : Terms 220 := [(151,15),(152,15),(153,8),(155,14),(156,3),(157,7),(158,15),(159,2),(172,7),(173,12),(174,15),(179,5),(187,15)]
private def lo7 : Terms 220 := []
private theorem chk7 : checkedLeaf obj ff7 bs7 11 1 up7 lo7 = true := by decide +kernel
private theorem leaf7 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs7) : obj.Holds (val L R) :=
  frameLeaf h obj ff7 bs7 11 1 up7 lo7 chk7 hb

private def ff8 : List FrameFact := [
  ((.shift 7 6),([23],[22]),8),
  ((.up 4),([26],[148]),8),
  ((.up 4),([28],[164]),1),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 3 2),([32],[25]),37),
  ((.up 4),([32],[168]),16),
  ((.up 7),([32],[180]),1),
  ((.up 4),([33],[169]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 10),([37],[198]),8),
  ((.up 10),([38],[199]),8),
  ((.up 2),([39],[148]),8),
  ((.shift 7 6),([160],[157]),1),
  ((.shift 9 8),([168],[167]),16),
  ((.shift 3 2),([169],[148]),8),
  ((.shift 3 2),([177],[156]),1),
  ((.shift 9 8),([177],[176]),7),
  ((.shift 9 8),([180],[179]),16),
  ((.shift 3 2),([181],[160]),1),
  ((.shift 9 8),([199],[198]),8),
  ((.arm 0),([],[55]),54),
  ((.block 1),([],[200]),40),
  ((.arm 1),([],[58]),76),
  ((.arm 2),([],[61]),39),
  (.noPartition,([25,58,176,196],[]),15),
  (.noPartition,([25,58,178,194],[]),15),
  (.noPartition,([25,58,179,193],[]),15),
  (.noPartition,([28,61,157,195],[]),7),
  (.noPartition,([32,55,198,200],[]),16),
  (.noPartition,([32,58,160,191],[]),15),
  (.noPartition,([32,61,148,200],[]),24),
  (.noPartition,([34,61,156,181],[]),8),
  (.noPartition,([42,55,181,192],[]),7),
  (.noPartition,([44,55,179,192],[]),8),
  (.noPartition,([46,55,174,195],[]),8),
  (.noPartition,([47,55,179,189],[]),8),
  (.noPartition,([48,58,159,167],[]),8),
  (.noPartition,([49,55,174,192],[]),1),
  (.noPartition,([49,56,157,188],[]),8),
  (.noPartition,([50,55,176,189],[]),7),
  (.noPartition,([50,56,157,187],[]),1),
  (.noPartition,([51,58,156,167],[]),8)]
private def bs8 : List BranchFact := [(29,false,32),(22,false,16),(56,true,9),(32,true,101)]
private def up8 : Terms 220 := [(21,8),(24,8),(31,8),(42,1),(43,8),(151,15),(152,15),(153,15),(155,15),(158,15),(159,7),(164,1),(172,15),(173,15),(174,6),(177,7),(187,14),(188,7)]
private def lo8 : Terms 220 := [(49,1),(55,1),(181,1),(192,1)]
private theorem chk8 : checkedLeaf obj ff8 bs8 12 1 up8 lo8 = true := by decide +kernel
private theorem leaf8 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs8) : obj.Holds (val L R) :=
  frameLeaf h obj ff8 bs8 12 1 up8 lo8 chk8 hb

private def ff9 : List FrameFact := [
  ((.up 7),([22],[154]),25),
  ((.up 9),([22],[156]),1),
  ((.shift 7 6),([30],[29]),16),
  ((.shift 4 3),([35],[29]),32),
  ((.shift 7 6),([36],[35]),16),
  ((.up 7),([37],[194]),7),
  ((.up 7),([47],[211]),16),
  ((.up 9),([48],[215]),16),
  ((.up 6),([50],[211]),16),
  ((.up 9),([51],[218]),16),
  ((.shift 7 6),([60],[59]),48),
  ((.shift 10 9),([63],[62]),37),
  ((.edgeArm 3 6 9),([177],[56,59,62]),21),
  ((.edgeArm 4 6 9),([192],[57,59,62]),3),
  ((.edgeArm 4 6 10),([193],[57,59,63]),5),
  ((.edgeArm 6 7 9),([211],[59,60,62]),32),
  ((.edgeArm 6 9 10),([215],[59,62,63]),16),
  ((.edgeArm 7 9 10),([218],[60,62,63]),16),
  ((.arm 0),([],[55]),59),
  ((.arm 1),([],[58]),120),
  ((.block 2),([],[219]),24),
  ((.arm 2),([],[61]),96),
  (.noPartition,([22,61,173,196],[]),13),
  (.noPartition,([22,61,174,195],[]),14),
  (.noPartition,([22,61,180,189],[]),30),
  (.noPartition,([22,61,181,188],[]),14),
  (.noPartition,([23,61,178,188],[]),16),
  (.noPartition,([25,58,181,191],[]),16),
  (.noPartition,([26,58,179,192],[]),16),
  (.noPartition,([28,57,154,219],[]),8),
  (.noPartition,([28,61,159,193],[]),8),
  (.noPartition,([31,58,156,196],[]),15),
  (.noPartition,([31,58,159,193],[]),1),
  (.noPartition,([32,58,157,194],[]),7),
  (.noPartition,([32,58,160,191],[]),9),
  (.noPartition,([33,58,156,194],[]),16),
  (.noPartition,([34,56,154,219],[]),16),
  (.noPartition,([37,58,160,177],[]),9),
  (.noPartition,([38,58,157,179],[]),3),
  (.noPartition,([38,58,160,176],[]),13),
  (.noPartition,([39,58,159,176],[]),15),
  (.noPartition,([39,61,154,173],[]),1),
  (.noPartition,([43,55,176,196],[]),2),
  (.noPartition,([43,55,178,194],[]),14),
  (.noPartition,([44,55,179,192],[]),11),
  (.noPartition,([44,56,159,191],[]),5),
  (.noPartition,([46,55,174,195],[]),16),
  (.noPartition,([49,55,173,193],[]),16)]
private def bs9 : List BranchFact := [(29,false,64),(22,true,81),(59,false,125),(62,false,125)]
private def up9 : Terms 220 := [(21,16),(24,16),(42,16),(151,30),(152,30),(153,30),(155,30),(157,20),(158,30),(159,1),(172,30),(187,30)]
private def lo9 : Terms 220 := [(160,1)]
private theorem chk9 : checkedLeaf obj ff9 bs9 13 2 up9 lo9 = true := by decide +kernel
private theorem leaf9 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs9) : obj.Holds (val L R) :=
  frameLeaf h obj ff9 bs9 13 2 up9 lo9 chk9 hb

private def ff10 : List FrameFact := [
  ((.up 10),([22],[157]),36),
  ((.shift 7 6),([30],[29]),16),
  ((.up 6),([33],[178]),16),
  ((.shift 4 3),([35],[29]),32),
  ((.shift 7 6),([36],[35]),16),
  ((.up 6),([39],[193]),16),
  ((.up 7),([44],[206]),11),
  ((.up 10),([46],[214]),16),
  ((.shift 9 8),([47],[46]),11),
  ((.up 3),([48],[178]),16),
  ((.up 10),([49],[217]),5),
  ((.up 6),([51],[212]),16),
  ((.shift 4 3),([57],[56]),30),
  ((.shift 7 6),([60],[59]),76),
  ((.edgeArm 3 6 10),([178],[56,59,63]),108),
  ((.edgeArm 3 7 10),([181],[56,60,63]),30),
  ((.shift 4 3),([193],[178]),46),
  ((.edgeArm 4 7 10),([196],[57,60,63]),30),
  ((.edgeArm 6 7 10),([212],[59,60,63]),16),
  ((.block 0),([],[136]),32),
  ((.arm 0),([],[55]),16),
  ((.arm 1),([],[58]),101),
  ((.arm 2),([],[61]),35),
  (.noPartition,([22,61,174,195],[]),19),
  (.noPartition,([22,62,179,189],[]),14),
  (.noPartition,([23,62,176,189],[]),16),
  (.noPartition,([26,58,176,195],[]),9),
  (.noPartition,([26,58,180,191],[]),7),
  (.noPartition,([28,62,157,194],[]),16),
  (.noPartition,([31,58,157,195],[]),2),
  (.noPartition,([31,58,160,192],[]),14),
  (.noPartition,([32,58,157,194],[]),14),
  (.noPartition,([32,58,160,191],[]),2),
  (.noPartition,([34,61,157,180],[]),16),
  (.noPartition,([37,58,157,180],[]),7),
  (.noPartition,([37,58,160,177],[]),9),
  (.noPartition,([38,58,157,179],[]),11),
  (.noPartition,([38,58,160,176],[]),5),
  (.noPartition,([44,55,179,192],[]),5),
  (.noPartition,([46,62,136,206],[]),11),
  (.noPartition,([47,58,136,217],[]),5),
  (.noPartition,([49,55,174,192],[]),11),
  (.noPartition,([50,58,136,214],[]),16)]
private def bs10 : List BranchFact := [(29,false,64),(22,true,53),(59,false,200),(62,true,57),(63,false,184),(56,false,168)]
private def up10 : Terms 220 := [(21,16),(24,16),(25,16),(42,16),(43,16),(151,30),(152,30),(153,30),(155,30),(156,30),(158,30),(159,30),(172,30),(173,30),(177,21),(187,30),(188,30),(191,21)]
private def lo10 : Terms 220 := []
private theorem chk10 : checkedLeaf obj ff10 bs10 13 2 up10 lo10 = true := by decide +kernel
private theorem leaf10 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs10) : obj.Holds (val L R) :=
  frameLeaf h obj ff10 bs10 13 2 up10 lo10 chk10 hb

private def ff11 : List FrameFact := [
  ((.shift 6 5),([22],[21]),9),
  ((.up 4),([22],[144]),18),
  ((.up 7),([22],[154]),19),
  ((.up 10),([22],[157]),6),
  ((.up 10),([25],[163]),7),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 10),([38],[199]),6),
  ((.up 7),([46],[210]),1),
  ((.up 10),([46],[214]),2),
  ((.up 7),([48],[212]),8),
  ((.up 10),([49],[217]),2),
  ((.up 6),([51],[212]),8),
  ((.shift 7 6),([60],[59]),16),
  ((.shift 6 5),([144],[143]),6),
  ((.shift 6 5),([154],[150]),2),
  ((.shift 6 5),([193],[189]),4),
  ((.shift 6 5),([210],[204]),1),
  ((.edgeArm 6 7 10),([212],[59,60,63]),16),
  ((.arm 0),([],[55]),4),
  ((.block 1),([],[200]),13),
  ((.arm 1),([],[58]),32),
  ((.block 2),([],[219]),8),
  ((.arm 2),([],[61]),63),
  (.noPartition,([21,61,177,196],[]),7),
  (.noPartition,([21,61,178,195],[]),9),
  (.noPartition,([21,62,181,191],[]),1),
  (.noPartition,([22,61,173,196],[]),8),
  (.noPartition,([22,61,180,189],[]),7),
  (.noPartition,([22,61,181,188],[]),7),
  (.noPartition,([22,62,179,189],[]),7),
  (.noPartition,([22,62,181,187],[]),7),
  (.noPartition,([23,62,174,191],[]),8),
  (.noPartition,([24,56,199,200],[]),6),
  (.noPartition,([25,56,193,204],[]),1),
  (.noPartition,([26,58,179,192],[]),8),
  (.noPartition,([28,61,160,192],[]),7),
  (.noPartition,([28,62,157,194],[]),1),
  (.noPartition,([31,58,159,193],[]),8),
  (.noPartition,([32,58,157,194],[]),8),
  (.noPartition,([33,61,154,188],[]),8),
  (.noPartition,([34,56,154,219],[]),8),
  (.noPartition,([37,56,163,200],[]),7),
  (.noPartition,([37,62,154,174],[]),1),
  (.noPartition,([38,56,150,214],[]),2),
  (.noPartition,([39,58,158,177],[]),8),
  (.noPartition,([42,56,157,195],[]),6),
  (.noPartition,([42,56,159,193],[]),2),
  (.noPartition,([43,56,144,217],[]),2),
  (.noPartition,([43,56,157,194],[]),6),
  (.noPartition,([44,61,144,180],[]),8),
  (.noPartition,([46,56,159,189],[]),5),
  (.noPartition,([47,56,160,187],[]),8),
  (.noPartition,([49,62,143,178],[]),6),
  (.noPartition,([50,55,174,191],[]),4),
  (.noPartition,([50,56,153,191],[]),2),
  (.noPartition,([50,61,144,174],[]),2)]
private def bs11 : List BranchFact := [(29,false,32),(22,true,80),(59,false,32),(62,true,31),(63,false,16),(56,true,55)]
private def up11 : Terms 220 := [(24,2),(151,15),(152,15),(153,13),(155,15),(156,15),(158,7),(172,15),(173,7),(176,15)]
private def lo11 : Terms 220 := []
private theorem chk11 : checkedLeaf obj ff11 bs11 12 1 up11 lo11 = true := by decide +kernel
private theorem leaf11 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs11) : obj.Holds (val L R) :=
  frameLeaf h obj ff11 bs11 12 1 up11 lo11 chk11 hb

private def ff12 : List FrameFact := [
  ((.shift 6 5),([22],[21]),38),
  ((.up 3),([22],[138]),13),
  ((.up 4),([22],[144]),11),
  ((.up 7),([22],[154]),31),
  ((.up 4),([25],[147]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.up 3),([38],[168]),6),
  ((.up 7),([42],[204]),8),
  ((.up 7),([43],[205]),8),
  ((.up 7),([47],[211]),8),
  ((.shift 6 5),([138],[137]),5),
  ((.shift 6 5),([144],[143]),4),
  ((.block 0),([],[136]),24),
  ((.block 1),([],[200]),14),
  ((.arm 1),([],[58]),11),
  ((.arm 2),([],[61]),64),
  (.noPartition,([21,61,177,196],[]),7),
  (.noPartition,([21,61,180,193],[]),15),
  (.noPartition,([21,61,181,192],[]),2),
  (.noPartition,([21,62,176,196],[]),8),
  (.noPartition,([21,62,181,191],[]),7),
  (.noPartition,([21,63,176,195],[]),7),
  (.noPartition,([22,61,181,188],[]),6),
  (.noPartition,([22,62,174,194],[]),15),
  (.noPartition,([22,62,179,189],[]),6),
  (.noPartition,([22,63,172,195],[]),8),
  (.noPartition,([22,63,179,188],[]),1),
  (.noPartition,([23,61,177,189],[]),8),
  (.noPartition,([24,63,168,200],[]),6),
  (.noPartition,([26,58,179,192],[]),8),
  (.noPartition,([28,63,159,191],[]),8),
  (.noPartition,([31,62,154,189],[]),1),
  (.noPartition,([31,63,147,200],[]),7),
  (.noPartition,([32,63,154,187],[]),8),
  (.noPartition,([33,61,147,200],[]),1),
  (.noPartition,([33,62,154,187],[]),7),
  (.noPartition,([34,62,158,178],[]),8),
  (.noPartition,([37,58,159,178],[]),1),
  (.noPartition,([37,63,154,173],[]),7),
  (.noPartition,([38,58,158,178],[]),2),
  (.noPartition,([39,61,154,173],[]),8),
  (.noPartition,([44,61,136,211],[]),8),
  (.noPartition,([46,63,136,205],[]),8),
  (.noPartition,([48,62,136,204],[]),8),
  (.noPartition,([49,62,143,178],[]),3),
  (.noPartition,([49,63,137,192],[]),5),
  (.noPartition,([50,61,143,178],[]),1),
  (.noPartition,([50,63,144,172],[]),7),
  (.noPartition,([51,61,138,188],[]),8)]
private def bs12 : List BranchFact := [(29,false,32),(22,true,121),(62,true,63),(63,true,72)]
private def up12 : Terms 220 := [(24,2),(151,15),(152,15),(153,15),(155,15),(156,15),(157,15),(158,5),(159,6),(160,15)]
private def lo12 : Terms 220 := []
private theorem chk12 : checkedLeaf obj ff12 bs12 12 1 up12 lo12 = true := by decide +kernel
private theorem leaf12 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs12) : obj.Holds (val L R) :=
  frameLeaf h obj ff12 bs12 12 1 up12 lo12 chk12 hb

private def ff13 : List FrameFact := [
  ((.shift 6 5),([22],[21]),2),
  ((.up 7),([22],[154]),7),
  ((.up 4),([28],[164]),8),
  ((.shift 7 6),([30],[29]),8),
  ((.shift 4 3),([35],[29]),16),
  ((.shift 7 6),([36],[35]),8),
  ((.shift 4 3),([38],[32]),2),
  ((.shift 4 3),([39],[33]),3),
  ((.shift 10 9),([48],[47]),8),
  ((.up 9),([49],[216]),4),
  ((.up 10),([49],[217]),4),
  ((.shift 7 6),([50],[47]),16),
  ((.shift 10 9),([51],[50]),8),
  ((.shift 6 5),([154],[150]),7),
  ((.block 0),([],[136]),8),
  ((.arm 0),([],[55]),16),
  ((.arm 1),([],[58]),37),
  ((.block 2),([],[219]),8),
  ((.arm 2),([],[61]),64),
  (.noPartition,([21,61,177,196],[]),10),
  (.noPartition,([22,61,173,196],[]),5),
  (.noPartition,([22,61,174,195],[]),12),
  (.noPartition,([22,61,180,189],[]),15),
  (.noPartition,([22,61,181,188],[]),7),
  (.noPartition,([23,59,164,219],[]),8),
  (.noPartition,([25,58,179,193],[]),5),
  (.noPartition,([25,59,174,194],[]),3),
  (.noPartition,([26,58,176,195],[]),3),
  (.noPartition,([26,59,173,194],[]),2),
  (.noPartition,([26,59,179,188],[]),4),
  (.noPartition,([31,58,159,193],[]),8),
  (.noPartition,([32,58,157,194],[]),4),
  (.noPartition,([32,58,160,191],[]),6),
  (.noPartition,([33,59,158,188],[]),4),
  (.noPartition,([33,61,150,192],[]),7),
  (.noPartition,([34,61,159,178],[]),7),
  (.noPartition,([34,61,160,177],[]),1),
  (.noPartition,([37,59,160,173],[]),8),
  (.noPartition,([38,58,158,178],[]),6),
  (.noPartition,([39,58,156,179],[]),4),
  (.noPartition,([42,55,181,192],[]),8),
  (.noPartition,([43,55,178,194],[]),2),
  (.noPartition,([43,55,179,193],[]),2),
  (.noPartition,([43,59,136,217],[]),4),
  (.noPartition,([44,55,177,194],[]),4),
  (.noPartition,([44,59,136,216],[]),4)]
private def bs13 : List BranchFact := [(29,false,32),(22,true,40),(59,true,37),(47,false,32)]
private def up13 : Terms 220 := [(24,8),(39,1),(46,8),(58,1),(151,15),(152,15),(153,15),(155,15),(156,11),(157,11),(158,5),(172,15),(176,12),(187,15),(191,9)]
private def lo13 : Terms 220 := [(26,1)]
private theorem chk13 : checkedLeaf obj ff13 bs13 11 1 up13 lo13 = true := by decide +kernel
private theorem leaf13 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs13) : obj.Holds (val L R) :=
  frameLeaf h obj ff13 bs13 11 1 up13 lo13 chk13 hb

private def ff14 : List FrameFact := [
  ((.shift 6 5),([22],[21]),85),
  ((.up 7),([22],[154]),32),
  ((.up 10),([25],[163]),2),
  ((.shift 7 6),([30],[29]),16),
  ((.shift 4 3),([35],[29]),32),
  ((.shift 7 6),([36],[35]),16),
  ((.up 7),([44],[206]),16),
  ((.up 3),([47],[177]),47),
  ((.up 4),([47],[192]),32),
  ((.up 7),([47],[211]),31),
  ((.up 10),([47],[215]),14),
  ((.up 7),([48],[212]),16),
  ((.up 10),([49],[217]),16),
  ((.up 10),([50],[218]),16),
  ((.up 5),([51],[206]),16),
  ((.shift 6 5),([154],[150]),32),
  ((.shift 9 8),([211],[210]),2),
  ((.shift 6 5),([212],[206]),16),
  ((.shift 9 8),([218],[217]),16),
  ((.block 0),([],[136]),80),
  ((.arm 0),([],[55]),45),
  ((.arm 1),([],[58]),97),
  ((.arm 2),([],[61]),215),
  (.noPartition,([21,61,177,196],[]),30),
  (.noPartition,([21,61,178,195],[]),11),
  (.noPartition,([21,61,180,193],[]),30),
  (.noPartition,([21,61,181,192],[]),30),
  (.noPartition,([23,61,177,189],[]),15),
  (.noPartition,([23,61,178,188],[]),1),
  (.noPartition,([24,58,178,195],[]),16),
  (.noPartition,([25,59,174,194],[]),14),
  (.noPartition,([26,58,177,194],[]),16),
  (.noPartition,([28,61,160,192],[]),16),
  (.noPartition,([31,55,189,211],[]),13),
  (.noPartition,([31,58,157,195],[]),3),
  (.noPartition,([32,55,189,210],[]),2),
  (.noPartition,([32,58,160,191],[]),14),
  (.noPartition,([33,61,150,192],[]),16),
  (.noPartition,([34,55,179,215],[]),14),
  (.noPartition,([34,61,159,178],[]),2),
  (.noPartition,([37,55,174,211],[]),16),
  (.noPartition,([38,58,157,179],[]),16),
  (.noPartition,([39,61,150,177],[]),16),
  (.noPartition,([47,58,136,217],[]),32),
  (.noPartition,([47,61,136,206],[]),48)]
private def bs14 : List BranchFact := [(29,false,64),(22,true,101),(59,true,14),(47,true,188)]
private def up14 : Terms 220 := [(42,16),(43,16),(46,16),(151,30),(152,30),(153,30),(155,30),(156,30),(157,11),(158,30),(159,28),(163,2),(172,30),(173,30),(176,30),(187,30),(188,29),(191,16)]
private def lo14 : Terms 220 := []
private theorem chk14 : checkedLeaf obj ff14 bs14 13 2 up14 lo14 = true := by decide +kernel
private theorem leaf14 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs14) : obj.Holds (val L R) :=
  frameLeaf h obj ff14 bs14 13 2 up14 lo14 chk14 hb

private def ff15 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.shift 3 2),([29],[22]),52),
  ((.up 4),([29],[165]),46),
  ((.up 7),([29],[175]),30),
  ((.up 9),([29],[177]),11),
  ((.up 10),([29],[178]),2),
  ((.up 4),([30],[166]),8),
  ((.up 4),([32],[168]),8),
  ((.up 9),([33],[184]),8),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.up 7),([43],[205]),3),
  ((.shift 4 3),([57],[56]),8),
  ((.shift 10 9),([63],[62]),23),
  ((.shift 6 5),([165],[164]),46),
  ((.shift 3 2),([166],[145]),8),
  ((.edgeArm 3 4 9),([168],[56,57,62]),8),
  ((.shift 6 5),([175],[171]),29),
  ((.shift 3 2),([177],[156]),1),
  ((.shift 6 5),([177],[173]),2),
  ((.edgeArm 3 6 9),([177],[56,59,62]),9),
  ((.shift 3 2),([178],[157]),1),
  ((.shift 6 5),([178],[174]),8),
  ((.edgeArm 3 7 9),([180],[56,60,62]),15),
  ((.edgeArm 3 7 10),([181],[56,60,63]),15),
  ((.edgeArm 3 9 10),([184],[56,62,63]),8),
  ((.shift 6 5),([190],[186]),8),
  ((.block 0),([],[136]),2),
  ((.arm 0),([],[55]),53),
  ((.arm 1),([],[58]),32),
  ((.block 2),([],[219]),70),
  ((.arm 2),([],[61]),93),
  (.noPartition,([22,60,164,219],[]),30),
  (.noPartition,([22,61,173,196],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([25,59,179,189],[]),2),
  (.noPartition,([25,61,171,193],[]),6),
  (.noPartition,([26,61,171,192],[]),7),
  (.noPartition,([26,61,175,188],[]),1),
  (.noPartition,([28,61,159,193],[]),8),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,159,189],[]),7),
  (.noPartition,([31,55,193,205],[]),1),
  (.noPartition,([31,59,160,188],[]),7),
  (.noPartition,([37,58,160,177],[]),8),
  (.noPartition,([38,61,157,171],[]),8),
  (.noPartition,([39,61,156,171],[]),8),
  (.noPartition,([43,55,178,194],[]),6),
  (.noPartition,([44,55,179,192],[]),8),
  (.noPartition,([47,55,174,194],[]),8),
  (.noPartition,([48,55,173,194],[]),2),
  (.noPartition,([48,55,179,188],[]),5),
  (.noPartition,([48,61,136,205],[]),2),
  (.noPartition,([49,55,177,189],[]),6),
  (.noPartition,([49,55,178,188],[]),2),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,61,156,164],[]),8)]
private def bs15 : List BranchFact := [(29,true,179),(56,false,63),(62,false,63)]
private def up15 : Terms 220 := [(21,8),(24,8),(42,8),(46,8),(151,15),(152,15),(153,15),(155,15),(158,15),(172,15),(176,15),(187,15),(191,15)]
private def lo15 : Terms 220 := [(29,1),(43,1),(48,1),(55,1),(194,1)]
private theorem chk15 : checkedLeaf obj ff15 bs15 12 1 up15 lo15 = true := by decide +kernel
private theorem leaf15 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs15) : obj.Holds (val L R) :=
  frameLeaf h obj ff15 bs15 12 1 up15 lo15 chk15 hb

private def ff16 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.shift 3 2),([29],[22]),37),
  ((.up 4),([29],[165]),47),
  ((.up 7),([29],[175]),39),
  ((.up 10),([29],[178]),17),
  ((.up 4),([30],[166]),8),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.shift 3 2),([164],[143]),14),
  ((.shift 3 2),([165],[144]),7),
  ((.shift 6 5),([165],[164]),40),
  ((.shift 3 2),([166],[145]),8),
  ((.shift 3 2),([171],[150]),15),
  ((.shift 6 5),([175],[171]),39),
  ((.shift 3 2),([176],[155]),1),
  ((.shift 3 2),([178],[157]),17),
  ((.shift 6 5),([178],[174]),15),
  ((.shift 6 5),([190],[186]),8),
  ((.arm 0),([],[55]),32),
  ((.arm 1),([],[58]),40),
  ((.block 2),([],[219]),40),
  ((.arm 2),([],[61]),75),
  (.noPartition,([22,61,173,196],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([22,62,174,194],[]),15),
  (.noPartition,([26,58,179,192],[]),8),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,159,189],[]),7),
  (.noPartition,([29,62,160,187],[]),15),
  (.noPartition,([31,62,150,193],[]),7),
  (.noPartition,([32,61,150,193],[]),8),
  (.noPartition,([33,58,159,191],[]),8),
  (.noPartition,([37,62,157,171],[]),8),
  (.noPartition,([38,61,157,171],[]),8),
  (.noPartition,([39,62,155,171],[]),8),
  (.noPartition,([42,62,144,181],[]),7),
  (.noPartition,([44,55,179,192],[]),7),
  (.noPartition,([44,55,180,191],[]),1),
  (.noPartition,([46,55,180,189],[]),8),
  (.noPartition,([47,61,143,181],[]),8),
  (.noPartition,([48,61,143,180],[]),6),
  (.noPartition,([48,62,158,164],[]),2),
  (.noPartition,([49,62,157,164],[]),8),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,62,155,164],[]),8)]
private def bs16 : List BranchFact := [(29,true,194),(62,true,78)]
private def up16 : Terms 220 := [(21,8),(24,8),(25,8),(28,8),(31,1),(42,1),(43,8),(151,15),(152,15),(153,15),(156,15),(158,13),(172,15),(176,14),(177,15),(188,15),(191,6)]
private def lo16 : Terms 220 := []
private theorem chk16 : checkedLeaf obj ff16 bs16 12 1 up16 lo16 = true := by decide +kernel
private theorem leaf16 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs16) : obj.Holds (val L R) :=
  frameLeaf h obj ff16 bs16 12 1 up16 lo16 chk16 hb

private def ff17 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.shift 3 2),([29],[22]),67),
  ((.up 4),([29],[165]),31),
  ((.up 7),([29],[175]),48),
  ((.up 10),([29],[178]),1),
  ((.up 4),([30],[166]),8),
  ((.up 4),([32],[168]),2),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.up 7),([47],[211]),8),
  ((.up 9),([48],[215]),8),
  ((.up 9),([49],[216]),7),
  ((.up 10),([49],[217]),2),
  ((.shift 7 6),([60],[59]),8),
  ((.shift 10 9),([63],[62]),23),
  ((.shift 3 2),([165],[144]),1),
  ((.shift 6 5),([165],[164]),16),
  ((.shift 3 2),([166],[145]),8),
  ((.shift 6 5),([175],[171]),46),
  ((.shift 3 2),([177],[156]),2),
  ((.shift 3 2),([178],[157]),8),
  ((.shift 10 9),([181],[180]),1),
  ((.shift 6 5),([190],[186]),8),
  ((.edgeArm 4 6 9),([192],[57,59,62]),15),
  ((.edgeArm 4 6 10),([193],[57,59,63]),15),
  ((.edgeArm 6 7 9),([211],[59,60,62]),8),
  ((.edgeArm 6 9 10),([215],[59,62,63]),8),
  ((.arm 0),([],[55]),32),
  ((.arm 1),([],[58]),63),
  ((.block 2),([],[219]),70),
  ((.arm 2),([],[61]),93),
  (.noPartition,([22,57,171,219],[]),30),
  (.noPartition,([22,58,168,217],[]),2),
  (.noPartition,([22,61,173,196],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([22,61,180,189],[]),8),
  (.noPartition,([22,61,181,188],[]),6),
  (.noPartition,([25,58,178,194],[]),8),
  (.noPartition,([26,58,165,216],[]),7),
  (.noPartition,([26,61,175,188],[]),2),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,159,189],[]),7),
  (.noPartition,([32,58,157,194],[]),7),
  (.noPartition,([33,58,159,191],[]),8),
  (.noPartition,([37,58,156,181],[]),1),
  (.noPartition,([37,58,160,177],[]),7),
  (.noPartition,([38,61,157,171],[]),8),
  (.noPartition,([39,61,156,171],[]),8),
  (.noPartition,([43,61,160,165],[]),8),
  (.noPartition,([44,55,177,194],[]),1),
  (.noPartition,([44,55,180,191],[]),7),
  (.noPartition,([44,61,144,180],[]),1),
  (.noPartition,([46,55,181,188],[]),8),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,61,156,164],[]),8)]
private def bs17 : List BranchFact := [(29,true,185),(59,false,54),(62,false,54)]
private def up17 : Terms 220 := [(21,8),(24,8),(28,8),(31,8),(42,8),(151,15),(152,15),(153,15),(155,15),(158,15),(172,15),(176,15),(177,5),(179,15),(187,15)]
private def lo17 : Terms 220 := [(22,1),(26,1),(29,1),(32,1),(44,1),(49,1),(58,1),(61,1),(165,1),(181,1),(188,1),(194,1)]
private theorem chk17 : checkedLeaf obj ff17 bs17 12 1 up17 lo17 = true := by decide +kernel
private theorem leaf17 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs17) : obj.Holds (val L R) :=
  frameLeaf h obj ff17 bs17 12 1 up17 lo17 chk17 hb

private def ff18 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.shift 3 2),([29],[22]),37),
  ((.up 4),([29],[165]),40),
  ((.up 7),([29],[175]),32),
  ((.up 10),([29],[178]),17),
  ((.up 4),([30],[166]),8),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.shift 3 2),([164],[143]),8),
  ((.shift 3 2),([165],[144]),8),
  ((.shift 6 5),([165],[164]),32),
  ((.shift 3 2),([166],[145]),8),
  ((.shift 3 2),([171],[150]),8),
  ((.shift 6 5),([175],[171]),32),
  ((.shift 3 2),([176],[155]),1),
  ((.shift 3 2),([178],[157]),17),
  ((.shift 6 5),([178],[174]),15),
  ((.shift 6 5),([190],[186]),8),
  ((.arm 0),([],[55]),32),
  ((.arm 1),([],[58]),45),
  ((.block 2),([],[219]),40),
  ((.arm 2),([],[61]),84),
  (.noPartition,([22,61,173,196],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([22,62,174,194],[]),15),
  (.noPartition,([26,58,179,192],[]),7),
  (.noPartition,([26,58,180,191],[]),6),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,159,189],[]),14),
  (.noPartition,([29,62,160,187],[]),15),
  (.noPartition,([32,61,150,193],[]),8),
  (.noPartition,([33,58,158,192],[]),8),
  (.noPartition,([37,62,157,171],[]),8),
  (.noPartition,([38,61,157,171],[]),8),
  (.noPartition,([39,62,155,171],[]),8),
  (.noPartition,([43,56,158,193],[]),7),
  (.noPartition,([44,61,144,180],[]),8),
  (.noPartition,([46,55,180,189],[]),1),
  (.noPartition,([46,55,181,188],[]),7),
  (.noPartition,([47,61,143,181],[]),8),
  (.noPartition,([48,55,179,188],[]),8),
  (.noPartition,([49,62,157,164],[]),8),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,62,155,164],[]),8)]
private def bs18 : List BranchFact := [(29,true,187),(56,true,7),(62,true,62)]
private def up18 : Terms 220 := [(21,8),(24,8),(25,8),(28,8),(31,8),(42,8),(43,1),(151,15),(152,15),(153,15),(156,15),(159,1),(172,15),(176,14),(177,15),(191,9)]
private def lo18 : Terms 220 := [(26,5)]
private theorem chk18 : checkedLeaf obj ff18 bs18 12 1 up18 lo18 = true := by decide +kernel
private theorem leaf18 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs18) : obj.Holds (val L R) :=
  frameLeaf h obj ff18 bs18 12 1 up18 lo18 chk18 hb

private def ff19 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.shift 3 2),([28],[21]),14),
  ((.shift 3 2),([29],[22]),22),
  ((.shift 6 5),([29],[28]),6),
  ((.up 4),([29],[165]),24),
  ((.up 7),([29],[175]),1),
  ((.up 4),([30],[166]),8),
  ((.shift 10 9),([33],[32]),8),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.shift 4 3),([38],[32]),16),
  ((.shift 10 9),([39],[38]),8),
  ((.up 10),([43],[209]),1),
  ((.up 9),([49],[216]),1),
  ((.up 10),([49],[217]),7),
  ((.shift 6 5),([165],[164]),17),
  ((.shift 3 2),([166],[145]),8),
  ((.shift 6 5),([190],[186]),8),
  ((.arm 0),([],[55]),33),
  ((.arm 1),([],[58]),47),
  ((.block 2),([],[219]),40),
  ((.arm 2),([],[61]),82),
  (.noPartition,([21,61,180,193],[]),15),
  (.noPartition,([21,61,181,192],[]),7),
  (.noPartition,([22,61,173,196],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([25,58,178,194],[]),7),
  (.noPartition,([25,59,179,189],[]),1),
  (.noPartition,([26,58,177,194],[]),8),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,159,189],[]),14),
  (.noPartition,([37,55,175,209],[]),1),
  (.noPartition,([37,58,159,178],[]),1),
  (.noPartition,([37,58,160,177],[]),7),
  (.noPartition,([43,55,165,217],[]),7),
  (.noPartition,([43,56,160,191],[]),1),
  (.noPartition,([44,56,158,192],[]),8),
  (.noPartition,([46,55,181,188],[]),8),
  (.noPartition,([47,56,160,187],[]),8),
  (.noPartition,([48,55,164,216],[]),1),
  (.noPartition,([48,56,158,188],[]),7),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,61,156,164],[]),8)]
private def bs19 : List BranchFact := [(29,true,99),(56,true,24),(59,true,1),(32,false,32)]
private def up19 : Terms 220 := [(24,8),(31,8),(42,8),(151,15),(152,15),(153,15),(155,15),(156,7),(157,7),(172,15),(176,15),(178,7),(179,14),(187,7),(191,14)]
private def lo19 : Terms 220 := [(37,1),(43,1),(160,1)]
private theorem chk19 : checkedLeaf obj ff19 bs19 12 1 up19 lo19 = true := by decide +kernel
private theorem leaf19 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs19) : obj.Holds (val L R) :=
  frameLeaf h obj ff19 bs19 12 1 up19 lo19 chk19 hb

private def ff20 : List FrameFact := [
  ((.up 4),([23],[145]),8),
  ((.up 4),([26],[148]),8),
  ((.shift 3 2),([28],[21]),7),
  ((.shift 3 2),([29],[22]),52),
  ((.up 4),([29],[165]),16),
  ((.up 7),([29],[175]),31),
  ((.up 4),([30],[166]),8),
  ((.shift 3 2),([32],[25]),7),
  ((.up 4),([32],[168]),24),
  ((.up 8),([32],[182]),15),
  ((.up 10),([32],[184]),15),
  ((.up 4),([33],[169]),8),
  ((.up 7),([34],[186]),8),
  ((.up 7),([35],[190]),8),
  ((.up 2),([36],[145]),8),
  ((.up 10),([37],[198]),8),
  ((.up 2),([39],[148]),8),
  ((.shift 6 5),([165],[164]),16),
  ((.shift 3 2),([166],[145]),8),
  ((.shift 3 2),([169],[148]),8),
  ((.shift 3 2),([175],[154]),8),
  ((.shift 6 5),([175],[171]),23),
  ((.shift 3 2),([178],[157]),9),
  ((.shift 6 5),([190],[186]),8),
  ((.arm 0),([],[55]),24),
  ((.block 1),([],[200]),32),
  ((.arm 1),([],[58]),70),
  ((.block 2),([],[219]),40),
  ((.arm 2),([],[61]),131),
  (.noPartition,([21,61,181,192],[]),15),
  (.noPartition,([22,58,182,196],[]),15),
  (.noPartition,([22,58,184,194],[]),15),
  (.noPartition,([22,61,174,195],[]),15),
  (.noPartition,([22,61,180,189],[]),15),
  (.noPartition,([25,61,171,193],[]),15),
  (.noPartition,([29,55,186,219],[]),16),
  (.noPartition,([29,58,145,219],[]),24),
  (.noPartition,([29,61,160,188],[]),15),
  (.noPartition,([32,55,198,200],[]),8),
  (.noPartition,([32,61,148,200],[]),24),
  (.noPartition,([38,61,157,171],[]),8),
  (.noPartition,([44,61,154,168],[]),8),
  (.noPartition,([48,61,159,164],[]),8),
  (.noPartition,([49,58,157,168],[]),8),
  (.noPartition,([50,61,157,164],[]),8),
  (.noPartition,([51,58,155,168],[]),8)]
private def bs20 : List BranchFact := [(29,true,146),(32,true,85)]
private def up20 : Terms 220 := [(24,8),(28,1),(31,8),(42,8),(43,8),(46,8),(47,8),(151,15),(152,15),(153,15),(155,7),(156,15),(158,15),(159,7),(172,15),(173,15),(176,15),(177,15),(178,6),(179,15),(187,15),(191,15)]
private def lo20 : Terms 220 := []
private theorem chk20 : checkedLeaf obj ff20 bs20 12 1 up20 lo20 = true := by decide +kernel
private theorem leaf20 {L R : Finset Edge} (h : Admissible L R) (hb : branchesOK (val L R) bs20) : obj.Holds (val L R) :=
  frameLeaf h obj ff20 bs20 12 1 up20 lo20 chk20 hb

private theorem holds {L R : Finset Edge} (h : Admissible L R) : obj.Holds (val L R) := by
  by_cases z0 : val L R 29 = 0
  ·
    by_cases z1 : val L R 22 = 0
    ·
      by_cases z2 : val L R 56 = 0
      ·
        by_cases z3 : val L R 59 = 0
        ·
          by_cases z4 : val L R 62 = 0
          ·
            exact leaf0 h ⟨z0,z1,z2,z3,z4,trivial⟩
          · have o4 : val L R 62 = 1 := by have := val_le_one L R 62; omega
            by_cases z5 : val L R 63 = 0
            ·
              exact leaf1 h ⟨z0,z1,z2,z3,o4,z5,trivial⟩
            · have o5 : val L R 63 = 1 := by have := val_le_one L R 63; omega
              by_cases z6 : val L R 32 = 0
              ·
                by_cases z7 : val L R 47 = 0
                ·
                  exact leaf2 h ⟨z0,z1,o4,o5,z6,z7,trivial⟩
                · have o7 : val L R 47 = 1 := by have := val_le_one L R 47; omega
                  exact leaf3 h ⟨o5,o7,trivial⟩
              · have o6 : val L R 32 = 1 := by have := val_le_one L R 32; omega
                exact leaf4 h ⟨o5,o6,trivial⟩
        · have o3 : val L R 59 = 1 := by have := val_le_one L R 59; omega
          by_cases z4 : val L R 47 = 0
          ·
            exact leaf5 h ⟨z0,z1,o3,z4,trivial⟩
          · have o4 : val L R 47 = 1 := by have := val_le_one L R 47; omega
            exact leaf6 h ⟨z0,z1,o3,o4,trivial⟩
      · have o2 : val L R 56 = 1 := by have := val_le_one L R 56; omega
        by_cases z3 : val L R 32 = 0
        ·
          exact leaf7 h ⟨z0,z1,o2,z3,trivial⟩
        · have o3 : val L R 32 = 1 := by have := val_le_one L R 32; omega
          exact leaf8 h ⟨z0,z1,o2,o3,trivial⟩
    · have o1 : val L R 22 = 1 := by have := val_le_one L R 22; omega
      by_cases z2 : val L R 59 = 0
      ·
        by_cases z3 : val L R 62 = 0
        ·
          exact leaf9 h ⟨z0,o1,z2,z3,trivial⟩
        · have o3 : val L R 62 = 1 := by have := val_le_one L R 62; omega
          by_cases z4 : val L R 63 = 0
          ·
            by_cases z5 : val L R 56 = 0
            ·
              exact leaf10 h ⟨z0,o1,z2,o3,z4,z5,trivial⟩
            · have o5 : val L R 56 = 1 := by have := val_le_one L R 56; omega
              exact leaf11 h ⟨z0,o1,z2,o3,z4,o5,trivial⟩
          · have o4 : val L R 63 = 1 := by have := val_le_one L R 63; omega
            exact leaf12 h ⟨z0,o1,o3,o4,trivial⟩
      · have o2 : val L R 59 = 1 := by have := val_le_one L R 59; omega
        by_cases z3 : val L R 47 = 0
        ·
          exact leaf13 h ⟨z0,o1,o2,z3,trivial⟩
        · have o3 : val L R 47 = 1 := by have := val_le_one L R 47; omega
          exact leaf14 h ⟨z0,o1,o2,o3,trivial⟩
  · have o0 : val L R 29 = 1 := by have := val_le_one L R 29; omega
    by_cases z1 : val L R 56 = 0
    ·
      by_cases z2 : val L R 62 = 0
      ·
        exact leaf15 h ⟨o0,z1,z2,trivial⟩
      · have o2 : val L R 62 = 1 := by have := val_le_one L R 62; omega
        exact leaf16 h ⟨o0,o2,trivial⟩
    · have o1 : val L R 56 = 1 := by have := val_le_one L R 56; omega
      by_cases z2 : val L R 59 = 0
      ·
        by_cases z3 : val L R 62 = 0
        ·
          exact leaf17 h ⟨o0,z2,z3,trivial⟩
        · have o3 : val L R 62 = 1 := by have := val_le_one L R 62; omega
          exact leaf18 h ⟨o0,o1,o3,trivial⟩
      · have o2 : val L R 59 = 1 := by have := val_le_one L R 59; omega
        by_cases z3 : val L R 32 = 0
        ·
          exact leaf19 h ⟨o0,o1,o2,z3,trivial⟩
        · have o3 : val L R 32 = 1 := by have := val_le_one L R 32; omega
          exact leaf20 h ⟨o0,o3,trivial⟩

private theorem coefs : ∀ i : Fin 220, coeff obj.pos i = weightedCoeff 5 (edge i) := by decide +kernel

theorem inequality {L R : Finset Edge} (h : Admissible L R) :
    (∑ e ∈ L ∪ R, weightedCoeff 5 e) ≤ boundCoeff 5 :=
  coefficient_bound h 5 obj (holds h) coefs rfl rfl
end Erdos1020.Local3.Coeff5
