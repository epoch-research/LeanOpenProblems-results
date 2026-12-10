import Submission.FiniteSorted
import Submission.WholeFixed
import Submission.SortedTagged
import Submission.FixedQuota

/-! A single family carrying all actual proper locked diagrams, providing uniform field-
and snapshot-independent thresholds for the fixed-radius oracle. -/

namespace Erdos104.SortedWorld
open Finset GaugeLayer SortedCore
universe u v w t
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

set_option linter.checkUnivs false in
/-- All data of a full proper, sorted and locked instance. Field, value group, site and
mark types may vary independently; all three slots retain their original labels. -/
structure World (K : ℕ) where
  F : Type u
  G : Type v
  I : Type w
  E : Type t
  [field : Field F]
  [char : CharZero F]
  [closed : IsAlgClosed F]
  [ord : LinearOrderedCommGroupWithZero G]
  [fi : Fintype I]
  [fe : Fintype E]
  val : Valuation F G
  res : IsLocalRing.ResidueField val.valuationSubring ≃+* ℂ
  D : Diagram F I E
  O : D.Ordinary
  Zin : Function.Injective D.Z
  Win : Function.Injective D.W
  cap : D.PairCap K
  color : I → Fin 3
  colors : ∀e,D.ProperColor color e
  sort : ∀e,D.Sorted val e 0 1 2
  R : G
  lock : ∀e,val (D.u e 1)=R
attribute [instance] World.field World.char World.closed World.ord World.fi World.fe

variable {K : ℕ} (T : World.{u,v,w,t} K)
def World.row : Erdos104.FixedQuota.Row T.F T.E T.I T.I T.I where
  E := univ
  a := role T.D 0; b := role T.D 1; c := role T.D 2
  x i := (T.D.z i,T.D.w i); y i := (T.D.z i,T.D.w i); z i := (T.D.z i,T.D.w i)
  q e := (T.D.Z e,T.D.W e)

def World.fiber : Erdos104.FixedQuota.Fiber.{u,v,t,w,w,w} where
  F := T.F; Γ := T.G; I := T.E; A := T.I; B := T.I; C := T.I
  v := T.val; P := T.row

instance : IsAlgClosed T.fiber.F := T.closed
instance : CharZero T.fiber.F := T.char
instance : CharZero (FixedSpokes.Residue T.fiber.v) := charZero_of_injective_ringHom (f:=T.res.symm.toRingHom) T.res.symm.injective

lemma World.width (M : Finset T.fiber.I) : T.fiber.P.w M ≤ Fintype.card T.I :=
  max_le (card_le_univ (α:=T.I) _) (max_le (card_le_univ (α:=T.I) _) (card_le_univ (α:=T.I) _))

lemma World.site_inj : Function.Injective T.row.x := fun _ _ hh => T.D.z_inj (congrArg Prod.fst hh)
lemma World.center_inj : Function.Injective T.row.q := fun _ _ hh => T.Zin (congrArg Prod.fst hh)
lemma World.different (e : T.E) : T.row.y (T.row.b e) ≠ T.row.z (T.row.c e) := fun hh =>
  (by decide : (1:Fin 3) ≠ 2) (T.D.site_inj e (T.D.z_inj (congrArg Prod.fst hh)))

lemma World.at (k : ℕ) (hk : K≤k) : T.fiber.P.At T.fiber.v k := by
  have hc : T.D.PairCap k := fun a b h i j => (T.cap a b h i j).trans hk
  refine ⟨SortedStrict.starCap T.D hc univ 1 2 (by decide), SortedStrict.starCap T.D hc univ 2 0 (by decide),
    SortedStrict.starCap T.D hc univ 1 0 (by decide),T.center_inj.injOn,T.R,fun e _ => ?_⟩
  have h := (T.sort e).2.2.2
  exact ⟨T.D.inc e 0,T.D.inc e 1,T.D.inc e 2,h.1.trans_eq (T.lock e),T.lock e,(T.lock e).symm.trans_le h.2⟩

/-- The full thresholded conclusion of the row-family estimate. -/
def Sparse (K : ℕ) : Prop := ∀s,∃ N, ∀T : World.{u,v,w,t} K,∀n ≥ N,T.fiber.P.w T.fiber.P.E≤n →
  T.fiber.P.At T.fiber.v (K+1) → s*T.fiber.P.E.card≤n^2

/-- Apply the one threshold to any concrete proper locked diagram on its original type. -/
theorem locked {K : ℕ} (H : Sparse.{u,v,w,t} K) (s : ℕ) : ∃N,SortedBridge.LockedQuota.{u,v,w,t} K s N := by
  obtain ⟨N,hN⟩ := H s
  refine ⟨N,?_⟩
  rintro F G I E _ _ _ _ _ _ val res D O Zin Win cap ⟨color,colors⟩ sort ⟨R,hR⟩ hn
  let t : World K := {F,G,I,E,val,res,D,O,Zin,Win,cap,color,colors,sort,R,lock:=hR}
  have h := hN t (Fintype.card I) hn (t.width _) (t.at _ (Nat.le_succ _))
  simpa only [World.fiber,World.row,card_univ] using h

/-- The remaining C geometric goal uses just its genuine fixed-radius family. -/
theorem sorted (K d : ℕ) (fix : Sparse.{u,v,w,t} K) (H : AdditiveStatic.StaticQuota ℝ) :
    ∃T, Diagram.FiniteSortedQuota.{u,v,w,t} K d T := by
  apply SortedBridge.quota K d _ (SortedBridge.tagged_of_static H)
  intro s
  obtain ⟨N,hN⟩ := locked fix (9*s)
  exact ⟨N,SortedBridge.fixed_of_locked hN⟩

/-- The fixed-radius family on which the geometric front can work without varying the
outer universe schedule. -/
abbrev rows (K : ℕ) (T : World.{u,v,w,t} K) := T.fiber

/-- Exactly the true fixed-radius branches, with all subfamily bounds and scale choices
as in the canonical geometric dispatcher `FixedQuota.fixed_sparse`. -/
structure Charts (K : ℕ) : Prop where
  sitecut : FixedQuota.Split (rows.{u,v,w,t} K) (fun T => T.row.Aligned T.val)
    (fun T => T.row.Same T.val) (fun b T => T.row.Scalar T.val b)
  same : FixedQuota.Law (rows.{u,v,w,t} K) (fun T => T.row.Same T.val)
  scalar : ∀ b, FixedQuota.Law (rows.{u,v,w,t} K) (fun T => T.row.Scalar T.val b)
  cross : FixedQuota.Law (rows.{u,v,w,t} K) (fun T => T.row.Crossed T.val)
  opp : FixedQuota.Law (rows.{u,v,w,t} K) (fun T => T.row.Opposite T.val)

theorem Charts.sparse {K} (C : Charts.{u,v,w,t} K) : Sparse.{u,v,w,t} K :=
  FixedQuota.fixed_sparse (rows K) (Nat.succ_pos K) C.sitecut C.same C.scalar C.cross C.opp

/-- Uniform mixed-region conclusion from genuine geometric subcase bounds and the
literal ordinary static quota. -/
theorem of_charts (K d : ℕ) (C : Charts.{u,v,w,t} K) (H : AdditiveStatic.StaticQuota ℝ) :
    ∃T, Diagram.FiniteSortedQuota.{u,v,w,t} K d T := sorted K d C.sparse H

end
end Erdos104.SortedWorld
