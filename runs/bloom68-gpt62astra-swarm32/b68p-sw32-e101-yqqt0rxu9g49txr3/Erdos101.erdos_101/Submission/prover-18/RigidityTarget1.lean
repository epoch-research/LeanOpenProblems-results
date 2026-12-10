import Submission.Calibrated1
import Submission.NumericalCut1

/-! # Physical analytic cut on an actual calibrated f558 model

The physical proof concerns a full-real ergodic measured layout, with genuine rates,
coedge connectedness, and a transported bounded intrinsic frame. Its **output** is an
almost-sure statement quantifying over *all* unrestricted tangent arrays on that same
sample (not just invariant or Borel arrays). This module gives a lightweight cut without
importing the analytic proof or its arithmetic consumers. The predicates are concrete
sample tests, not independence, flat reduction, or assumptions on limits of windows.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace E101RigidityTarget1
open Erdos101.Ordinary29 E101GlobalBands1 E101Calibrated1

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Inputs for the analytic cut; no physical cap on unmarked limit pencils and no
stationary or measurable choice of a hypothetical obstructing unrestricted velocity. -/
structure Ready (O : OrdinaryModel (AddMonoidHom.id Plane) P) where
  k : ℕ
  F : BoundedFrame3.Frame O.layout P k
  p : Palette
  hcov : RowsCov O F.rows
  slopes : ∀ x, x ∈ accepts O.layout p
  coords : ∀ x, x ∈ liveUnit O.layout F.rows
  c : ℝ
  pos : 0 < c
  high : ∀ᵐ x ∂P, healthy O.layout x c
  conn : ∀ᵐ x ∂P, connected (O.layout.sample x)

theorem Ready.participates {O : OrdinaryModel (AddMonoidHom.id Plane) P} (C : Ready O) :
    ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, ∃ e ∈ O.layout.event x, ∃ j, i = O.layout.edge x e j := by
  filter_upwards [C.conn] with x hx i hi
  obtain ⟨e,hp⟩ := hx
  have hh (j : O.layout.line x) (hj : Relation.ReflTransGen
      (fun a b => ∃e, a ∈ range ((O.layout.sample x).edge e) ∧ b ∈ range ((O.layout.sample x).edge e)) ((O.layout.sample x).edge e 0) j) :
      ∃ f k, j = (O.layout.sample x).edge f k := by
    cases hj with
    | refl => exact ⟨e,0,rfl⟩
    | tail _ h => obtain ⟨f,_,k,h⟩ := h; exact ⟨f,k,h.symm⟩
  obtain ⟨f,k,h⟩ := hh ⟨i,hi⟩ (hp _)
  exact ⟨f,f.property,k,congrArg Subtype.val h⟩

/-- Already-framed full-plane model: calibrate without losing any original conull
property or transferring it to an arbitrary ergodic component. In particular the
conclusion of an analytic proof on the restricted model descends to this same law. -/
theorem exists_ready (O : OrdinaryModel (AddMonoidHom.id Plane) P) [ErgodicVAdd Plane Ω P]
    {k : ℕ} (F : BoundedFrame3.Frame O.layout P k) (hcov : RowsCov O F.rows)
    {c : ℝ} (hc : 0<c) (hr : ∀ᵐ x ∂P, healthy O.layout x c)
    (hconn : ∀ᵐ x ∂P, connected (O.layout.sample x)) :
    ∃ (S : Domain O) (C : Ready S.model), C.k=k ∧ C.c=c ∧ (AENumerical S.model ↔ AENumerical O) := by
  obtain ⟨p,S,h⟩ := exists_calibrated O F hcov
  let C : Ready S.model := ⟨k,S.frame F,p,h.rows_cov,h.slopes,h.coords,c,hc,
    S.ae_proj hr,S.ae_proj hconn⟩
  exact ⟨S,C,rfl,rfl,S.ae_proj_iff (q := fun x => numerical (O.layout.sample x))⟩

universe w

/-- Endpoint for the concrete analytic producers that already have `Controller`
calibration. Crucially, the rank `k`, palette `p` and both physical laws are shared
by all the tests; no choice of another component or another sample is allowed. -/
def CalibratedClaim : Prop :=
  ∀ {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Plane X]
    {Q : Measure X} [IsProbabilityMeasure Q] [ErgodicVAdd Plane X Q]
    (O : OrdinaryModel (AddMonoidHom.id Plane) Q) {k : ℕ} (F : BoundedFrame3.Frame O.layout Q k)
    {p : Palette} (S : Domain O) (_ : Controller F p S) {c : ℝ}, 0 < c →
    (∀ᵐ x ∂S.law, healthy S.model.layout x c) →
    (∀ᵐ x ∂S.law, connected (S.model.layout.sample x)) → AENumerical S.model

/-- Equivalent endpoint for producers not requiring the literal domain inclusion.
Only the full observer group is required to be ergodic. -/
def ReadyClaim : Prop :=
  ∀ {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Plane X]
    {Q : Measure X} [IsProbabilityMeasure Q] [ErgodicVAdd Plane X Q]
    (O : OrdinaryModel (AddMonoidHom.id Plane) Q), Ready O → AENumerical O

theorem ReadyClaim.calibrated (h : ReadyClaim.{w}) : CalibratedClaim.{w} := by
  intro X _ _ _ Q _ _ O k F p S C c hc hr hd
  exact h S.model ⟨k,S.frame F,p,C.rows_cov,C.slopes,C.coords,c,hc,hr,hd⟩

theorem CalibratedClaim.framed (h : CalibratedClaim.{w}) : FramedClaim.{w} := by
  intro X _ _ _ Q _ _ O k F hcov c hc hr hd
  obtain ⟨p,S,C⟩ := exists_calibrated O F hcov
  exact (S.ae_proj_iff (q := fun x => numerical (O.layout.sample x))).mp
    (h O F S C hc (S.ae_proj hr) (S.ae_proj hd))

theorem FramedClaim.ready (h : FramedClaim.{w}) : ReadyClaim.{w} := by
  intro X _ _ _ Q _ _ O C
  exact h O C.F C.hcov C.pos C.high C.conn

end E101RigidityTarget1
