import Submission.E101.Process.ValidClosed
import Submission.E101.Geometry.Basic

/-! # Simultaneous approximate capped lifts of live patches

A lift is one genuine `FourDiagram`, with row type exactly the specified
finite set and with *every* wire used. The error bound is imposed on all the
positions, velocities and intercepts at once, and the complete equality
matrix of the slots is prescribed exactly. Neither the definition nor its
closedness uses samples.
-/

namespace E101.Process
open Filter Topology

/-- Metric and discrete agreement of a test code `y` with `x` on a finite
window. Occupancy and all equality bits (even negative bits) agree exactly.
The test makes sense also when some cells in `P` are empty. -/
structure PatchNear (x y : Code) (P : Finset Cell) (ε : ℝ) : Prop where
  live_eq (p : P) : y.live p = x.live p
  pos_lt (p : P) : dist (y.pos p) (x.pos p) < ε
  vel_lt (p : P) (k : Role) : dist (y.vel (p,k)) (x.vel (p,k)) < ε
  off_lt (p : P) (k : Role) : dist (y.off (p,k)) (x.off (p,k)) < ε
  same_eq (p q : P) (k l : Role) : y.same (p,k) (q,l) = x.same (p,k) (q,l)

theorem PatchNear.live_of_live {x y : Code} {P : Finset Cell} {ε : ℝ} (h : PatchNear x y P ε)
    (hP : ∀ p ∈ P, x.live p = true) : ∀ p ∈ P, y.live p = true :=
  fun p hp ↦ (h.live_eq ⟨p,hp⟩).trans (hP p hp)

/-- A *single* neighborhood controls the four-coordinate finite test, including
all pairs of flags. There is no global metric or uniform bound on intercepts
on the whole array involved in this assertion. -/
theorem eventually_patchNear (x : Code) (P : Finset Cell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, PatchNear x y P ε := by
  have hl : ∀ᶠ y in 𝓝 x, ∀ p : P, y.live p = x.live p :=
    eventually_all.2 fun p ↦ Code.eventually_live_eq x p
  have hp : ∀ᶠ y in 𝓝 x, ∀ p : P, dist (y.pos p) (x.pos p) < ε :=
    eventually_all.2 fun p ↦ Metric.tendsto_nhds.1 (Code.continuous_pos p).continuousAt ε hε
  have hv : ∀ᶠ y in 𝓝 x, ∀ (p : P) (k : Role), dist (y.vel (p,k)) (x.vel (p,k)) < ε :=
    eventually_all.2 fun p ↦ eventually_all.2 fun k ↦
      Metric.tendsto_nhds.1 (Code.continuous_vel (p,k)).continuousAt ε hε
  have ho : ∀ᶠ y in 𝓝 x, ∀ (p : P) (k : Role), dist (y.off (p,k)) (x.off (p,k)) < ε :=
    eventually_all.2 fun p ↦ eventually_all.2 fun k ↦
      Metric.tendsto_nhds.1 (Code.continuous_off (p,k)).continuousAt ε hε
  have hs : ∀ᶠ y in 𝓝 x, ∀ (p q : P) (k l : Role), y.same (p,k) (q,l) = x.same (p,k) (q,l) :=
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      Code.eventually_same_eq x (p,k) (q,l)
  filter_upwards [hl, hp, hv, ho, hs] with y l p v o s
  exact ⟨l, p, v, o, s⟩

/-- The cap is `D.cap` at **every** point `(t,y)` of the plane; the lift does
not just count the slots at the sites. The velocity and intercept tests refer
to the very same drawing and the very same slots as the exact name test. -/
structure ApproxPatchLift (x : Code) (P : Finset Cell) (ε : ℝ) where
  W : Type
  [finW : Fintype W]
  D : FourDiagram W P
  used : ∀ w, ∃ (p : P) (k : Role), D.slot p k = w
  pos_lt : ∀ p : P, dist (D.pos p) (x.pos p) < ε
  vel_lt : ∀ (p : P) (k : Role), dist (D.vel (D.slot p k)) (x.vel (p,k)) < ε
  off_lt : ∀ (p : P) (k : Role), dist (D.off (D.slot p k)) (x.off (p,k)) < ε
  same_iff : ∀ (p q : P) (k l : Role), x.same (p,k) (q,l) = true ↔ D.slot p k = D.slot q l

attribute [instance] ApproxPatchLift.finW

/-- No particular sample, approximating sequence, or probability occurs here. -/
def PatchLiftable (x : Code) : Prop :=
  ∀ (P : Finset Cell), (∀ p ∈ P, x.live p = true) → ∀ ε : ℝ, 0 < ε → Nonempty (ApproxPatchLift x P ε)

namespace ApproxPatchLift
variable {x y : Code} {P : Finset Cell} {ε δ : ℝ}

theorem same_false_iff (L : ApproxPatchLift x P ε) (p q : P) (k l : Role) :
    x.same (p,k) (q,l) = false ↔ L.D.slot p k ≠ L.D.slot q l :=
  Bool.eq_false_iff.trans (not_congr (L.same_iff p q k l))

/-- Keep the entire drawing unchanged and spend an additional `ε` on the
metric readings; this does not spend any error on names. -/
def ofNear (L : ApproxPatchLift y P δ) (h : PatchNear x y P ε) : ApproxPatchLift x P (δ + ε) where
  W := L.W
  D := L.D
  used := L.used
  pos_lt p := (dist_triangle _ _ _).trans_lt (add_lt_add (L.pos_lt p) (h.pos_lt p))
  vel_lt p k := (dist_triangle _ _ _).trans_lt (add_lt_add (L.vel_lt p k) (h.vel_lt p k))
  off_lt p k := (dist_triangle _ _ _).trans_lt (add_lt_add (L.off_lt p k) (h.off_lt p k))
  same_iff p q k l := h.same_eq p q k l ▸ L.same_iff p q k l

end ApproxPatchLift

/-- Although the cap and injectivity in a `FourDiagram` need not pass to an
exact limiting drawing, **approximate** joint realizability is closed. -/
theorem isClosed_patchLiftable : IsClosed {x : Code | PatchLiftable x} := by
  refine isClosed_iff_frequently.2 fun x hx P hP ε hε ↦ ?_
  obtain ⟨y, hy, h⟩ := (hx.and_eventually (eventually_patchNear x P (half_pos hε))).exists
  obtain ⟨L⟩ := hy P (h.live_of_live hP) _ (half_pos hε)
  exact ⟨add_halves ε ▸ L.ofNear h⟩

end E101.Process
