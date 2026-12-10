import Submission.E101.Bridge.DirectionNames
import Submission.E101.Camera.ChartGeometry

/-! # Physical, named terminal interface for a permuted four-row crop

Scales are attached to actual names (separately in the ordered banks).
The third coordinate of a physical reading is the actual intercept, not
an arbitrary lift of the velocity or an affine level in the name space.
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Periods
open scoped Classical
noncomputable section

/-- Pointwise physical reading. This must be available at the crop sample,
not merely almost surely on its base. The real map may have a kernel. -/
def Reads {k : Subfield ℝ} {m : ℕ} (x : Code) (q : Flag → V k m) (F : (Fin m → ℝ) →ₗ[ℝ] Col) : Prop :=
  ∀ i : Flag, x.live i.1 = true → ∃ t : ℝˣ, F (extendVec ℝ (q i)) = (t:ℝ) • labCol x.vel x.off i

theorem Reads.mask {k : Subfield ℝ} {m : ℕ} {x : Code} {q : Flag → V k m} {F : (Fin m → ℝ) →ₗ[ℝ] Col}
    (h : Reads x q F) (b : Stationary.Keep.Bits) : Reads (x.mask b) q F := fun i hi => h i (Code.mask_live_iff.mp hi).2

theorem reads_of_geometry {k : Subfield ℝ} {m : ℕ} {x : Code} {F : Display k m} (h : Geometry x F) : Reads x F.q F.camera := by
  intro i hi; obtain ⟨t,ht,e⟩ := h.sees i hi; exact ⟨Units.mk0 t ht.ne',e⟩

/-- Dimensionless mixing parameter. The denominator was fixed by `freeze`,
not by selecting the finite direction lengths. -/
def lambda (a : ℝ) := -a/(1-a)

theorem lambda_ne_zero {a : ℝ} (ha : a ≠ 0) (hb : 1-a ≠ 0) : lambda a ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb

theorem lambda_ne_one {a : ℝ} (hb : 1-a ≠ 0) : lambda a ≠ 1 := by
  intro h; have e := (div_eq_iff hb).mp h; linarith

def lab (x : Code) (s : Role → Flag → ℝˣ) (σ : Equiv.Perm Role) (p : Cell) (j : Role) : Col :=
  (s j (key x σ p j) : ℝ) • labCol x.vel x.off (key x σ p j)

/-- The same ordered, calibrated inputs on both equations of every kept
actual cell. Off-domain names have no restrictions. -/
def Calibrated (x : Code) (S : Finset Cell) (σ : Equiv.Perm Role) (t : ℝ) : Prop :=
  ∃ s : Role → Flag → ℝˣ, ∀ p ∈ S, lab x s σ p 2 = lab x s σ p 0 + lab x s σ p 1 ∧
    lab x s σ p 3 = lab x s σ p 0 + t • lab x s σ p 1

/-- With a positive role gap this interface even has one scale per name
across banks. No consistency between occurrences is assumed of the lift. -/
theorem Calibrated.single_scale {x : Code} {S : Finset Cell} {σ : Equiv.Perm Role} {t gap : ℝ}
    (C : Calibrated x S σ t) (h : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true) :
    ∃ scale : Flag → ℝˣ, ∀ p ∈ S, let c := lab x (fun _ => scale) σ p
      c 2 = c 0+c 1 ∧ c 3 = c 0+t • c 1 := by
  obtain ⟨s,law⟩ := C
  let scale (i : Flag) := s (σ.symm i.2) i
  refine ⟨scale,?_⟩; intro p hp
  have eqn (j : Role) : lab x (fun _ => scale) σ p j = lab x s σ p j := by
    have e := h.role_of_same hg (h.nameLaw.same_repOf (i := (p,σ j)) (live p hp))
    change σ j = (key x σ p j).2 at e
    simp only [lab,scale,←e,Equiv.symm_apply_apply]
  simpa only [eqn] using law p hp

end
end E101.Bridge.Direction
