import Submission.E101.Field.Gauge
import Submission.E101.Linear.BundleGauge

/-! # Pulling a coefficient polynomial back along a linear feature readback

The transpose acts on the six **coefficient vectors**, not on the lab
variables. It commutes with taking both physical profile slots, including
on wires on which the old feature vanishes.
-/
namespace E101.Gauge
open Matrix Process Stationary E101.Bundle
noncomputable section
namespace QPoly
variable {b d : ℕ} (L : Vec d →ₗ[ℝ] Vec b)

/-- Pullback of covectors, in the dot-product coordinates used by `Gauge`. -/
def pullCoeff : Vec b →ₗ[ℝ] Vec d := (LinearMap.toMatrix' L).transpose.toLin'

@[simp] theorem dot_pullCoeff (x : Vec d) (c : Vec b) : x ⬝ᵥ pullCoeff L c = L x ⬝ᵥ c := by
  rw [pullCoeff,Matrix.toLin'_apply,dotProduct_transpose_mulVec,LinearMap.toMatrix'_mulVec,dotProduct_comm]

/-- One deterministic coefficient polynomial, independent of the sample. -/
def pullFeature : QPoly b →ₗ[ℝ] QPoly d := (pullCoeff L).compLeft (Fin 6)

theorem pullFeature_apply (P : QPoly b) (k : Fin 6) : pullFeature L P k = pullCoeff L (P k) := rfl

@[simp] theorem symbol_pullFeature (P : QPoly b) (v : ℝ) (x : Vec d) :
    (pullFeature L P).symbol v x = P.symbol v (L x) := by simp [symbol,pullFeature_apply]

@[simp] theorem offset_pullFeature (P : QPoly b) (h : ℝ) (x : Vec d) :
    (pullFeature L P).offset h x = P.offset h (L x) := by simp [offset,pullFeature_apply]

@[simp] theorem slope_pullFeature (P : QPoly b) (h v : ℝ) (x : Vec d) :
    (pullFeature L P).slope h v x = P.slope h v (L x) := by simp [slope,wireL,pullFeature_apply]

end QPoly
variable {b d : ℕ}

theorem profileMap_pullFeature {W : Type*} (h v : W → ℝ) (f : W → Vec d) (L : Vec d →ₗ[ℝ] Vec b) (P : QPoly b) :
    profileMap h v f (QPoly.pullFeature L P) = profileMap h v (L ∘ f) P := by
  funext ⟨i,k⟩; fin_cases k <;> simp

/-- Killing both slots at a deleted row is exactly zero-padding its feature. -/
theorem profileMap_cut (x : Code) (keep : Keep.Bits) (f : Flag → Vec b) (P : QPoly b) :
    profileMap x.off x.vel (fun i => if keep i.1 then f i else 0) P = cut keep (profileMap x.off x.vel f P) := by
  funext ⟨i,k⟩; fin_cases k <;> cases h : keep i.1 <;> simp [cut,h,QPoly.offset,QPoly.slope,QPoly.wireL]

end
end E101.Gauge
