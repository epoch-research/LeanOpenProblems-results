import Submission.Replica17.Radial.Orbit18Act
import Submission.Replica17.Radial.FrameExists18

open Set Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace Function
noncomputable section

namespace Orbit18
namespace Law
variable {k : ℕ} (L : Law k)

lemma inner_translate (x y : ℂ) (v : L.H) :
    inner ℝ (L.T x v) (L.T y v) = inner ℝ (L.T (x-y) v) v := by
  rw [← (L.T y).inner_map_map (L.T (x-y) v) v, ← L.T_add]
  congr 3
  abel

lemma sum_coincidence (x y : ℂ) :
    L.μ.real {ω : Config k | ω x = ω y} = ∑ i : Fin k, inner ℝ (L.bit i x) (L.bit i y) := by
  have HE : {ω : Config k | ω x = ω y} = ⋃ (i : Fin k), col i x ∩ col i y := by
    ext ω
    change (ω x = ω y) ↔ _
    simp [col,eq_comm]
  rw [HE, measureReal_iUnion_fintype]
  · simp [L.bit_inner]
  · intro i j h
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    exact h (h₁.1.symm.trans h₂.1)
  · intro i
    exact (col_meas i x).inter (col_meas i y)

/-- A disassembled radial nugget theorem applied to each fixed hue gives a common radial
continuous representative for the total coincidence probability, away from the diagonal. -/
lemma covariance (hsplit : ∀ (v : L.H), (∀ a : Circle, L.R a v = v) →
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (L.T z v) v = F ‖z‖) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x y : ℂ, x ≠ y →
      L.μ.real {ω : Config k | ω x = ω y} = F (dist x y) := by
  classical
  choose F hF he using (fun i : Fin k ↦ hsplit (L.bit i 0) (fun a ↦ L.R_bit_zero a i))
  refine ⟨fun t ↦ ∑ i, F i t, continuous_finsetSum _ (fun i _ ↦ hF i), ?_⟩
  intro x y hxy
  rw [L.sum_coincidence,dist_eq_norm]
  apply Finset.sum_congr rfl
  intro i _
  calc inner ℝ (L.bit i x) (L.bit i y)
       = inner ℝ (L.T x (L.bit i 0)) (L.T y (L.bit i 0)) := by simp
     _ = _ := (L.inner_translate x y _).trans <| he i (x-y) (sub_ne_zero.mpr hxy)

/-- Per-hue version, avoiding any need to express the continuous summands as radial functions. -/
lemma hueParts (hsplit : ∀ (v : L.H), (∀ a : Circle, L.R a v = v) →
    ∃ F : ℂ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (L.T z v) v = F z) :
    ∀ i : Fin k, ∃ F : ℂ → ℝ, Continuous F ∧ ∀ x y : ℂ, x ≠ y →
      L.μ.real ({ω : Config k | ω x = i} ∩ {ω | ω y = i}) = F (x-y) := by
  intro i
  obtain ⟨F,hc,hF⟩ := hsplit (L.bit i 0) (fun a ↦ L.R_bit_zero a i)
  refine ⟨F,hc,fun x y hxy ↦ ?_⟩
  calc L.μ.real ({ω : Config k | ω x = i} ∩ {ω | ω y = i})
       = inner ℝ (L.bit i x) (L.bit i y) := (L.bit_inner i x y).symm
     _ = inner ℝ (L.T x (L.bit i 0)) (L.T y (L.bit i 0)) := by simp
     _ = _ := (L.inner_translate x y _).trans (hF (x-y) (sub_ne_zero.mpr hxy))

lemma ae_proper {x y : ℂ} (h : dist x y=1) :
    ∀ᵐ ω : Config k ∂L.μ, ω x ≠ ω y :=
  Eventually.of_forall fun ω ↦ config_proper ω x y ((dist_eq_norm x y).symm.trans h)

end Law
end Orbit18
