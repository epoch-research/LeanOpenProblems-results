import Submission.Proof.BVProgressions30

/-! Direct adapter for the centered, maximal Siegel--Walfisz estimate. -/
namespace BVSWAdapter30
open Finset Filter BVProgressions30 BVInd30 BVVaughan30 BVMeanWrapper30
open scoped BigOperators Classical

/-- Literal centered statement of the analytic input, uniform even in the inner endpoint. -/
noncomputable def MaxSW : Prop := ∀ A B : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (q : ℝ) ≤ (1+Real.log ((Y:ℝ)+2))^B → ∀ n ≤ Y,
        ‖(∑ i ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt i : ℂ)*χ (i : ZMod q)) -
          (if χ=1 then (n:ℂ) else 0)‖ ≤ (Y:ℝ)/(1+Real.log ((Y:ℝ)+2))^A

theorem smallPrefixes_of_maxSW (sw : MaxSW) : SmallPrefixes := by
  intro A B
  filter_upwards [sw A B] with Y H
  constructor
  · intro n hn
    have h1 : ((1:ℕ):ℝ) ≤ (1+Real.log ((Y:ℝ)+2))^B := by
      simpa only [Nat.cast_one, logWeight] using (one_le_pow₀ (one_le_logWeight Y) (n:=B))
    have e := H 1 (1:DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one h1 n hn
    change ‖psi (1:DirichletCharacter ℂ 1) n - _‖ ≤ _ at e
    rw [psi_level_one,if_pos rfl] at e
    simpa only [←Complex.ofReal_natCast, ← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs] using e
  · intro q hq hq' η
    let : NeZero q := ⟨by omega⟩
    have he : η.val ≠ 1 := by
      intro h1
      have h := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
      rw [show η.val.conductor = q from η.2] at h
      omega
    apply sup'_le; intro n hn
    have e := H q η.val η.2 hq' n (mem_range_succ_iff.mp hn)
    simpa only [if_neg he, sub_zero, logWeight, psi, twistSum] using e

end BVSWAdapter30
