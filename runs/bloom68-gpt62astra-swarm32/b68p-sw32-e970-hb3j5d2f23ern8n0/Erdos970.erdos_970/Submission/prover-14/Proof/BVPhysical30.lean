import Submission.Proof.BVProgressionsIoc30

/-! Translating the progression inequality to the size of the physical interval.
The (possibly signed-shifted) windows in the prime probe can extend up to `X log(X)^J`,
and the fixed modulus factor may be polylogarithmic. The error is normalized by `X`.
-/
namespace BVPhysical30
open Finset Filter BVInd30 BVMeanWrapper30 BVProgressions30 BVProgressionsIoc30
open scoped BigOperators

/-- Uniformly absorb a fixed polylogarithmic modulus factor into the power margin. -/
theorem eventual_level (B : ℕ) {α : ℝ} (hα : α < 1/13) : ∀ᶠ X : ℕ in atTop,
    ∀ v D : ℕ, (v:ℝ) ≤ Real.log X^B → (D:ℝ) ≤ (X:ℝ)^α → (v*D)^13 ≤ X := by
  have he := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (sub_pos.mpr hα)).bound zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)) he, eventually_ge_atTop (1:ℕ)]
    with X h h1 v D hv hd
  have hx : 0 < (X:ℝ) := by exact_mod_cast h1
  change ‖(Real.log X)^(B:ℝ)‖ ≤ 1 * ‖(X:ℝ)^((1:ℝ)/13 - α)‖ at h
  rw [one_mul, Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at h
  have hav : (v:ℝ) * D ≤ (X:ℝ) ^ (1/13:ℝ) := by
    calc _ ≤ (X:ℝ)^((1:ℝ)/13 - α) * (X:ℝ)^α := mul_le_mul (hv.trans h) hd (by positivity) (by positivity)
         _ = _ := by rw [←Real.rpow_add hx]; congr 1; ring
  have hh := pow_le_pow_left₀ (by positivity) hav 13
  rw [←Real.rpow_natCast ((X:ℝ)^(1/13:ℝ)) 13,←Real.rpow_mul hx.le, show (1 / 13:ℝ) * ↑(13:ℕ) = 1 by norm_num,
    Real.rpow_one] at hh
  exact_mod_cast hh

/-- The data and the error in one scale. The modulus factor, each endpoint, and the
class modulo `v*d` may vary with `X`. Log powers `B,J` need not coincide. -/
theorem eventual_thetaIoc (hsw : SmallPrefixes) (A B J : ℕ) {α : ℝ} (hα : α < 1/13) :
    ∀ᶠ X : ℕ in atTop, ∀ v D : ℕ, 0 < v → (v:ℝ) ≤ Real.log X^B →
      0 < D → (D:ℝ) ≤ (X:ℝ)^α → ∀ a : (d:ℕ) → (ZMod (v*d))ˣ,
      ∀ lo hi : ℕ → ℕ, (∀ d, lo d ≤ hi d) → (∀ d, (hi d:ℝ) ≤ (X:ℝ) * Real.log X^J) →
        (∑ d ∈ Icc 1 D, |APthetaIoc (v*d) (a d) (lo d) (hi d) -
          ((hi d:ℝ) - lo d)/(v*d).totient|) ≤ (X:ℝ) / Real.log X^A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_bvt_thetaIoc hsw (A+J+1))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  filter_upwards [eventually_ge_atTop N, hlog, eventually_ge_atTop (1:ℕ), eventual_level B hα] with
    X hn hl hx hlevel v D hv hvb hD hDa a lo hi hlt hhi
  let L := Real.log X
  have hL : 2 ≤ L := hl
  have hlp : 0 < L := by linarith
  have hxl : 1 ≤ L^J := one_le_pow₀ (by linarith)
  let Y := ⌊(X:ℝ) * L^J⌋₊
  have hxy : X ≤ Y := Nat.le_floor (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxl (Nat.cast_nonneg X))
  have hyle : (Y:ℝ) ≤ (X:ℝ)*L^J := Nat.floor_le (by positivity)
  have hyl : L ≤ logWeight Y := by
    have hxp : 0 < (X:ℝ) := by exact_mod_cast hx
    have e := Real.log_le_log hxp (by have hxy' : (X:ℝ) ≤ Y := by exact_mod_cast hxy
                                      linarith : (X:ℝ) ≤ (Y:ℝ)+2)
    unfold L logWeight; linarith only [e]
  have bound := hN Y (hn.trans hxy) v D (Nat.mul_pos hv hD) ((hlevel v D hvb hDa).trans hxy) a lo hi hlt
    (fun d ↦ Nat.le_floor (hhi d))
  refine bound.trans ?_
  calc
    2*((Y:ℝ) / logWeight Y^(A+J+1)) ≤ 2*(((X:ℝ)*L^J)/ L^(A+J+1)) := by gcongr
    _ ≤ L*(((X:ℝ)*L^J)/ L^(A+J+1)) := by gcongr
    _ = _ := by change _ = (X:ℝ)/L^A; rw [pow_succ,pow_add]; field_simp

end BVPhysical30
