import Submission.DensifyExtension
import Submission.Regularize

/-!
# The real-exponent Erdős–Simonovits upper theorem

The rational clean-template closure only needs `RegularizeBridge`. For
completeness this module also gives the original ordinary upper estimate
for real defect `0 ≤ δ ≤ 1`. It uses the real-exponent host extraction
already proved in `Submission.Regularize`.
-/

namespace E571.Densify
open SimpleGraph Asymptotics Filter
universe u
variable {V : Type u}

/-- A single pair adds one to reciprocal defect. -/
theorem cone_upper_real {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {F : SimpleGraph V} {c : V → Bool} (hc : F.Connected) (hp : Proper F c)
    (h : Upper F (2-δ)) : Upper (cone F c) (2 - δ/(1+δ)) := by
  classical
  let β := (1+δ)⁻¹
  have h1 : 0 < 1+δ := by linarith
  have hβ : 0 < β := inv_pos.mpr h1
  have hβ' : β ≤ 1 := by dsimp [β]; rw [← one_div]; apply (div_le_one₀ h1).mpr; linarith
  obtain ⟨D,hD,hcell⟩ := cone_regular_bound (by linarith : 1 ≤ 2-δ) hc hp h (regularityRatio β)
  let C := 8*D^β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hexp : 2 - δ/(1+δ) = 1+β := by dsimp [β]; field_simp; ring
  rw [hexp]
  apply IsBigO.of_bound C (.of_forall _)
  intro n
  simp only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mpr
  intro G _ hfree
  by_contra! hG
  obtain ⟨m,d,H,hm,hHG,hreg,hscale⟩ := exists_regular_host hβ hβ' hC G hG
  have hd' : (0:ℝ) < 8*d := (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg m) _)).trans_lt hscale
  have hd : 0 < d := by by_contra! he; rw [show d = 0 by omega] at hd'; norm_num at hd'
  have hx := hcell m d H hm hd hreg (fun hi => hfree (hi.trans hHG))
  rw [show 3-(2-δ) = 1+δ by ring] at hx
  have hy := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hx hβ.le
  rw [← Real.rpow_mul (Nat.cast_nonneg _),show (1+δ)*β = 1 from mul_inv_cancel₀ h1.ne',
    Real.rpow_one,Real.mul_rpow (Nat.cast_nonneg _) hD] at hy
  dsimp only [C] at hscale
  linarith only [hy,hscale]

/-- KKL §4's full two-sided extension `F(k)`. For `δ>0`, the reciprocal
of the output defect `δ/(1+k*δ)` is exactly `δ⁻¹+k`. -/
theorem erdos_simonovits_upper {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {F : SimpleGraph V} {c : V → Bool} (hc : F.Connected) (hp : Proper F c)
    (h : Upper F (2-δ)) (k : ℕ) : Upper (extension F c k) (2 - δ/(1+(k:ℝ)*δ)) := by
  induction k generalizing V δ with
  | zero => simpa using upper_of_contained (extension_zero F c) h
  | succ k ih =>
    have h1 : 0 < 1+δ := by linarith
    have hd : 0 ≤ δ/(1+δ) := div_nonneg hδ h1.le
    have hd' : δ/(1+δ) ≤ 1 := (div_le_one₀ h1).mpr (by linarith)
    have u := ih hd hd' (cone_connected F c) (cone_proper hp) (cone_upper_real hδ hδ' hc hp h)
    have hx := upper_of_contained (extension_succ F c k) u
    convert hx using 1
    congr 1
    push_cast
    have h2 : 0 < 1 + (k:ℝ) * (δ/(1+δ)) := by positivity
    have h3 : 0 < 1 + ((k:ℝ)+1) * δ := by positivity
    field_simp; ring

end E571.Densify
