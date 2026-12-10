import Submission.ReciprocalAt773
import Submission.SlowBudget

/-! # The reciprocal theorem at the sequence scale `N = M^1000`

All input and output capacities are natural numbers. The width may carry an
independently chosen subpower real loss. In particular no lower bound on the
width, nor any growth of the *budget* to infinity, is required.
-/

namespace Erdos773.Reciprocal

open Filter

/-- An explicit output capacity for every input `K`, including `K = 0, 1`. -/
def seqBudget (K : ℕ) : ℕ := (max 2 K)^50000

set_option exponentiation.threshold 50000 in
theorem seqBudget_pos (K : ℕ) : 0 < seqBudget K := by
  unfold seqBudget
  exact pow_pos ((by decide : 0 < 2).trans_le (le_max_left 2 K)) 50000

private theorem slow_padded {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ))) :
    Slow (fun k => M k^1000) (fun k => (max 2 (K k) : ℕ)) := by
  have hN : Tendsto (fun k => M k^1000) atTop atTop :=
    (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp hM
  simpa only [Nat.cast_max, Nat.cast_ofNat] using
    (Slow.const hN (show (1:ℝ) ≤ 2 by norm_num)).max hK

theorem slow_seqBudget {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ))) :
    Slow (fun k => M k^1000) (fun k => (seqBudget (K k):ℝ)) := by
  simpa only [seqBudget, Nat.cast_pow] using (slow_padded hM hK).pow 50000

/-- Every fixed product of slow costs, however large its fixed exponents,
fits below the first power of `M` eventually. -/
private theorem eventually_le_scale {M : ℕ → ℕ} {f : ℕ → ℝ}
    (hf : Slow (fun k => M k^1000) f) : ∀ᶠ k in atTop, f k ≤ (M k:ℝ) := by
  filter_upwards [hf.bound (show (0:ℝ) < (1000:ℝ)⁻¹ by norm_num)] with k hk
  apply hk.trans_eq
  rw [Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by decide : (1000:ℕ) ≠ 0)

private theorem fit_width {m d : ℕ} {w ε : ℝ} (hm : 320 ≤ m)
    (hcost : (d:ℝ)^50000*w ≤ m) (he : ε ≤ 320*(m:ℝ)^4*(w/(m^1000:ℕ))) :
    (d:ℝ)^50000*((m:ℝ)+1)^46*ε < 1 := by
  have hm' : (320:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) < m := by linarith
  have hp : (m:ℝ)+1 ≤ (m:ℝ)^2 := by nlinarith only [sq_nonneg ((m:ℝ)-2), hm']
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt ?_
  rw [← mul_div_assoc, ← mul_div_assoc, Nat.cast_pow, div_lt_one (by positivity : 0 < (m:ℝ)^1000)]
  calc
    _ = (d^50000*w) * ((m:ℝ)+1)^46 * 320 * (m:ℝ)^4 := by ac_rfl
    _ ≤ (m:ℝ) * ((m:ℝ)+1)^46 * 320 * (m:ℝ)^4 := by gcongr
    _ ≤ (m:ℝ) * ((m:ℝ)^2)^46 * m * (m:ℝ)^4 := by gcongr
    _ = (m:ℝ)^98 := by ring
    _ < (m:ℝ)^1000 := pow_lt_pow_right₀ h1 (by decide)

set_option exponentiation.threshold 50000 in
/-- Uniformly in the actual width, including zero: *both* the input and the
conclusion of the finite theorem use `ε`, not its upper bound. -/
theorem eventually_reciprocalAt {M K : ℕ → ℕ} {W : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ)))
    (hW : Slow (fun k => M k^1000) W) :
    ∀ᶠ k in atTop, ∀ ε : ℝ, ε ≤ 320*(M k:ℝ)^4*(W k/(M k^1000:ℕ)) →
      RowRays.ReciprocalAt (M k) (K k) (seqBudget (K k)) ε := by
  have hD := slow_padded hM hK
  filter_upwards [eventually_le_scale (hD.pow 3000), eventually_le_scale ((hD.pow 50000).mul hW),
    hM.eventually_ge_atTop 320] with k hr hc hm
  intro ε he
  unfold seqBudget
  intro S hbox hden U C V hV
  exact reciprocalAt (le_max_left 2 (K k)) (by exact_mod_cast hr) (fit_width hm hc he) S hbox
    (hden.trans (Nat.mul_le_mul_right _ (le_max_right 2 (K k)))) U C V
    (hV.trans (le_max_right ..))

/-- Rule with a single slow natural output. The budgets in the error and in
the finite theorem may be different slow sequences. -/
theorem reciprocalAt_rule {M K : ℕ → ℕ} {W : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ)))
    (hW : Slow (fun k => M k^1000) W) :
    ∃ J : ℕ → ℕ, Slow (fun k => M k^1000) (fun k => (J k:ℝ)) ∧
      ∀ᶠ k in atTop, 0 < J k ∧ RowRays.ReciprocalAt (M k) (K k) (J k)
        (320*(M k:ℝ)^4*(W k/(M k^1000:ℕ))) := by
  refine ⟨fun k => seqBudget (K k), slow_seqBudget hM hK, ?_⟩
  filter_upwards [eventually_reciprocalAt hM hK hW] with k hk using
    ⟨seqBudget_pos _, hk _ le_rfl⟩

/-- In particular, any two fixed exponents in the reciprocal input `K^a`
and the original width loss `K^b` are allowed. -/
theorem reciprocalAt_pow_rule {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ))) (a b : ℕ) :
    ∃ J : ℕ → ℕ, Slow (fun k => M k^1000) (fun k => (J k:ℝ)) ∧
      ∀ᶠ k in atTop, 0 < J k ∧ RowRays.ReciprocalAt (M k) (K k^a) (J k)
        (320*(M k:ℝ)^4*(K k:ℝ)^b/(M k^1000:ℕ)) := by
  have hA : Slow (fun k => M k^1000) (fun k => ((K k^a:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow] using hK.pow a
  simpa only [mul_div_assoc] using reciprocalAt_rule hM hA (hK.pow b)

/-- Exact reciprocal premise of `RayPacket.family_of_alignedHits`: its row
budget is `2*(12*K)^2`, the fixed-row input is twice that, raised to the tenth
power, and the original aligned width is `1/N`. No ray or CRT input here. -/
theorem family_reciprocal_rule {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : Slow (fun k => M k^1000) (fun k => (K k:ℝ))) :
    ∃ J : ℕ → ℕ, Slow (fun k => M k^1000) (fun k => (J k:ℝ)) ∧
      ∀ᶠ k in atTop, 0 < J k ∧ RowRays.ReciprocalAt (M k) ((2*(2*(12*K k)^2))^10) (J k)
        (320*(M k:ℝ)^4*(1/(M k^1000:ℕ))) := by
  have hN : Tendsto (fun k => M k^1000) atTop atTop :=
    (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp hM
  have h₂ := Slow.const hN (show (1:ℝ) ≤ 2 by norm_num)
  have h₁₂ := Slow.const hN (show (1:ℝ) ≤ 12 by norm_num)
  have hR : Slow (fun k => M k^1000) (fun k => (((2*(2*(12*K k)^2))^10:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      (h₂.mul (h₂.mul ((h₁₂.mul hK).pow 2))).pow 10
  exact reciprocalAt_rule hM hR (Slow.const hN (le_refl (1:ℝ)))

end Erdos773.Reciprocal
