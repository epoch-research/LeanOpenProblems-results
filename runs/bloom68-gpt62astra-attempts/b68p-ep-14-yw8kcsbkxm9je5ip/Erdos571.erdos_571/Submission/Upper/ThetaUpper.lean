import Submission.Upper.ThetaForce
import Submission.Upper.Regularize

/-! # The Faudree--Simonovits theta upper bound

An almost-regular host with minimum degree at least a sufficiently large
constant times `m^(1/k)` satisfies `power_contained_of_scale`. Almost
regularization is used only here, not in the finite walk argument.
-/

namespace Erdos571.Theta
open SimpleGraph Filter Alg

/-- `Theta_{k,t}` in the clean-rooted-power format, for `k ≥ 2`. -/
noncomputable abbrev thetaGraph (k t : ℕ) := cleanPower (rootedPath (k-1)) t

/-- The upper bound with the number of internal vertices as parameter. -/
theorem power_upper {u : ℕ} (hu : 0 < u) (t : ℕ) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (cleanPower (rootedPath u) t) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1+((u+1 : ℕ) : ℝ)⁻¹)) := by
  classical
  let k := u+1
  have hk : 0 < k := Nat.succ_pos u
  let K := Regularize.factor (k : ℝ)⁻¹
  let B := coeff k t K
  apply Regularize.isBigO_of_embedding _ (x := (k : ℝ)⁻¹) (by positivity) (C := (B : ℝ)+1) (D := 0)
  intro m d G _ hm hd _ hC hlo hhi
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  apply power_contained_of_scale G hu hd (K := K) (fun v ↦ hlo.trans (G.minDegree_le_degree v))
    (fun v ↦ (G.degree_le_maxDegree v).trans hhi)
  rw [Fintype.card_fin]
  have hm' : 0 < (m : ℝ) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hl : (B : ℝ) * (m : ℝ) ^ (k : ℝ)⁻¹ < d := (mul_lt_mul_of_pos_right (lt_add_one _) hm').trans_le hC
  have h := pow_lt_pow_left₀ hl (by positivity) hk.ne'
  rw [mul_pow,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne',mul_comm] at h
  exact_mod_cast h

/-- For *every fixed* `t` the `k`-edge theta graph has extremal number
`O(n^(1+1/k))`. The constant can depend on `k,t`. -/
theorem theta_upper (k t : ℕ) (hk : 2 ≤ k) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (thetaGraph k t) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1+1/(k : ℝ))) := by
  simpa only [thetaGraph,one_div,Nat.sub_add_cancel (by omega : 1 ≤ k)] using
    power_upper (u := k-1) (by omega) t

end Erdos571.Theta
