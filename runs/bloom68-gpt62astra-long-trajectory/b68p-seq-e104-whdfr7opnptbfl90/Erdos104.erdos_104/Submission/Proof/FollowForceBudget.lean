import Submission.Proof.FollowForceFrame

/-! # Explicit finite-size conditions for the error budget -/
namespace Audit104.FollowForce
noncomputable section

/-- Coefficient of the total pin weight. `40 A = 24 A + 2·(4 A + 4 A)`
includes the discrepancy surcharge for a dirty incidence at either hub. -/
def noise (n A M : ℕ) (β : ℝ) : ℝ := 8*β*n + 40*(A:ℝ) + 18*M*n/(β*(A:ℝ)^2)

structure Budget (n A M : ℕ) (β ε K C : ℝ) : Prop where
  pos : 0 < A
  fits : A ≤ n
  beta_pos : 0 < β
  half : β < 1/2
  small : noise n A M β * (2*C*n) ≤ ε/(32*K)*(n:ℝ)^2

/-- A direct way to construct `Budget`: just bound the single-place fraction
and use the integer cap `⌊α n⌋`. This statement has no field or table inputs. -/
theorem budget_of_fractions {n M : ℕ} {α β μ ε K C : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hn : 2 ≤ α*n) (hβ : 0 < β) (hh : β < 1/2) (hC : 0 ≤ C)
    (hM : (M:ℝ) ≤ μ*(n:ℝ)^2)
    (hsmall : 2*C*(8*β+40*α+72*μ/(β*α^2)) ≤ ε/(32*K)) : Budget n ⌊α*n⌋₊ M β ε K C := by
  let A := ⌊α*(n:ℝ)⌋₊
  have hnn : (0:ℝ) < n := by by_contra! h; nlinarith only [hn,mul_nonpos_of_nonneg_of_nonpos hα.le h]
  have hA₀ : (A:ℝ) ≤ α*n := Nat.floor_le (by positivity)
  have hA₁ : α*n/2 ≤ (A:ℝ) := by dsimp [A]; linarith [Nat.lt_floor_add_one (α*(n:ℝ))]
  have hA : (0:ℝ) < A := by linarith
  have hden : 0 < β*(A:ℝ)^2 := by positivity
  have hden' : 0 < β*α^2 := by positivity
  have hμ : 0 ≤ μ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg M).trans hM) (by positivity)
  have hs : (α*(n:ℝ))^2 ≤ 4*(A:ℝ)^2 := by
    have h := mul_self_le_mul_self (by positivity : 0 ≤ α*(n:ℝ)) (show α*n ≤ 2*(A:ℝ) by linarith)
    nlinarith only [h]
  have hf : 18*(M:ℝ)/(β*(A:ℝ)^2) ≤ 72*μ/(β*α^2) := by
    rw [div_le_div_iff₀ hden hden']
    nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ 18*β*α^2 by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 18*β*μ by positivity)]
  have hc : noise n A M β ≤ (8*β+40*α+72*μ/(β*α^2))*n := by
    unfold noise
    rw [← div_mul_eq_mul_div, add_mul, add_mul]
    exact add_le_add (add_le_add le_rfl (by linarith only [hA₀])) (mul_le_mul_of_nonneg_right hf hnn.le)
  refine ⟨by exact_mod_cast hA, by exact_mod_cast hA₀.trans (mul_le_of_le_one_left hnn.le hα₁), hβ, hh, ?_⟩
  calc
    _ ≤ ((8*β+40*α+72*μ/(β*α^2))*n)*(2*C*n) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2*C*(8*β+40*α+72*μ/(β*α^2)))*(n:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)

/-- A sufficient fixed pricing fraction for any requested tolerance `τ`.
The model can then use the larger `τ` by `Frame.model_bill_mono`. -/
def fraction (ε K C τ : ℝ) : ℝ := min τ (min (1/4) (ε/(6144*K*C)))

theorem fraction_pos {ε K C τ : ℝ} (he : 0 < ε) (hK : 0 < K) (hC : 0 < C) (ht : 0 < τ) :
    0 < fraction ε K C τ := lt_min ht (lt_min (by norm_num) (by positivity))

/-- Only two size tests remain: `γ n ≥ 2` and a sufficiently small parent
mixed fraction. Neither depends on `J` or the number of places. -/
theorem fixed_budget {n M : ℕ} {ε K C τ : ℝ} (he : 0 < ε) (hK : 0 < K) (hC : 0 < C) (ht : 0 < τ)
    (hn : 2 ≤ fraction ε K C τ * n)
    (hm : (M:ℝ) ≤ (ε*(fraction ε K C τ)^3/(9216*K*C))*(n:ℝ)^2) :
    Budget n ⌊fraction ε K C τ * n⌋₊ M (fraction ε K C τ) ε K C := by
  let γ := fraction ε K C τ
  have hg : 0 < γ := fraction_pos he hK hC ht
  have h₁ : γ ≤ 1/4 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : γ ≤ ε/(6144*K*C) := (min_le_right ..).trans (min_le_right ..)
  have hh := (le_div_iff₀ (by positivity)).mp h₂
  apply budget_of_fractions hg (by linarith) hn hg (by linarith) hC.le hm
  change 2*C*(8*γ+40*γ+72*(ε*γ^3/(9216*K*C))/(γ*γ^2)) ≤ _
  rw [show 72*(ε*γ^3/(9216*K*C))/(γ*γ^2) = ε/(128*K*C) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith only [hh]

end
end Audit104.FollowForce
