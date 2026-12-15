import FormalConjecturesUtil
import Submission.SieveReduction
import Submission.LacunaryDichotomy
import Submission.VernierCaliper

/-!
# Algebraic Multiscale Moment Induction and Exact Rational Expansion for Erdős Problem 208
-/

open Finset

namespace Erdos208

/-- **Exact Finite Polynomial Identity for `(1 + u)^2`**:
For every `D : ℕ` and every `u : ℝ`,
`1 - (1 + u)^2 * ∑ d ∈ range (D + 1), (-1)^d * (d + 1) * u^d =
  (-1)^(D + 1) * u^(D + 1) * ((D + 2) + (D + 1) * u)`. -/
lemma one_sub_one_add_sq_mul_sum (D : ℕ) (u : ℝ) :
    1 - (1 + u) ^ 2 * ∑ d ∈ range (D + 1), (-1 : ℝ) ^ d * ((d : ℝ) + 1) * u ^ d =
      (-1 : ℝ) ^ (D + 1) * u ^ (D + 1) * (((D : ℝ) + 2) + ((D : ℝ) + 1) * u) := by
  induction D with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.cast_zero, mul_one, pow_one]
    ring
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← sub_sub, ih]
    push_cast
    rw [pow_succ (-1 : ℝ) (m + 1), pow_succ u (m + 1)]
    ring

/-- **Exact Finite Algebraic Expansion of `1 / (1 + u)^2`**:
For every `D : ℕ` and every `u : ℝ` with `1 + u ≠ 0`,
`1 / (1 + u)^2 - ∑ d ∈ range (D + 1), (-1)^d * (d + 1) * u^d =
  (-1)^(D + 1) * u^(D + 1) * ((D + 2) + (D + 1) * u) / (1 + u)^2`. -/
theorem inv_one_add_sq_expansion (D : ℕ) (u : ℝ) (hu : 1 + u ≠ 0) :
    1 / (1 + u) ^ 2 - ∑ d ∈ range (D + 1), (-1 : ℝ) ^ d * ((d : ℝ) + 1) * u ^ d =
      (-1 : ℝ) ^ (D + 1) * u ^ (D + 1) * (((D : ℝ) + 2) + ((D : ℝ) + 1) * u) / (1 + u) ^ 2 := by
  have hsq : (1 + u) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [div_sub' hsq, one_sub_one_add_sq_mul_sum]


/-- **Homogeneous Two-Point Square Expansion Identity in `ℤ`**:
For every `r : ℕ` and `n₀, nᵢ : ℤ`,
`n₀ ^ (r + 1) - nᵢ ^ 2 * ∑ d ∈ range r, (-1)^d * (d + 1) * n₀ ^ (r - 1 - d) * (nᵢ - n₀) ^ d =
  (-1)^r * (nᵢ - n₀) ^ r * (n₀ + r * nᵢ)`. -/
lemma homogeneous_sq_expansion (r : ℕ) (n₀ nᵢ : ℤ) :
    n₀ ^ (r + 1) -
        nᵢ ^ 2 * ∑ d ∈ range r, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d) * (nᵢ - n₀) ^ d =
      (-1 : ℤ) ^ r * (nᵢ - n₀) ^ r * (n₀ + (r : ℤ) * nᵢ) := by
  induction r with
  | zero =>
    simp only [zero_add, pow_one, range_zero, sum_empty, mul_zero, sub_zero, pow_zero, one_mul,
      Nat.cast_zero]
    ring
  | succ m ih =>
    rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hsum : ∑ d ∈ range m,
        (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (m - d) * (nᵢ - n₀) ^ d =
      n₀ * ∑ d ∈ range m,
        (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (m - 1 - d) * (nᵢ - n₀) ^ d := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hd
      have hsub : m - d = (m - 1 - d) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum, mul_add, ← sub_sub]
    have hstep : n₀ ^ (m + 1 + 1) -
        nᵢ ^ 2 * (n₀ * ∑ d ∈ range m, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (m - 1 - d) * (nᵢ - n₀) ^ d) =
      n₀ * (n₀ ^ (m + 1) -
        nᵢ ^ 2 * ∑ d ∈ range m, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (m - 1 - d) * (nᵢ - n₀) ^ d) := by
      rw [pow_succ' n₀ (m + 1)]
      ring
    rw [hstep, ih]
    push_cast
    rw [pow_succ (-1 : ℤ) m, pow_succ (nᵢ - n₀) m]
    ring

/-- The `d`-th polynomial moment of a weight vector `v` on `A` centered at `n₀`:
`moment A v n n₀ d = ∑ i ∈ A, v i * (n i - n₀)^d`. -/
def moment {α : Type*} (A : Finset α) (v n : α → ℤ) (n₀ : ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ A, v i * (n i - n₀) ^ d

/-- **Binomial Moment Shift Identity**:
Expanding `(n i - n₁)^d = ((n i - n_m) + (n_m - n₁))^d` via `add_pow` expresses the moment
centered at `n₁` in terms of moments centered at `n_m`:
`moment A v n n₁ d = ∑ k ∈ range (d + 1), (d.choose k) * moment A v n n_m k * (n_m - n₁)^(d - k)`. -/
theorem moment_shift_eq {α : Type*} (A : Finset α) (v n : α → ℤ) (n₁ n_m : ℤ) (d : ℕ) :
    moment A v n n₁ d =
      ∑ k ∈ range (d + 1), (d.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (d - k) := by
  unfold moment
  have h1 : ∀ i ∈ A, v i * (n i - n₁) ^ d =
      ∑ k ∈ range (d + 1),
        (d.choose k : ℤ) * ((v i * (n i - n_m) ^ k) * (n_m - n₁) ^ (d - k)) := by
    intro i _
    have hsplit : n i - n₁ = (n i - n_m) + (n_m - n₁) := by ring
    rw [hsplit, add_pow, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, ← sum_mul, mul_assoc]

/-- **Vanishing-Moment Binomial Reduction**:
If `v ∈ Λ_{r-1}(A)` (i.e., `moment A v n n_m k = 0` for all `k < r - 1`), then for `d = r`,
all terms `k < r - 1` vanish, leaving:
`moment A v n n₁ r = r * moment A v n n_m (r - 1) * (n_m - n₁) + moment A v n n_m r`. -/
theorem moment_shift_of_vanishing {α : Type*} (A : Finset α) (v n : α → ℤ) (n₁ n_m : ℤ)
    (r : ℕ) (hr : 1 ≤ r) (hvan : ∀ k < r - 1, moment A v n n_m k = 0) :
    moment A v n n₁ r =
      (r : ℤ) * moment A v n n_m (r - 1) * (n_m - n₁) + moment A v n n_m r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_add_of_le' hr
  rw [moment_shift_eq A v n n₁ n_m (m + 1)]
  rw [sum_range_succ, sum_range_succ]
  have hzero : ∑ k ∈ range m,
      ((m + 1).choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (m + 1 - k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rw [hvan k (by omega), mul_zero, zero_mul]
  rw [hzero, zero_add]
  have hc1 : (m + 1).choose m = m + 1 := Nat.choose_succ_self_right m
  have hc2 : (m + 1).choose (m + 1) = 1 := Nat.choose_self (m + 1)
  have hsub1 : m + 1 - m = 1 := by omega
  have hsub2 : m + 1 - (m + 1) = 0 := by omega
  rw [hc1, hc2, hsub1, hsub2, pow_one, pow_zero]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring


/-- If `∀ k < r, moment A v n n_m k = 0`, then `moment A v n n₁ d = 0` for all `d < r` around any center `n₁`. -/
lemma moment_of_vanishing_lt {α : Type*} (A : Finset α) (v n : α → ℤ) (n₁ n_m : ℤ)
    (r d : ℕ) (hd : d < r) (hvan : ∀ k < r, moment A v n n_m k = 0) :
    moment A v n n₁ d = 0 := by
  rw [moment_shift_eq A v n n₁ n_m d]
  refine sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk
  rw [hvan k (by omega), mul_zero, zero_mul]

/-- If `∀ k < r, moment A v n n_m k = 0`, then `moment A v n n₁ r = moment A v n n_m r` is translation-invariant. -/
lemma moment_of_vanishing_eq {α : Type*} (A : Finset α) (v n : α → ℤ) (n₁ n_m : ℤ)
    (r : ℕ) (hvan : ∀ k < r, moment A v n n_m k = 0) :
    moment A v n n₁ r = moment A v n n_m r := by
  rw [moment_shift_eq A v n n₁ n_m r, sum_range_succ]
  have hzero : ∑ k ∈ range r, (r.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (r - k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rw [hvan k hk, mul_zero, zero_mul]
  rw [hzero, zero_add, Nat.choose_self, Nat.sub_self, pow_zero]
  ring

/-- Upper bound on shifted higher moments when moments below `r - 1` vanish:
If `∀ k < r - 1, moment A v n n_m k = 0` and for `k ∈ Ico (r - 1) (d + 1)`,
`|moment A v n n_m k| ≤ C_prev k * μ * D_sub ^ (k - (r - 1))`, with `D_sub ≤ Δ` and `|n_m - n₁| ≤ Δ`
and `Δ ≤ B`, then for `d ≥ r`,
`|moment A v n n₁ d| ≤ (∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * C_prev k) * μ * Δ * B ^ (d - r)`. -/
lemma moment_shift_bound_of_vanishing {α : Type*} (A : Finset α) (v n : α → ℤ) (n₁ n_m μ D_sub Δ B : ℤ)
    (r d : ℕ) (C_prev : ℕ → ℤ)
    (hr : 1 ≤ r) (hrd : r ≤ d)
    (hμ : 0 ≤ μ) (hD_sub : 0 ≤ D_sub) (hD_le : D_sub ≤ Δ) (hΔ_le : Δ ≤ B)
    (hdist : |n_m - n₁| ≤ Δ)
    (hvan : ∀ k < r - 1, moment A v n n_m k = 0)
    (hC_pos : ∀ k ∈ Ico (r - 1) (d + 1), 0 ≤ C_prev k)
    (hmom : ∀ k ∈ Ico (r - 1) (d + 1),
      |moment A v n n_m k| ≤ C_prev k * μ * D_sub ^ (k - (r - 1))) :
    |moment A v n n₁ d| ≤
      (∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * C_prev k) * μ * Δ * B ^ (d - r) := by
  have hΔ : 0 ≤ Δ := le_trans hD_sub hD_le
  have hr_le : r - 1 ≤ d + 1 := by omega
  rw [moment_shift_eq A v n n₁ n_m d, ← sum_range_add_sum_Ico _ hr_le]
  have hzero : ∑ k ∈ range (r - 1), (d.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (d - k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rw [hvan k hk, mul_zero, zero_mul]
  rw [hzero, zero_add]
  have heach : ∀ k ∈ Ico (r - 1) (d + 1),
      |(d.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (d - k)| ≤
        ((d.choose k : ℤ) * C_prev k) * (μ * Δ * B ^ (d - r)) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have h1 : D_sub ^ (k - (r - 1)) ≤ Δ ^ (k - (r - 1)) :=
      pow_le_pow_left₀ hD_sub hD_le _
    have h2 : |n_m - n₁| ^ (d - k) ≤ Δ ^ (d - k) :=
      pow_le_pow_left₀ (abs_nonneg _) hdist _
    have h_mom_k : |moment A v n n_m k| ≤ C_prev k * μ * Δ ^ (k - (r - 1)) :=
      le_trans (hmom k (mem_Ico.2 hk))
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hC_pos k (mem_Ico.2 hk)) hμ))
    have h_prod : |moment A v n n_m k| * |n_m - n₁| ^ (d - k) ≤
        (C_prev k * μ * Δ ^ (k - (r - 1))) * Δ ^ (d - k) :=
      mul_le_mul h_mom_k h2 (pow_nonneg (abs_nonneg _) _)
        (mul_nonneg (mul_nonneg (hC_pos k (mem_Ico.2 hk)) hμ) (pow_nonneg hΔ _))
    have h_exp : Δ ^ (k - (r - 1)) * Δ ^ (d - k) ≤ Δ * B ^ (d - r) := by
      rw [← pow_add]
      have h_add : k - (r - 1) + (d - k) = 1 + (d - r) := by omega
      rw [h_add, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ hΔ_le (d - r)) hΔ
    have h_comb : (C_prev k * μ * Δ ^ (k - (r - 1))) * Δ ^ (d - k) ≤
        C_prev k * μ * (Δ * B ^ (d - r)) := by
      rw [mul_assoc (C_prev k * μ)]
      exact mul_le_mul_of_nonneg_left h_exp (mul_nonneg (hC_pos k (mem_Ico.2 hk)) hμ)
    calc (d.choose k : ℤ) * |moment A v n n_m k| * |n_m - n₁| ^ (d - k)
      _ = (d.choose k : ℤ) * (|moment A v n n_m k| * |n_m - n₁| ^ (d - k)) := by ring
      _ ≤ (d.choose k : ℤ) * (C_prev k * μ * (Δ * B ^ (d - r))) :=
          mul_le_mul_of_nonneg_left (le_trans h_prod h_comb) (Nat.cast_nonneg _)
      _ = ((d.choose k : ℤ) * C_prev k) * (μ * Δ * B ^ (d - r)) := by ring
  calc |∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (d - k)|
    _ ≤ ∑ k ∈ Ico (r - 1) (d + 1), |(d.choose k : ℤ) * moment A v n n_m k * (n_m - n₁) ^ (d - k)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico (r - 1) (d + 1), ((d.choose k : ℤ) * C_prev k) * (μ * Δ * B ^ (d - r)) :=
        sum_le_sum heach
    _ = (∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * C_prev k) * μ * Δ * B ^ (d - r) := by
        rw [← sum_mul]
        ring


/-- **Linearity of Moments for Superpositions of Sub-Clusters (Zero Disjointness Needed!)**:
For any family of subsets `A : ℕ → Finset α`, weight vectors `v : ℕ → α → ℤ`, and coefficients
`c : ℕ → ℤ`, setting `A_new = (range M).biUnion A` and
`v_new i = ∑ s ∈ range M, if i ∈ A s then c s * v s i else 0` gives
`moment A_new v_new n n₀ d = ∑ s ∈ range M, c s * moment (A s) (v s) n n₀ d`. -/
lemma moment_biUnion_linear_comb {α : Type*} [DecidableEq α]
    (M : ℕ) (A : ℕ → Finset α) (v : ℕ → α → ℤ) (c : ℕ → ℤ) (n : α → ℤ) (n₀ : ℤ) (d : ℕ) :
    let A_new := (range M).biUnion A
    let v_new := fun i => ∑ s ∈ range M, if i ∈ A s then c s * v s i else 0
    moment A_new v_new n n₀ d = ∑ s ∈ range M, c s * moment (A s) (v s) n n₀ d := by
  intro A_new v_new
  unfold moment
  have h1 : ∀ i ∈ A_new, v_new i * (n i - n₀) ^ d =
      ∑ s ∈ range M, if i ∈ A s then c s * (v s i * (n i - n₀) ^ d) else 0 := by
    intro i _
    dsimp [v_new]
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter]
  have h_filt : A_new.filter (fun i => i ∈ A s) = A s := by
    ext i
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.2 ⟨s, hs, h⟩, h⟩⟩
  rw [h_filt, ← mul_sum]

/-- **Triangle Inequality for `ℓ₁`-Norm of Superpositions of Sub-Clusters**:
With `A_new` and `v_new` as above,
`∑ i ∈ A_new, |v_new i| ≤ ∑ s ∈ range M, |c s| * ∑ i ∈ A s, |v s i|`. -/
lemma sum_abs_biUnion_linear_comb {α : Type*} [DecidableEq α]
    (M : ℕ) (A : ℕ → Finset α) (v : ℕ → α → ℤ) (c : ℕ → ℤ) :
    let A_new := (range M).biUnion A
    let v_new := fun i => ∑ s ∈ range M, if i ∈ A s then c s * v s i else 0
    ∑ i ∈ A_new, |v_new i| ≤ ∑ s ∈ range M, |c s| * ∑ i ∈ A s, |v s i| := by
  intro A_new v_new
  have h1 : ∀ i ∈ A_new, |v_new i| ≤
      ∑ s ∈ range M, if i ∈ A s then |c s| * |v s i| else 0 := by
    intro i _
    dsimp [v_new]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun s _ => ?_)
    split_ifs
    · rw [abs_mul]
    · rw [abs_zero]
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  rw [← sum_filter]
  have h_filt : A_new.filter (fun i => i ∈ A s) = A s := by
    ext i
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.2 ⟨s, hs, h⟩, h⟩⟩
  rw [h_filt, ← mul_sum]


/-- **Inductive Two-Scale Cluster Moment Step (`I(r - 1) ⟹ I(r)`)**:
Combines `b + 1` sub-clusters `A 0, ..., A b` at level `r - 1` into a level-`r` cluster `(A_new, v_new)`
with vanishing moments `< r`, lower-bounded `r`-th moment, and linear-diameter bounds on all higher moments `d ≥ r`. -/
theorem inductive_two_scale_moment_step {α : Type*} [DecidableEq α]
    (b r : ℕ) (A : ℕ → Finset α) (v : ℕ → α → ℤ) (c n_c μ : ℕ → ℤ) (n : α → ℤ)
    (W₀ L₀ D_sub D_group B : ℤ) (C_prev : ℕ → ℤ)
    (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hW₀ : 1 ≤ W₀) (hL₀ : 1 ≤ L₀) (hD_sub : 0 ≤ D_sub) (hD_group : 0 ≤ D_group)
    (hD_le : D_sub ≤ 2 * D_group)
    (hμ : ∀ s ≤ b, W₀ ≤ μ s ∧ μ s ≤ 2 * W₀)
    (hc : ∀ s ≤ b, |c s| ≤ L₀)
    (hcb : 1 ≤ |c b|)
    (hsum_cμ : ∑ s ∈ range (b + 1), c s * μ s = 0)
    (hvan_prev : ∀ s ≤ b, ∀ d < r - 1, moment (A s) (v s) n (n_c s) d = 0)
    (hmom_r_sub : ∀ s ≤ b, moment (A s) (v s) n (n_c s) (r - 1) = μ s)
    (hCr_pos : 0 ≤ C_prev r)
    (hmom_r : ∀ s ≤ b, |moment (A s) (v s) n (n_c s) r| ≤ C_prev r * μ s * D_sub)
    (hdist_small : ∀ s < b, |n_c s - n_c 0| ≤ D_group)
    (hdist_far : (8 * (b : ℤ) * L₀ + 16 * C_prev r * ((b : ℤ) + 1) * L₀) * D_group ≤ |n_c b - n_c 0|)
    (hdist_B : |n_c b - n_c 0| ≤ B) :
    let A_new := (range (b + 1)).biUnion A
    let v_new := fun i => ∑ s ∈ range (b + 1), if i ∈ A s then c s * v s i else 0
    (∀ d < r, moment A_new v_new n (n_c 0) d = 0) ∧
    (W₀ * |n_c b - n_c 0| ≤ 4 * |moment A_new v_new n (n_c 0) r|) ∧
    (∀ d ≥ r,
      (∀ k ∈ Ico (r - 1) (d + 1), 0 ≤ C_prev k) →
      (∀ s ≤ b, ∀ k ∈ Ico (r - 1) (d + 1),
        |moment (A s) (v s) n (n_c s) k| ≤ C_prev k * μ s * D_sub ^ (k - (r - 1))) →
      |moment A_new v_new n (n_c 0) d| ≤
        (8 * ((b : ℤ) + 1) * L₀ * ∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * C_prev k) *
          |moment A_new v_new n (n_c 0) r| * B ^ (d - r)) := by
  intro A_new v_new
  have h_lower : W₀ * |n_c b - n_c 0| ≤ 4 * |moment A_new v_new n (n_c 0) r| := by
    have h_decomp : moment A_new v_new n (n_c 0) r =
        (r : ℤ) * c b * μ b * (n_c b - n_c 0) +
        ((∑ s ∈ range b, (r : ℤ) * c s * μ s * (n_c s - n_c 0)) +
         ∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c s) r) := by
      rw [moment_biUnion_linear_comb (b + 1) A v c n (n_c 0) r]
      have h_each : ∀ s ∈ range (b + 1),
          c s * moment (A s) (v s) n (n_c 0) r =
            (r : ℤ) * c s * μ s * (n_c s - n_c 0) + c s * moment (A s) (v s) n (n_c s) r := by
        intro s hs
        rw [mem_range] at hs
        rw [moment_shift_of_vanishing (A s) (v s) n (n_c 0) (n_c s) r hr (hvan_prev s (by omega)),
          hmom_r_sub s (by omega)]
        ring
      rw [sum_congr rfl h_each, sum_add_distrib, sum_range_succ]
      ring
    have h_err1 : |∑ s ∈ range b, (r : ℤ) * c s * μ s * (n_c s - n_c 0)| ≤
        (r : ℤ) * (2 * (b : ℤ) * L₀ * W₀ * D_group) := by
      have heach : ∀ s ∈ range b, |(r : ℤ) * c s * μ s * (n_c s - n_c 0)| ≤
          (r : ℤ) * (2 * L₀ * W₀ * D_group) := by
        intro s hs
        rw [mem_range] at hs
        have hμs := hμ s (by omega)
        have hcs := hc s (by omega)
        have hns := hdist_small s hs
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r),
          abs_of_nonneg (by linarith : 0 ≤ μ s)]
        have h1 : |c s| * μ s ≤ L₀ * (2 * W₀) :=
          mul_le_mul hcs hμs.2 (by linarith) (by linarith)
        have h2 : |c s| * μ s * |n_c s - n_c 0| ≤ (L₀ * (2 * W₀)) * D_group :=
          mul_le_mul h1 hns (abs_nonneg _) (by positivity)
        calc (r : ℤ) * |c s| * μ s * |n_c s - n_c 0|
          _ = (r : ℤ) * (|c s| * μ s * |n_c s - n_c 0|) := by ring
          _ ≤ (r : ℤ) * ((L₀ * (2 * W₀)) * D_group) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
          _ = (r : ℤ) * (2 * L₀ * W₀ * D_group) := by ring
      calc |∑ s ∈ range b, (r : ℤ) * c s * μ s * (n_c s - n_c 0)|
        _ ≤ ∑ s ∈ range b, |(r : ℤ) * c s * μ s * (n_c s - n_c 0)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ range b, (r : ℤ) * (2 * L₀ * W₀ * D_group) := sum_le_sum heach
        _ = (r : ℤ) * (2 * (b : ℤ) * L₀ * W₀ * D_group) := by
            rw [sum_const, card_range, nsmul_eq_mul]
            ring
    have h_err2 : |∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c s) r| ≤
        (r : ℤ) * (4 * C_prev r * ((b : ℤ) + 1) * L₀ * W₀ * D_group) := by
      have heach : ∀ s ∈ range (b + 1), |c s * moment (A s) (v s) n (n_c s) r| ≤
          4 * C_prev r * L₀ * W₀ * D_group := by
        intro s hs
        rw [mem_range] at hs
        have hμs := hμ s (by omega)
        have hcs := hc s (by omega)
        have hmoms := hmom_r s (by omega)
        rw [abs_mul]
        have h1 : |moment (A s) (v s) n (n_c s) r| ≤ C_prev r * (2 * W₀) * (2 * D_group) := by
          calc |moment (A s) (v s) n (n_c s) r|
            _ ≤ C_prev r * μ s * D_sub := hmoms
            _ ≤ C_prev r * (2 * W₀) * (2 * D_group) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hμs.2 hCr_pos) hD_le hD_sub
                  (mul_nonneg hCr_pos (by positivity))
        calc |c s| * |moment (A s) (v s) n (n_c s) r|
          _ ≤ L₀ * (C_prev r * (2 * W₀) * (2 * D_group)) :=
              mul_le_mul hcs h1 (abs_nonneg _) (by linarith)
          _ = 4 * C_prev r * L₀ * W₀ * D_group := by ring
      calc |∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c s) r|
        _ ≤ ∑ s ∈ range (b + 1), |c s * moment (A s) (v s) n (n_c s) r| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ range (b + 1), (4 * C_prev r * L₀ * W₀ * D_group) := sum_le_sum heach
        _ = 1 * (4 * C_prev r * ((b : ℤ) + 1) * L₀ * W₀ * D_group) := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (r : ℤ) * (4 * C_prev r * ((b : ℤ) + 1) * L₀ * W₀ * D_group) := by
            refine mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (r : ℤ)) (by positivity)
    have h_main_ge : (r : ℤ) * W₀ * |n_c b - n_c 0| ≤ |(r : ℤ) * c b * μ b * (n_c b - n_c 0)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℤ)),
        abs_of_nonneg (by linarith [(hμ b le_rfl).1] : 0 ≤ μ b)]
      have h1 : W₀ ≤ |c b| * μ b := by
        calc W₀ = 1 * W₀ := by ring
          _ ≤ |c b| * μ b := mul_le_mul hcb (hμ b le_rfl).1 (by linarith) (abs_nonneg _)
      calc (r : ℤ) * W₀ * |n_c b - n_c 0|
        _ ≤ (r : ℤ) * (|c b| * μ b) * |n_c b - n_c 0| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)) (abs_nonneg _)
        _ = (r : ℤ) * |c b| * μ b * |n_c b - n_c 0| := by ring
    have h_tri := abs_add_le (moment A_new v_new n (n_c 0) r)
      (-((∑ s ∈ range b, (r : ℤ) * c s * μ s * (n_c s - n_c 0)) +
         ∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c s) r))
    have h_cancel : moment A_new v_new n (n_c 0) r +
        (-((∑ s ∈ range b, (r : ℤ) * c s * μ s * (n_c s - n_c 0)) +
           ∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c s) r)) =
        (r : ℤ) * c b * μ b * (n_c b - n_c 0) := by
      rw [h_decomp]
      ring
    rw [h_cancel, abs_neg] at h_tri
    have h_err_sum := le_trans (abs_add_le _ _) (add_le_add h_err1 h_err2)
    have h_4err : 4 * ((r : ℤ) * (2 * (b : ℤ) * L₀ * W₀ * D_group) +
        (r : ℤ) * (4 * C_prev r * ((b : ℤ) + 1) * L₀ * W₀ * D_group)) ≤
        3 * ((r : ℤ) * W₀ * |n_c b - n_c 0|) := by
      calc 4 * ((r : ℤ) * (2 * (b : ℤ) * L₀ * W₀ * D_group) +
            (r : ℤ) * (4 * C_prev r * ((b : ℤ) + 1) * L₀ * W₀ * D_group))
        _ = (r : ℤ) * W₀ * ((8 * (b : ℤ) * L₀ + 16 * C_prev r * ((b : ℤ) + 1) * L₀) * D_group) := by ring
        _ ≤ (r : ℤ) * W₀ * |n_c b - n_c 0| :=
            mul_le_mul_of_nonneg_left hdist_far (by positivity)
        _ ≤ 3 * ((r : ℤ) * W₀ * |n_c b - n_c 0|) := by
            have : 0 ≤ (r : ℤ) * W₀ * |n_c b - n_c 0| := by positivity
            linarith
    have h_r1 : (1 : ℤ) ≤ (r : ℤ) := by omega
    have h_W_le : W₀ * |n_c b - n_c 0| ≤ (r : ℤ) * W₀ * |n_c b - n_c 0| := by
      calc W₀ * |n_c b - n_c 0| = 1 * (W₀ * |n_c b - n_c 0|) := by ring
        _ ≤ (r : ℤ) * (W₀ * |n_c b - n_c 0|) :=
            mul_le_mul_of_nonneg_right h_r1 (mul_nonneg (by linarith) (abs_nonneg _))
        _ = (r : ℤ) * W₀ * |n_c b - n_c 0| := by ring
    linarith
  refine ⟨?_, h_lower, ?_⟩
  · intro d hd
    rw [moment_biUnion_linear_comb (b + 1) A v c n (n_c 0) d]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hd) with hlt | rfl
    · refine sum_eq_zero fun s hs => ?_
      rw [mem_range] at hs
      rw [moment_of_vanishing_lt (A s) (v s) n (n_c 0) (n_c s) (r - 1) d hlt (hvan_prev s (by omega)), mul_zero]
    · have h_eq : ∀ s ∈ range (b + 1),
          c s * moment (A s) (v s) n (n_c 0) (r - 1) = c s * μ s := by
        intro s hs
        rw [mem_range] at hs
        rw [moment_of_vanishing_eq (A s) (v s) n (n_c 0) (n_c s) (r - 1) (hvan_prev s (by omega)),
          hmom_r_sub s (by omega)]
      rw [sum_congr rfl h_eq, hsum_cμ]
  · intro d hrd hC_pos hmom_d
    rw [moment_biUnion_linear_comb (b + 1) A v c n (n_c 0) d]
    let Δ := |n_c b - n_c 0|
    let S_d := ∑ k ∈ Ico (r - 1) (d + 1), (d.choose k : ℤ) * C_prev k
    have hS_pos : 0 ≤ S_d := sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (hC_pos k hk)
    have hK_ge : 2 * D_group ≤ (8 * (b : ℤ) * L₀ + 16 * C_prev r * ((b : ℤ) + 1) * L₀) * D_group := by
      refine mul_le_mul_of_nonneg_right ?_ hD_group
      have : (1 : ℤ) ≤ (b : ℤ) * L₀ := mul_le_mul (by omega : (1 : ℤ) ≤ b) hL₀ (by omega) (by positivity)
      have : 0 ≤ 16 * C_prev r * ((b : ℤ) + 1) * L₀ := by positivity
      linarith
    have h2D_le_Δ : 2 * D_group ≤ Δ := le_trans hK_ge hdist_far
    have hD_le_Δ : D_sub ≤ Δ := le_trans hD_le h2D_le_Δ
    have hD_group_le_Δ : D_group ≤ Δ := by linarith
    have heach : ∀ s ∈ range (b + 1),
        |c s * moment (A s) (v s) n (n_c 0) d| ≤ L₀ * S_d * (2 * W₀) * Δ * B ^ (d - r) := by
      intro s hs
      rw [mem_range] at hs
      have hμs := hμ s (by omega)
      have hcs := hc s (by omega)
      have h_dist_s : |n_c s - n_c 0| ≤ Δ := by
        rcases lt_or_eq_of_le (by omega : s ≤ b) with hlt | rfl
        · exact le_trans (hdist_small s hlt) hD_group_le_Δ
        · exact le_rfl
      have h_shift := moment_shift_bound_of_vanishing (A s) (v s) n (n_c 0) (n_c s) (μ s) D_sub Δ B
        r d C_prev hr hrd (by linarith) hD_sub hD_le_Δ hdist_B h_dist_s
        (hvan_prev s (by omega)) hC_pos (hmom_d s (by omega))
      rw [abs_mul]
      have h_mom_le : |moment (A s) (v s) n (n_c 0) d| ≤ S_d * (2 * W₀) * Δ * B ^ (d - r) := by
        calc |moment (A s) (v s) n (n_c 0) d|
          _ ≤ S_d * μ s * Δ * B ^ (d - r) := h_shift
          _ ≤ S_d * (2 * W₀) * Δ * B ^ (d - r) := by
              have hB_pos : 0 ≤ B := le_trans (abs_nonneg _) hdist_B
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμs.2 hS_pos) (abs_nonneg _))
                (pow_nonneg hB_pos _)
      calc |c s| * |moment (A s) (v s) n (n_c 0) d|
        _ ≤ L₀ * (S_d * (2 * W₀) * Δ * B ^ (d - r)) :=
            mul_le_mul hcs h_mom_le (abs_nonneg _) (by linarith)
        _ = L₀ * S_d * (2 * W₀) * Δ * B ^ (d - r) := by ring
    have hB_pos : 0 ≤ B := le_trans (abs_nonneg _) hdist_B
    calc |∑ s ∈ range (b + 1), c s * moment (A s) (v s) n (n_c 0) d|
      _ ≤ ∑ s ∈ range (b + 1), |c s * moment (A s) (v s) n (n_c 0) d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ range (b + 1), (L₀ * S_d * (2 * W₀) * Δ * B ^ (d - r)) := sum_le_sum heach
      _ = (2 * ((b : ℤ) + 1) * L₀ * S_d * B ^ (d - r)) * (W₀ * Δ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * ((b : ℤ) + 1) * L₀ * S_d * B ^ (d - r)) * (4 * |moment A_new v_new n (n_c 0) r|) := by
          refine mul_le_mul_of_nonneg_left h_lower ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hS_pos) (pow_nonneg hB_pos _)
      _ = (8 * ((b : ℤ) + 1) * L₀ * S_d) * |moment A_new v_new n (n_c 0) r| * B ^ (d - r) := by ring

/-- **Exact Integer Vanishing-Moment Sum Identity**:
If `∀ d < r, moment A v n n₀ d = 0`, then
`∑ i ∈ A, v i * (x * ∑ d ∈ range r, (-1)^d * (d + 1) * n₀ ^ (r - 1 - d) * (n i - n₀) ^ d) = 0`. -/
lemma sum_vanishing_moment_poly {α : Type*} (A : Finset α) (v n : α → ℤ) (n₀ x : ℤ) (r : ℕ)
    (hvan : ∀ d < r, moment A v n n₀ d = 0) :
    ∑ i ∈ A, v i * (x * ∑ d ∈ range r,
      (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d) * (n i - n₀) ^ d) = 0 := by
  have h1 : ∀ i ∈ A, v i * (x * ∑ d ∈ range r,
      (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d) * (n i - n₀) ^ d) =
    ∑ d ∈ range r, (x * (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d)) *
      (v i * (n i - n₀) ^ d) := by
    intro i _
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_eq_zero fun d hd => ?_
  rw [← mul_sum]
  rw [mem_range] at hd
  change (x * (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d)) * moment A v n n₀ d = 0
  rw [hvan d hd, mul_zero]

/-- **Integer Weighted Multiplier Sum Remainder Bound**:
Suppose `∀ d < r, moment A v n n₀ d = 0` and `1 ≤ N ≤ n i` for all `i ∈ A`. Let
`R i = (-1)^r * x * (n i - n₀)^r * (n₀ + r * n i) + n₀^(r + 1) * (m i * (n i)^2 - x)`.
Then `N ^ 2 * |n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i| ≤ ∑ i ∈ A, |v i| * |R i|`. -/
theorem weighted_multiplier_sum_le_sum_abs {α : Type*} (A : Finset α) (v m n : α → ℤ) (n₀ x N : ℤ) (r : ℕ)
    (hN : 1 ≤ N) (hn : ∀ i ∈ A, N ≤ n i)
    (hvan : ∀ d < r, moment A v n n₀ d = 0) :
    let R := fun i => (-1 : ℤ) ^ r * x * (n i - n₀) ^ r * (n₀ + (r : ℤ) * n i) +
      n₀ ^ (r + 1) * (m i * (n i) ^ 2 - x)
    N ^ 2 * |n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i| ≤ ∑ i ∈ A, |v i| * |R i| := by
  intro R
  let P := fun i => x * ∑ d ∈ range r,
    (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (r - 1 - d) * (n i - n₀) ^ d
  have h_id : ∀ i, n₀ ^ (r + 1) * m i * (n i) ^ 2 = P i * (n i) ^ 2 + R i := by
    intro i
    dsimp [P, R]
    have hhom := homogeneous_sq_expansion r n₀ (n i)
    linear_combination x * hhom
  have h_real_id : ∀ i ∈ A,
      (v i : ℝ) * ((n₀ : ℝ) ^ (r + 1) * (m i : ℝ)) =
        ((v i * P i : ℤ) : ℝ) + ((v i * R i : ℤ) : ℝ) / ((n i : ℝ) ^ 2) := by
    intro i hi
    have hni_pos : (0 : ℝ) < (n i : ℝ) := by
      have : (1 : ℤ) ≤ n i := le_trans hN (hn i hi)
      exact_mod_cast (by omega : 0 < n i)
    have hni_sq : (n i : ℝ) ^ 2 ≠ 0 := ne_of_gt (pow_pos hni_pos 2)
    have hid_i : ((n₀ ^ (r + 1) * m i * (n i) ^ 2 : ℤ) : ℝ) = ((P i * (n i) ^ 2 + R i : ℤ) : ℝ) := by
      rw [h_id i]
    push_cast at hid_i ⊢
    rw [add_div' _ _ _ hni_sq, eq_div_iff hni_sq]
    linear_combination (v i : ℝ) * hid_i
  have hsum_P : ∑ i ∈ A, ((v i * P i : ℤ) : ℝ) = 0 := by
    rw [← Int.cast_sum, sum_vanishing_moment_poly A v n n₀ x r hvan, Int.cast_zero]
  have hsum_eq : ((n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i : ℤ) : ℝ) =
      ∑ i ∈ A, ((v i * R i : ℤ) : ℝ) / ((n i : ℝ) ^ 2) := by
    have h1 : ((n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i : ℤ) : ℝ) =
        ∑ i ∈ A, (v i : ℝ) * ((n₀ : ℝ) ^ (r + 1) * (m i : ℝ)) := by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by ring
    rw [h1, sum_congr rfl h_real_id, sum_add_distrib, hsum_P, zero_add]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN_pos 2
  have h_abs_le : |((n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i : ℤ) : ℝ)| ≤
      (∑ i ∈ A, |((v i * R i : ℤ) : ℝ)|) / ((N : ℝ) ^ 2) := by
    rw [hsum_eq, sum_div]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    rw [abs_div]
    have hni_ge : (N : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn i hi
    have hsq_le : (N : ℝ) ^ 2 ≤ |(n i : ℝ) ^ 2| := by
      rw [abs_of_pos (pow_pos (lt_of_lt_of_le hN_pos hni_ge) 2)]
      nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) hN_sq_pos hsq_le
  have h_mul : (N : ℝ) ^ 2 * |((n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i : ℤ) : ℝ)| ≤
      ∑ i ∈ A, |((v i * R i : ℤ) : ℝ)| := by
    rw [mul_comm, ← le_div_iff₀ hN_sq_pos]
    exact h_abs_le
  have h_cast : (((N ^ 2 * |n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i| : ℤ) : ℝ)) ≤
      (((∑ i ∈ A, |v i| * |R i| : ℤ) : ℝ)) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_abs, Int.cast_sum]
    have h_rhs : ∑ i ∈ A, (((|v i| * |R i| : ℤ) : ℝ)) = ∑ i ∈ A, |((v i * R i : ℤ) : ℝ)| := by
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_mul, Int.cast_abs]
    rw [h_rhs]
    exact h_mul
  exact_mod_cast h_cast


/-- **Explicit Integer Upper Bound for Weighted Multiplier Sums**:
If `∀ d < r, moment A v n n₀ d = 0`, `1 ≤ N`, `N ≤ n₀ ≤ 2 * N`, `N ≤ n i ≤ 2 * N`, `|n i - n₀| ≤ B`,
and `|m i * (n i)^2 - x| ≤ h` for all `i ∈ A`, then
`N ^ (r + 2) * |∑ i ∈ A, v i * m i| ≤ (∑ i ∈ A, |v i|) * ((2 * r + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)`. -/
theorem weighted_multiplier_sum_bound {α : Type*} (A : Finset α) (v m n : α → ℤ) (n₀ x h N B : ℤ) (r : ℕ)
    (hN : 1 ≤ N) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hn₀ : N ≤ n₀ ∧ n₀ ≤ 2 * N)
    (hn : ∀ i ∈ A, N ≤ n i ∧ n i ≤ 2 * N)
    (hdist : ∀ i ∈ A, |n i - n₀| ≤ B)
    (hm : ∀ i ∈ A, |m i * (n i) ^ 2 - x| ≤ h)
    (hvan : ∀ d < r, moment A v n n₀ d = 0) :
    N ^ (r + 2) * |∑ i ∈ A, v i * m i| ≤
      (∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h) := by
  let R := fun i => (-1 : ℤ) ^ r * x * (n i - n₀) ^ r * (n₀ + (r : ℤ) * n i) +
    n₀ ^ (r + 1) * (m i * (n i) ^ 2 - x)
  have hbase := weighted_multiplier_sum_le_sum_abs A v m n n₀ x N r hN (fun i hi => (hn i hi).1) hvan
  have hR_bound : ∀ i ∈ A, |R i| ≤ N * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h) := by
    intro i hi
    dsimp [R]
    have h1 : |(-1 : ℤ) ^ r * x * (n i - n₀) ^ r * (n₀ + (r : ℤ) * n i)| ≤
        x * B ^ r * ((2 * (r : ℤ) + 2) * N) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hx, abs_pow]
      have h_pow : |n i - n₀| ^ r ≤ B ^ r := pow_le_pow_left₀ (abs_nonneg _) (hdist i hi) r
      have h_lin_pos : 0 ≤ n₀ + (r : ℤ) * n i := by
        have : 0 ≤ (r : ℤ) * n i := mul_nonneg (Nat.cast_nonneg r) (by linarith [(hn i hi).1])
        linarith [hn₀.1]
      have h_lin : |n₀ + (r : ℤ) * n i| ≤ (2 * (r : ℤ) + 2) * N := by
        rw [abs_of_nonneg h_lin_pos]
        have : (r : ℤ) * n i ≤ (r : ℤ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (hn i hi).2 (Nat.cast_nonneg r)
        linarith [hn₀.2]
      calc x * |n i - n₀| ^ r * |n₀ + (r : ℤ) * n i|
        _ ≤ x * B ^ r * ((2 * (r : ℤ) + 2) * N) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h_pow hx) h_lin (abs_nonneg _)
            (mul_nonneg hx (pow_nonneg hB r))
    have h2 : |n₀ ^ (r + 1) * (m i * (n i) ^ 2 - x)| ≤ (2 * N) ^ (r + 1) * h := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hn₀.1] : 0 ≤ n₀)]
      have h_pow : n₀ ^ (r + 1) ≤ (2 * N) ^ (r + 1) :=
        pow_le_pow_left₀ (by linarith [hn₀.1]) hn₀.2 (r + 1)
      exact mul_le_mul h_pow (hm i hi) (abs_nonneg _) (pow_nonneg (by linarith) (r + 1))
    calc |(-1 : ℤ) ^ r * x * (n i - n₀) ^ r * (n₀ + (r : ℤ) * n i) + n₀ ^ (r + 1) * (m i * (n i) ^ 2 - x)|
      _ ≤ |(-1 : ℤ) ^ r * x * (n i - n₀) ^ r * (n₀ + (r : ℤ) * n i)| +
          |n₀ ^ (r + 1) * (m i * (n i) ^ 2 - x)| := abs_add_le _ _
      _ ≤ x * B ^ r * ((2 * (r : ℤ) + 2) * N) + (2 * N) ^ (r + 1) * h := add_le_add h1 h2
      _ = N * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h) := by
          rw [mul_pow, pow_succ N r]
          ring
  have h_sum_le : ∑ i ∈ A, |v i| * |R i| ≤
      N * ((∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)) := by
    calc ∑ i ∈ A, |v i| * |R i|
      _ ≤ ∑ i ∈ A, |v i| * (N * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR_bound i hi) (abs_nonneg _)
      _ = (∑ i ∈ A, |v i|) * (N * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)) := by
          rw [← sum_mul]
      _ = N * ((∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)) := by
          ring
  have h_lhs_ge : N * (N ^ (r + 2) * |∑ i ∈ A, v i * m i|) ≤
      N ^ 2 * |n₀ ^ (r + 1) * ∑ i ∈ A, v i * m i| := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hn₀.1] : 0 ≤ n₀)]
    have h_pow : N ^ (r + 1) ≤ n₀ ^ (r + 1) :=
      pow_le_pow_left₀ (by linarith) hn₀.1 (r + 1)
    have h_eq : N * (N ^ (r + 2) * |∑ i ∈ A, v i * m i|) =
        N ^ 2 * (N ^ (r + 1) * |∑ i ∈ A, v i * m i|) := by
      rw [pow_succ N (r + 1)]
      ring
    rw [h_eq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_pow (abs_nonneg _)) (sq_nonneg N)
  have h_comb : N * (N ^ (r + 2) * |∑ i ∈ A, v i * m i|) ≤
      N * ((∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h)) :=
    le_trans h_lhs_ge (le_trans hbase h_sum_le)
  exact le_of_mul_le_mul_left h_comb (by omega : 0 < N)


/-- **Higher-Order Moment Expansion Identity**:
If `r ≤ D` and `∀ d < r, moment A v n n₀ d = 0`, then
`∑ i ∈ A, v i * (x * ∑ d ∈ range D, (-1)^d * (d + 1) * n₀ ^ (D - 1 - d) * (n i - n₀) ^ d) =
  x * ∑ d ∈ Ico r D, (-1)^d * (d + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d`. -/
lemma sum_higher_order_moment_poly {α : Type*} (A : Finset α) (v n : α → ℤ) (n₀ x : ℤ) (r D : ℕ)
    (hrD : r ≤ D) (hvan : ∀ d < r, moment A v n n₀ d = 0) :
    ∑ i ∈ A, v i * (x * ∑ d ∈ range D,
      (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * (n i - n₀) ^ d) =
    x * ∑ d ∈ Ico r D, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d := by
  have h1 : ∀ i ∈ A, v i * (x * ∑ d ∈ range D,
      (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * (n i - n₀) ^ d) =
    ∑ d ∈ range D, (x * (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d)) *
      (v i * (n i - n₀) ^ d) := by
    intro i _
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ range D,
      ∑ i ∈ A, (x * (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d)) * (v i * (n i - n₀) ^ d) =
        x * ((-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d) := by
    intro d _
    rw [← mul_sum]
    change (x * (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d)) * moment A v n n₀ d = _
    ring
  rw [sum_congr rfl h2, ← mul_sum]
  rw [← sum_range_add_sum_Ico _ hrD]
  have hzero : ∑ d ∈ range r, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [mem_range] at hd
    rw [hvan d hd, mul_zero]
  rw [hzero, zero_add]

/-- **Higher-Order Integer Weighted Multiplier Sum Remainder Bound**:
Suppose `r ≤ D`, `∀ d < r, moment A v n n₀ d = 0`, and `1 ≤ N ≤ n i` for all `i ∈ A`. Let
`R_D i = (-1)^D * x * (n i - n₀)^D * (n₀ + D * n i) + n₀^(D + 1) * (m i * (n i)^2 - x)`.
Then
`N ^ 2 * |n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - x * ∑ d ∈ Ico r D, (-1)^d * (d + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d| ≤ ∑ i ∈ A, |v i| * |R_D i|`. -/
theorem weighted_multiplier_sum_higher_order_le {α : Type*} (A : Finset α) (v m n : α → ℤ)
    (n₀ x N : ℤ) (r D : ℕ) (hrD : r ≤ D)
    (hN : 1 ≤ N) (hn : ∀ i ∈ A, N ≤ n i)
    (hvan : ∀ d < r, moment A v n n₀ d = 0) :
    let R_D := fun i => (-1 : ℤ) ^ D * x * (n i - n₀) ^ D * (n₀ + (D : ℤ) * n i) +
      n₀ ^ (D + 1) * (m i * (n i) ^ 2 - x)
    N ^ 2 * |n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) -
        x * ∑ d ∈ Ico r D, (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d| ≤
      ∑ i ∈ A, |v i| * |R_D i| := by
  intro R_D
  let P_D := fun i => x * ∑ d ∈ range D,
    (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * (n i - n₀) ^ d
  have h_id : ∀ i, n₀ ^ (D + 1) * m i * (n i) ^ 2 = P_D i * (n i) ^ 2 + R_D i := by
    intro i
    dsimp [P_D, R_D]
    have hhom := homogeneous_sq_expansion D n₀ (n i)
    linear_combination x * hhom
  have h_real_id : ∀ i ∈ A,
      (v i : ℝ) * ((n₀ : ℝ) ^ (D + 1) * (m i : ℝ)) - ((v i * P_D i : ℤ) : ℝ) =
        ((v i * R_D i : ℤ) : ℝ) / ((n i : ℝ) ^ 2) := by
    intro i hi
    have hni_pos : (0 : ℝ) < (n i : ℝ) := by
      have : (1 : ℤ) ≤ n i := le_trans hN (hn i hi)
      exact_mod_cast (by omega : 0 < n i)
    have hni_sq : (n i : ℝ) ^ 2 ≠ 0 := ne_of_gt (pow_pos hni_pos 2)
    have hid_i : ((n₀ ^ (D + 1) * m i * (n i) ^ 2 : ℤ) : ℝ) = ((P_D i * (n i) ^ 2 + R_D i : ℤ) : ℝ) := by
      rw [h_id i]
    push_cast at hid_i ⊢
    rw [eq_div_iff hni_sq]
    linear_combination (v i : ℝ) * hid_i
  let M_sum : ℤ := x * ∑ d ∈ Ico r D,
    (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d
  have hsum_P : ∑ i ∈ A, ((v i * P_D i : ℤ) : ℝ) = (M_sum : ℝ) := by
    rw [← Int.cast_sum, sum_higher_order_moment_poly A v n n₀ x r D hrD hvan]
  have hsum_eq : ((n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - M_sum : ℤ) : ℝ) =
      ∑ i ∈ A, ((v i * R_D i : ℤ) : ℝ) / ((n i : ℝ) ^ 2) := by
    have h1 : ((n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - M_sum : ℤ) : ℝ) =
        (∑ i ∈ A, (v i : ℝ) * ((n₀ : ℝ) ^ (D + 1) * (m i : ℝ))) - ∑ i ∈ A, ((v i * P_D i : ℤ) : ℝ) := by
      rw [hsum_P]
      push_cast
      rw [mul_sum]
      refine congrArg (fun z => z - (M_sum : ℝ)) (sum_congr rfl fun i _ => by ring)
    rw [h1, ← sum_sub_distrib, sum_congr rfl h_real_id]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN_pos 2
  have h_abs_le : |((n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - M_sum : ℤ) : ℝ)| ≤
      (∑ i ∈ A, |((v i * R_D i : ℤ) : ℝ)|) / ((N : ℝ) ^ 2) := by
    rw [hsum_eq, sum_div]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    rw [abs_div]
    have hni_ge : (N : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn i hi
    have hsq_le : (N : ℝ) ^ 2 ≤ |(n i : ℝ) ^ 2| := by
      rw [abs_of_pos (pow_pos (lt_of_lt_of_le hN_pos hni_ge) 2)]
      nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) hN_sq_pos hsq_le
  have h_mul : (N : ℝ) ^ 2 * |((n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - M_sum : ℤ) : ℝ)| ≤
      ∑ i ∈ A, |((v i * R_D i : ℤ) : ℝ)| := by
    rw [mul_comm, ← le_div_iff₀ hN_sq_pos]
    exact h_abs_le
  have h_cast : (((N ^ 2 * |n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) - M_sum| : ℤ) : ℝ)) ≤
      (((∑ i ∈ A, |v i| * |R_D i| : ℤ) : ℝ)) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_abs, Int.cast_sum]
    have h_rhs : ∑ i ∈ A, (((|v i| * |R_D i| : ℤ) : ℝ)) = ∑ i ∈ A, |((v i * R_D i : ℤ) : ℝ)| := by
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_mul, Int.cast_abs]
    rw [h_rhs]
    exact h_mul
  exact_mod_cast h_cast


/-- **Higher-Order Obstruction to Vanishing Multiplier Sums**:
If `∑ i ∈ A, v i * m i = 0`, `∀ d < r, moment A v n n₀ d = 0`, and for all `d ∈ Ico (r + 1) D`,
`|moment A v n n₀ d| ≤ C_mom d * |moment A v n n₀ r| * B ^ (d - r)` (with `0 ≤ C_mom d` and `B ≤ N`), then:
`N ^ (D - r) * ((r : ℤ) + 1) * x * |moment A v n n₀ r| ≤
  (∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * x * |moment A v n n₀ r| +
  (∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)`. -/
theorem vanishing_multiplier_sum_moment_bound {α : Type*} (A : Finset α) (v m n : α → ℤ)
    (n₀ x h N B : ℤ) (r D : ℕ) (C_mom : ℕ → ℤ)
    (hrD : r < D) (hN : 1 ≤ N) (hx : 0 ≤ x) (hB : 0 ≤ B) (hBN : B ≤ N)
    (hn₀ : N ≤ n₀ ∧ n₀ ≤ 2 * N)
    (hn : ∀ i ∈ A, N ≤ n i ∧ n i ≤ 2 * N)
    (hdist : ∀ i ∈ A, |n i - n₀| ≤ B)
    (hm : ∀ i ∈ A, |m i * (n i) ^ 2 - x| ≤ h)
    (hvan : ∀ d < r, moment A v n n₀ d = 0)
    (hC_nonneg : ∀ d ∈ Ico (r + 1) D, 0 ≤ C_mom d)
    (hmom_le : ∀ d ∈ Ico (r + 1) D,
      |moment A v n n₀ d| ≤ C_mom d * |moment A v n n₀ r| * B ^ (d - r))
    (hzero_sum : ∑ i ∈ A, v i * m i = 0) :
    let μ_r := |moment A v n n₀ r|
    N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r ≤
      (∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) *
        N ^ (D - 1 - r) * B * x * μ_r +
      (∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h) := by
  intro μ_r
  have hrD_le : r ≤ D := Nat.le_of_lt hrD
  have hbase := weighted_multiplier_sum_higher_order_le A v m n n₀ x N r D hrD_le hN
    (fun i hi => (hn i hi).1) hvan
  let R_D := fun i => (-1 : ℤ) ^ D * x * (n i - n₀) ^ D * (n₀ + (D : ℤ) * n i) +
    n₀ ^ (D + 1) * (m i * (n i) ^ 2 - x)
  have hR_bound : ∀ i ∈ A, |R_D i| ≤ N * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h) := by
    intro i hi
    dsimp [R_D]
    have h1 : |(-1 : ℤ) ^ D * x * (n i - n₀) ^ D * (n₀ + (D : ℤ) * n i)| ≤
        x * B ^ D * ((2 * (D : ℤ) + 2) * N) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hx, abs_pow]
      have h_pow : |n i - n₀| ^ D ≤ B ^ D := pow_le_pow_left₀ (abs_nonneg _) (hdist i hi) D
      have h_lin_pos : 0 ≤ n₀ + (D : ℤ) * n i := by
        have : 0 ≤ (D : ℤ) * n i := mul_nonneg (Nat.cast_nonneg D) (by linarith [(hn i hi).1])
        linarith [hn₀.1]
      have h_lin : |n₀ + (D : ℤ) * n i| ≤ (2 * (D : ℤ) + 2) * N := by
        rw [abs_of_nonneg h_lin_pos]
        have : (D : ℤ) * n i ≤ (D : ℤ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (hn i hi).2 (Nat.cast_nonneg D)
        linarith [hn₀.2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_pow hx) h_lin (abs_nonneg _)
        (mul_nonneg hx (pow_nonneg hB D))
    have h2 : |n₀ ^ (D + 1) * (m i * (n i) ^ 2 - x)| ≤ (2 * N) ^ (D + 1) * h := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [hn₀.1] : 0 ≤ n₀)]
      have h_pow : n₀ ^ (D + 1) ≤ (2 * N) ^ (D + 1) :=
        pow_le_pow_left₀ (by linarith [hn₀.1]) hn₀.2 (D + 1)
      exact mul_le_mul h_pow (hm i hi) (abs_nonneg _) (pow_nonneg (by linarith) (D + 1))
    calc |(-1 : ℤ) ^ D * x * (n i - n₀) ^ D * (n₀ + (D : ℤ) * n i) + n₀ ^ (D + 1) * (m i * (n i) ^ 2 - x)|
      _ ≤ |(-1 : ℤ) ^ D * x * (n i - n₀) ^ D * (n₀ + (D : ℤ) * n i)| +
          |n₀ ^ (D + 1) * (m i * (n i) ^ 2 - x)| := abs_add_le _ _
      _ ≤ x * B ^ D * ((2 * (D : ℤ) + 2) * N) + (2 * N) ^ (D + 1) * h := add_le_add h1 h2
      _ = N * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h) := by
          rw [mul_pow, pow_succ N D]
          ring
  have h_sum_R : ∑ i ∈ A, |v i| * |R_D i| ≤
      N * ((∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) := by
    calc ∑ i ∈ A, |v i| * |R_D i|
      _ ≤ ∑ i ∈ A, |v i| * (N * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR_bound i hi) (abs_nonneg _)
      _ = (∑ i ∈ A, |v i|) * (N * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) := by
          rw [← sum_mul]
      _ = N * ((∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) := by
          ring
  let T := fun d : ℕ => (-1 : ℤ) ^ d * ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * moment A v n n₀ d
  have hIco_split : ∑ d ∈ Ico r D, T d = T r + ∑ d ∈ Ico (r + 1) D, T d :=
    sum_eq_sum_Ico_succ_bot hrD T
  have h_abs_T_r : |x * T r| = ((r : ℤ) + 1) * n₀ ^ (D - 1 - r) * x * μ_r := by
    dsimp [T, μ_r]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_neg_one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) + 1),
      abs_pow, abs_of_nonneg (by linarith [hn₀.1] : 0 ≤ n₀)]
    ring
  have h_tri : |x * T r| ≤ |0 - x * ∑ d ∈ Ico r D, T d| + |x * ∑ d ∈ Ico (r + 1) D, T d| := by
    rw [zero_sub, abs_neg, hIco_split, mul_add]
    have h1 := abs_add_le (x * T r + x * ∑ d ∈ Ico (r + 1) D, T d) (-(x * ∑ d ∈ Ico (r + 1) D, T d))
    rw [add_neg_cancel_right, abs_neg] at h1
    exact h1
  have h_int_each : ∀ d ∈ Ico (r + 1) D,
      N ^ 2 * |T d| ≤ N * ((((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * μ_r) := by
    intro d hd
    rw [mem_Ico] at hd
    dsimp [T]
    rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ) + 1),
      abs_pow, abs_of_nonneg (by linarith [hn₀.1] : 0 ≤ n₀)]
    have hn₀_pow : n₀ ^ (D - 1 - d) ≤ (2 * N) ^ (D - 1 - d) :=
      pow_le_pow_left₀ (by linarith [hn₀.1]) hn₀.2 (D - 1 - d)
    have hB_pow : B ^ (d - r) ≤ B * N ^ (d - 1 - r) := by
      have hsub : d - r = 1 + (d - 1 - r) := by omega
      rw [hsub, pow_add, pow_one]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBN (d - 1 - r)) hB
    have hmom_d : |moment A v n n₀ d| ≤ C_mom d * μ_r * (B * N ^ (d - 1 - r)) :=
      le_trans (hmom_le d (mem_Ico.2 hd))
        (mul_le_mul_of_nonneg_left hB_pow (mul_nonneg (hC_nonneg d (mem_Ico.2 hd)) (abs_nonneg _)))
    have hprod : ((d : ℤ) + 1) * n₀ ^ (D - 1 - d) * |moment A v n n₀ d| ≤
        ((d : ℤ) + 1) * (2 * N) ^ (D - 1 - d) * (C_mom d * μ_r * (B * N ^ (d - 1 - r))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hn₀_pow (by positivity)) hmom_d (abs_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    have h_N_combine : N ^ 2 * (((d : ℤ) + 1) * (2 * N) ^ (D - 1 - d) * (C_mom d * μ_r * (B * N ^ (d - 1 - r)))) =
        N * ((((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * μ_r) := by
      rw [mul_pow]
      have h_exp : N ^ 2 * (N ^ (D - 1 - d) * N ^ (d - 1 - r)) = N * N ^ (D - 1 - r) := by
        rw [← pow_add, ← pow_add, ← pow_succ']
        congr 1
        omega
      linear_combination (((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d * B * μ_r) * h_exp
    rw [← h_N_combine]
    exact mul_le_mul_of_nonneg_left hprod (sq_nonneg N)
  have h_int_sum : N ^ 2 * |x * ∑ d ∈ Ico (r + 1) D, T d| ≤
      N * ((∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * x * μ_r) := by
    rw [abs_mul, abs_of_nonneg hx]
    calc N ^ 2 * (x * |∑ d ∈ Ico (r + 1) D, T d|)
      _ = x * (N ^ 2 * |∑ d ∈ Ico (r + 1) D, T d|) := by ring
      _ ≤ x * (N ^ 2 * ∑ d ∈ Ico (r + 1) D, |T d|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg N)) hx
      _ = x * ∑ d ∈ Ico (r + 1) D, N ^ 2 * |T d| := by rw [mul_sum]
      _ ≤ x * ∑ d ∈ Ico (r + 1) D, N * ((((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * μ_r) :=
          mul_le_mul_of_nonneg_left (sum_le_sum h_int_each) hx
      _ = N * ((∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) * N ^ (D - 1 - r) * B * x * μ_r) := by
          rw [← mul_sum, ← sum_mul, ← sum_mul, ← sum_mul]
          ring
  have h_lhs_ge : N * (N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r) ≤ N ^ 2 * |x * T r| := by
    rw [h_abs_T_r]
    have h_pow : N ^ (D - 1 - r) ≤ n₀ ^ (D - 1 - r) :=
      pow_le_pow_left₀ (by linarith) hn₀.1 (D - 1 - r)
    have h_eq : N * (N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r) =
        N ^ 2 * (((r : ℤ) + 1) * N ^ (D - 1 - r) * x * μ_r) := by
      have : D - r = (D - 1 - r) + 1 := by omega
      rw [this, pow_succ N (D - 1 - r)]
      ring
    rw [h_eq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg N)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_pow (by positivity)) hx) (abs_nonneg _)
  have hbase_zero : N ^ 2 * |0 - x * ∑ d ∈ Ico r D, T d| ≤ ∑ i ∈ A, |v i| * |R_D i| := by
    have h0 : n₀ ^ (D + 1) * (∑ i ∈ A, v i * m i) = 0 := by rw [hzero_sum, mul_zero]
    rw [← h0]
    exact hbase
  have h_comb : N * (N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r) ≤
      N * ((∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) *
        N ^ (D - 1 - r) * B * x * μ_r +
      (∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) := by
    calc N * (N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r)
      _ ≤ N ^ 2 * |x * T r| := h_lhs_ge
      _ ≤ N ^ 2 * (|0 - x * ∑ d ∈ Ico r D, T d| + |x * ∑ d ∈ Ico (r + 1) D, T d|) :=
          mul_le_mul_of_nonneg_left h_tri (sq_nonneg N)
      _ = N ^ 2 * |0 - x * ∑ d ∈ Ico r D, T d| + N ^ 2 * |x * ∑ d ∈ Ico (r + 1) D, T d| := by ring
      _ ≤ N * ((∑ i ∈ A, |v i|) * ((2 * (D : ℤ) + 2) * x * B ^ D + 2 ^ (D + 1) * N ^ D * h)) +
          N * ((∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) *
            N ^ (D - 1 - r) * B * x * μ_r) :=
          add_le_add (le_trans hbase_zero h_sum_R) h_int_sum
      _ = _ := by ring
  exact le_of_mul_le_mul_left h_comb (by omega : 0 < N)


/-- **Direct `D = r + 1` Specialization of `vanishing_multiplier_sum_moment_bound` (No `C_mom` Needed!)**:
When `D = r + 1`, the interval `Ico (r + 1) (r + 1)` is empty, so if `∑ i ∈ A, v i * m i = 0` and
`∀ d < r, moment A v n n₀ d = 0`, then without any higher-moment hypotheses:
`N * ((r : ℤ) + 1) * x * |moment A v n n₀ r| ≤
  (∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 4) * x * B ^ (r + 1) + 2 ^ (r + 2) * N ^ (r + 1) * h)`. -/
theorem vanishing_multiplier_sum_succ_bound {α : Type*} (A : Finset α) (v m n : α → ℤ)
    (n₀ x h N B : ℤ) (r : ℕ)
    (hN : 1 ≤ N) (hx : 0 ≤ x) (hB : 0 ≤ B) (hBN : B ≤ N)
    (hn₀ : N ≤ n₀ ∧ n₀ ≤ 2 * N)
    (hn : ∀ i ∈ A, N ≤ n i ∧ n i ≤ 2 * N)
    (hdist : ∀ i ∈ A, |n i - n₀| ≤ B)
    (hm : ∀ i ∈ A, |m i * (n i) ^ 2 - x| ≤ h)
    (hvan : ∀ d < r, moment A v n n₀ d = 0)
    (hzero_sum : ∑ i ∈ A, v i * m i = 0) :
    N * ((r : ℤ) + 1) * x * |moment A v n n₀ r| ≤
      (∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 4) * x * B ^ (r + 1) + 2 ^ (r + 2) * N ^ (r + 1) * h) := by
  have h := vanishing_multiplier_sum_moment_bound A v m n n₀ x h N B r (r + 1) (fun _ => 0)
    (Nat.lt_succ_self r) hN hx hB hBN hn₀ hn hdist hm hvan
    (fun _ _ => le_rfl) (fun d hd => by simp at hd) hzero_sum
  dsimp only at h
  simp only [Nat.add_sub_cancel_left, pow_one, Ico_self, sum_empty, zero_mul, zero_add] at h
  have hcast : (2 * ((r + 1 : ℕ) : ℤ) + 2) = 2 * (r : ℤ) + 4 := by push_cast; ring
  rw [hcast] at h
  exact h


/-- **Unconditional Step `r = 1` Two-Point Gap Lower Bound**:
For any two points `i₀, i₁` with `N ≤ n i₀`, `n i₀ + 3 ≤ n i₁ ≤ 2 * N`, `h ≤ 5 * N`,
`1 ≤ m i₀`, `1 ≤ m i₁`, and `x < m i * (n i)^2 ≤ x + h`, we have `m i₁ ≠ m i₀` and
`N ^ 3 ≤ 8 * x * (n i₁ - n i₀) + 8 * N * h`. -/
theorem two_point_gap_lower_bound {α : Type*} [DecidableEq α] (m n : α → ℤ) (i₀ i₁ : α)
    (x h N : ℤ) (hN : 1 ≤ N) (hx : 0 ≤ x) (hh : h ≤ 5 * N)
    (hn₀ : N ≤ n i₀) (hgap : n i₀ + 3 ≤ n i₁) (hn₁ : n i₁ ≤ 2 * N)
    (hm₀_pos : 1 ≤ m i₀) (hm₁_pos : 1 ≤ m i₁)
    (hm₀ : x < m i₀ * (n i₀) ^ 2 ∧ m i₀ * (n i₀) ^ 2 ≤ x + h)
    (hm₁ : x < m i₁ * (n i₁) ^ 2 ∧ m i₁ * (n i₁) ^ 2 ≤ x + h) :
    m i₁ ≠ m i₀ ∧ N ^ 3 ≤ 8 * x * (n i₁ - n i₀) + 8 * N * h := by
  have hne_i : i₀ ≠ i₁ := by
    intro heq
    rw [heq] at hgap
    linarith
  have hm_ne : m i₁ ≠ m i₀ := by
    intro heq
    have hsq_diff : 6 * N + 9 ≤ (n i₁) ^ 2 - (n i₀) ^ 2 := by
      have : (n i₀ + 3) ^ 2 ≤ (n i₁) ^ 2 := by nlinarith
      nlinarith
    have hprod_diff : 6 * N + 9 ≤ m i₁ * (n i₁) ^ 2 - m i₀ * (n i₀) ^ 2 := by
      rw [heq]
      have : 1 * ((n i₁) ^ 2 - (n i₀) ^ 2) ≤ m i₀ * ((n i₁) ^ 2 - (n i₀) ^ 2) :=
        mul_le_mul_of_nonneg_right hm₀_pos (by linarith)
      linarith
    linarith
  refine ⟨hm_ne, ?_⟩
  let A : Finset α := {i₀, i₁}
  let v : α → ℤ := fun i => if i = i₁ then 1 else -1
  let B : ℤ := n i₁ - n i₀
  have hvan : ∀ d < 1, moment A v n (n i₀) d = 0 := by
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    unfold moment
    rw [sum_pair hne_i]
    dsimp [v]
    rw [if_neg hne_i, if_pos rfl]
    ring
  have hbound := weighted_multiplier_sum_bound A v m n (n i₀) x h N B 1
    hN hx (by linarith) ⟨hn₀, by linarith⟩
    (fun i hi => by
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> constructor <;> linarith)
    (fun i hi => by
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [sub_self, abs_zero]; linarith
      · rw [abs_of_nonneg (by linarith)])
    (fun i hi => by
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith))
    hvan
  have hsum_v : ∑ i ∈ A, |v i| = 2 := by
    dsimp [A, v]
    rw [sum_pair hne_i, if_neg hne_i, if_pos rfl]
    norm_num
  have hsum_vm : 1 ≤ |∑ i ∈ A, v i * m i| := by
    dsimp [A, v]
    rw [sum_pair hne_i, if_neg hne_i, if_pos rfl]
    have : (-1 : ℤ) * m i₀ + 1 * m i₁ = m i₁ - m i₀ := by ring
    rw [this]
    exact Int.one_le_abs (sub_ne_zero.2 hm_ne)
  have hN3 : N ^ 3 ≤ N ^ 3 * |∑ i ∈ A, v i * m i| := by
    calc N ^ 3 = N ^ 3 * 1 := by ring
      _ ≤ N ^ 3 * |∑ i ∈ A, v i * m i| :=
          mul_le_mul_of_nonneg_left hsum_vm (by positivity)
  rw [hsum_v] at hbound
  dsimp [B] at hbound
  simp only [pow_one] at hbound
  linarith

end Erdos208
