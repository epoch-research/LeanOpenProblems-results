import Submission.E66MediumCaps
import Submission.E66MediumDegree

/-! # Absorbing the actual medium costs

At round `r` charge a joint finite budget for the candidate bound, two tag factors,
monitor loss and the number of epochs of a single round. The number of *all* old
epochs up to this dyad still carries the additional `log₂ k + 1` factor from `first`.
-/
noncomputable section
open E66Near E66NearCaps Finset Real Filter Asymptotics
open scoped Topology
namespace E66Medium

/-- Does not include any exponential saving. -/
def budget (k M B E : ℕ) (J : ℝ) : ℝ :=
  (4*(M:ℝ)*B + 32*(M:ℝ)^2*B*(max 1 J)*E)*((k:ℝ)+3)

lemma bounds_le_budget (k M B E : ℕ) (J : ℝ) :
    rowBound k M B ≤ budget k M B E J / √(scale k) ∧ colBound k M B E J ≤ budget k M B E J / √(scale k) := by
  have hs : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hroot : √(scale k) ≤ scale k := (sqrt_le_iff.mpr ⟨hs.trans' zero_le_one, le_self_pow₀ hs (by decide : 2≠0)⟩)
  have hJ : 0 ≤ max (1:ℝ) J := zero_le_one.trans (le_max_left ..)
  have hadd : 0 ≤ 32*(M:ℝ)^2*B*(max 1 J)*E := by positivity
  constructor
  · apply (div_le_div_of_nonneg_left (by positivity) (sqrt_pos_of_pos (scale_pos _)) hroot).trans
    unfold budget
    gcongr; linarith
  · unfold colBound budget
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ 32*(M:ℝ)^2*B*(max 1 J)*E := by gcongr; exact le_max_right ..
         _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Works at *any* exponent `D=o(depth)`, not only at quadratic-log `D`.
In particular the absolute sum of columns, not merely the sum divided by `k`,
eventually beats the requested tolerance. -/
theorem eventually_absorb {F D : ℕ → ℝ} (hF : SubexpBudget F)
    (hD : D =o[atTop] (fun k ↦ (depth k:ℝ))) (K : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k in atTop, F k / √(scale k) ≤ exp (-K*D k) / u := by
  let c := log 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlim : Tendsto (fun k ↦ (depth k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_depth
  filter_upwards [hF (c/2) (by positivity), (hD.const_mul_left K).bound (by positivity : 0 < c/4),
    hlim.eventually_ge_atTop (log u / (c/4))] with k hf hd hl
  have hconst := (div_le_iff₀ (by positivity : 0 < c/4)).mp hl
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (depth k))] at hd
  have hkd := (le_abs_self _).trans hd
  rw [sqrt_scale_eq]
  calc _ ≤ exp ((c/2)*(depth k:ℝ)) / exp (c*(depth k:ℝ)) := div_le_div_of_nonneg_right hf (exp_pos _).le
       _ = exp ((c/2)*(depth k:ℝ)-c*(depth k:ℝ)) := (exp_sub ..).symm
       _ ≤ exp (-K*D k-log u) := exp_le_exp.mpr (by linarith only [hkd,hconst])
       _ = _ := by rw [exp_sub,exp_log hu]

/-- Pointwise bound on the padded old-era menu of `eventually_dyad_of_time`.
Sorting plateaux count as distinct epochs. -/
theorem first_le {N : ℕ → ℕ} {r p : ℕ} (h : ∀ i ≤ r, N i ≤ p) :
    E66Time.first N (r+1) ≤ (r+1)*p := by
  unfold E66Time.first
  exact (sum_le_sum (g := fun _ ↦ p) (fun i hi ↦ h i (by simpa using hi))).trans_eq (by simp)

/-- Finite arithmetic with an actual per-round cost `p`. The small quantity is
`M² * B * J * (p+1)` (dominated by `r+1`), NOT the old-era count alone. -/
theorem cost_bounds {k M B p E L : ℕ} (J : ℝ) (hj : max 1 J ≤ (L:ℝ)+1)
    (hE : E ≤ (k.log2+1)*p)
    (hc : (M+1)^2*(B+1)*(L+1)*(p+1) ≤ k.log2+1) :
    degree M B E ≤ 7*(k.log2+1)^2 ∧ budget k M B E J ≤ 108*((k:ℝ)+1)^3 := by
  let r := k.log2+1
  have h₁ : M*B*(p+1) ≤ r := calc
    _ ≤ (M+1)^2*(B+1)*(L+1)*(p+1) := by
      apply Nat.mul_le_mul_right
      apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2≠0) _)) (Nat.le_succ _)
    _ ≤ _ := hc
  have h₂ : M^2*B*(L+1)*(p+1) ≤ r := le_trans (by gcongr <;> omega) hc
  have hMB : M*B ≤ r := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h₁
  have hMBp : M*B*p ≤ r := (Nat.mul_le_mul_left _ (Nat.le_succ p)).trans h₁
  have hp₂ : M^2*B*(L+1)*p ≤ r := (Nat.mul_le_mul_left _ (Nat.le_succ p)).trans h₂
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  constructor
  · unfold degree; change _ ≤ 7*r^2
    have hprod : M*B*E ≤ r*r := calc
      _ ≤ M*B*(r*p) := Nat.mul_le_mul_left _ hE
      _ = (M*B*p)*r := by ring
      _ ≤ r*r := Nat.mul_le_mul_right r hMBp
    nlinarith only [hprod,hMB, Nat.mul_le_mul_right r hr, hr]
  · have hprod : M^2*B*(L+1)*E ≤ r*r := calc
      _ ≤ M^2*B*(L+1)*(r*p) := Nat.mul_le_mul_left _ hE
      _ = (M^2*B*(L+1)*p)*r := by ring
      _ ≤ r*r := Nat.mul_le_mul_right r hp₂
    have hMB' : (M:ℝ)*B ≤ r := by exact_mod_cast hMB
    have hprod' : (M:ℝ)^2*B*((L:ℝ)+1)*E ≤ (r:ℝ)*(r:ℝ) := by exact_mod_cast hprod
    have hJ : (M:ℝ)^2*B*(max 1 J)*E ≤ (M:ℝ)^2*B*((L:ℝ)+1)*E := by gcongr
    have hrk : (r:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.log2_le_self k)
    have hrk₂ := mul_le_mul hrk hrk (Nat.cast_nonneg _) (show 0 ≤ (k:ℝ)+1 by positivity)
    unfold budget
    calc _ ≤ (4*((k:ℝ)+1)+32*(((k:ℝ)+1)*((k:ℝ)+1)))*((k:ℝ)+3) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith only [hMB'.trans hrk,hJ.trans (hprod'.trans hrk₂)]
         _ ≤ _ := by nlinarith only [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]

/-- Finite precision costs. These can be arbitrarily large and need not be monotone. -/
structure Costs where
  tags : ℕ → ℕ
  candidates : ℕ → ℕ
  loss : ℕ → ℕ
  epochs : ℕ → ℕ

def peak (f : ℕ → ℕ) (s : ℕ) := (range (s+1)).sup f

lemma le_peak {f : ℕ → ℕ} {i s : ℕ} (h : i ≤ s) : f i ≤ peak f s := le_sup (f := f) (mem_range.mpr (by omega))

lemma peak_mono (f : ℕ → ℕ) : Monotone (peak f) := fun _ _ h ↦ sup_mono (range_mono (Nat.succ_le_succ h))

def Costs.charge (c : Costs) (s : ℕ) : ℕ :=
  (peak c.tags s+1)^2*(peak c.candidates s+1)*(peak c.loss s+1)*(peak c.epochs s+1)

/-- The envelope is chosen *before* the subsequent calendar. A single eventual threshold
controls the whole prefix of precision levels, including a bounded lookahead. -/
theorem exists_cost_clock (c : Costs) (spacing advance : ℕ) :
    ∃ j : E66Slow.Clock spacing, ∀ᶠ k : ℕ in atTop, c.charge (j (k.log2+spacing)+advance) ≤ k.log2+1 := by
  obtain ⟨j,hj⟩ := E66Slow.exists_clock c.charge spacing advance
  exact ⟨j,(E66Near.tendsto_log2.eventually hj).mono (fun k hk ↦ (hk _ le_rfl).trans (Nat.le_succ _))⟩

/-- The two asymptotic interfaces used in the tail, and the small natural degree
required by the certificate. No axiom that the *total* degree is slow. -/
structure Slow (m b E : ℕ → ℕ) (loss : ℕ → ℝ) : Prop where
  costs : SubexpBudget (fun k ↦ budget k (m k) (b k) (E k) (loss k))
  degree_o : (fun k ↦ (degree (m k) (b k) (E k):ℝ)) =o[atTop] (fun k ↦ (depth k:ℝ))

lemma Slow.degree_small {m b E : ℕ → ℕ} {loss : ℕ → ℝ} (h : Slow m b E loss) :
    ∀ᶠ k in atTop, degree (m k) (b k) (E k) ≤ k := by
  filter_upwards [h.degree_o.bound (by norm_num : (0:ℝ)<1),eventually_depth_le] with k hk hle
  simpa only [Real.norm_eq_abs,Nat.abs_cast,one_mul,Nat.cast_le] using hk.trans (by simpa using hle : (1:ℝ)*‖(depth k:ℝ)‖ ≤ k)

/-- Sufficient numerical interface even if the per-dyad prices/losses are real. -/
theorem slow_of_costs {m b E L p : ℕ → ℕ} {loss : ℕ → ℝ}
    (hf : ∀ᶠ k in atTop, max 1 (loss k) ≤ (L k:ℝ)+1 ∧ E k ≤ (k.log2+1)*p k ∧
      (m k+1)^2*(b k+1)*(L k+1)*(p k+1) ≤ k.log2+1) : Slow m b E loss := by
  have h := hf.mono fun k hk ↦ cost_bounds _ hk.1 hk.2.1 hk.2.2
  refine ⟨subexp_of_polynomial (h.mono (fun _ hk ↦ hk.2)),IsBigO.trans_isLittleO ?_ quadScale_isLittleO_depth⟩
  apply isBigO_iff.mpr; refine ⟨7, h.mono ?_⟩
  intro k hk
  simp only [quadScale,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((k.log2:ℝ)+1)),Nat.abs_cast]
  exact_mod_cast hk.1

/-- Charge each round's epoch count (not all earlier epochs) to the finite precision
budget. `first` then contributes exactly one extra logarithmic factor. -/
theorem slow_of_clock {c : Costs} {spacing advance : ℕ} {j : E66Slow.Clock spacing} {N : ℕ → ℕ}
    (hj : ∀ᶠ k : ℕ in atTop, c.charge (j (k.log2+spacing)+advance) ≤ k.log2+1)
    (hN : ∀ r, N r ≤ peak c.epochs (j (r+spacing)+advance)) :
    let atLevel := fun k : ℕ ↦ j (k.log2+spacing)+advance
    Slow (fun k ↦ peak c.tags (atLevel k)) (fun k ↦ peak c.candidates (atLevel k))
      (fun k ↦ E66Time.first N (k.log2+1)) (fun k ↦ (peak c.loss (atLevel k) : ℝ)+1) := by
  apply slow_of_costs (p := fun k ↦ peak c.epochs (j (k.log2+spacing)+advance))
    (L := fun k ↦ peak c.loss (j (k.log2+spacing)+advance))
  filter_upwards [hj] with k hk
  refine ⟨max_le (by linarith [Nat.cast_nonneg (α := ℝ) (peak c.loss (j (k.log2+spacing)+advance))]) le_rfl,
    first_le (fun i hi ↦ (hN i).trans (peak_mono _ (Nat.add_le_add_right (j.mono (Nat.add_le_add_right hi spacing)) advance))),hk⟩
end E66Medium
