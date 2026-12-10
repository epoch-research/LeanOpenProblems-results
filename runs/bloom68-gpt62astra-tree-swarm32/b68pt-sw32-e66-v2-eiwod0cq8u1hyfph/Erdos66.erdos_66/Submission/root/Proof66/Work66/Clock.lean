import Submission.Proof66.Work66.Model

/-! Logarithmic size bounds for a slowly changing digit window. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Clock
open Filter
open scoped Topology

/-- The logarithmic sizes of successive periods grow by a factor between `1+1/B` and
`1+2/B` once `start` is reached. -/
structure Growth (T : ℕ → ℝ) (B : ℕ → ℕ) (start : ℕ) : Prop where
  positive : ∀ n, 0 ≤ T n
  bpos : ∀ n, 0 < B n
  bmono : Monotone B
  lower : ∀ n ≥ start, (1 + 1 / (B n : ℝ)) * T n ≤ T (n+1)
  upper : ∀ n ≥ start, T (n+1) ≤ (1 + 2 / (B n : ℝ)) * T n

variable {T : ℕ → ℝ} {B : ℕ → ℕ} {start : ℕ}

lemma Growth.mono_from (g : Growth T B start) {j i : ℕ} (hj : start ≤ j) (hi : j ≤ i) :
    T j ≤ T i := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i h ih =>
    have hval : (1:ℝ) ≤ 1 + 1 / (B i:ℝ) := le_add_of_nonneg_right (by positivity)
    exact ih.trans <| (le_mul_of_one_le_left (g.positive i) hval).trans
      (g.lower i (hj.trans h))

/-- Over a window of `d` slots one may use its largest scale parameter for the lower estimate. -/
lemma Growth.lower_iter (g : Growth T B start) {a n : ℕ} (ha : start ≤ a) (h : a ≤ n) :
    (1 + 1 / (B n : ℝ)) ^ (n - a) * T a ≤ T n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hB : (B n : ℝ) ≤ B (n + 1) := by exact_mod_cast g.bmono (Nat.le_succ n)
    have bpos : 0 < (B n : ℝ) := by exact_mod_cast g.bpos n
    have hbase : 1 + 1 / (B (n+1) : ℝ) ≤ 1 + 1 / (B n : ℝ) := by
      gcongr
    have hnon : 0 ≤ 1 + 1 / (B (n+1) : ℝ) := by positivity
    rw [show n + 1 - a = (n-a)+1 by omega, pow_succ]
    calc
      (1+1/(B (n+1):ℝ))^(n-a) * (1+1/(B (n+1):ℝ)) * T a
          = (1+1/(B (n+1):ℝ))*((1+1/(B (n+1):ℝ))^(n-a)*T a) := by ring
      _ ≤ (1+1/(B n:ℝ))*((1+1/(B n:ℝ))^(n-a)*T a) := by
        have ht := g.positive a
        have hpow : (1+1/(B (n+1):ℝ))^(n-a) ≤ (1+1/(B n:ℝ))^(n-a) := pow_le_pow_left₀ hnon hbase _
        exact mul_le_mul hbase (mul_le_mul_of_nonneg_right hpow ht) (mul_nonneg (pow_nonneg hnon _) ht) (by positivity)
      _ ≤ (1+1/(B n:ℝ))*T n := by gcongr
      _ ≤ T (n+1) := g.lower n (ha.trans h)

/-- A useful archive bound that does not require exponential asymptotics. -/
lemma Growth.lower_linear (g : Growth T B start) {a n : ℕ} (ha : start ≤ a) (h : a ≤ n) :
    (1 + (n - a : ℕ) / (B n : ℝ)) * T a ≤ T n := by
  rw [div_eq_mul_inv]
  apply le_trans _ (g.lower_iter ha h)
  apply mul_le_mul_of_nonneg_right _ (g.positive a)
  have hval : (-2:ℝ) ≤ (B n:ℝ)⁻¹ := (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)
  simpa only [one_div] using (one_add_mul_le_pow hval (n-a))

/-- Upper bound uniform in the window size. -/
lemma Growth.upper_iter (g : Growth T B start) {a n : ℕ} (ha : start ≤ a) (h : a ≤ n) :
    T n ≤ 3 ^ (n - a) * T a := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have bpos : (1:ℝ) ≤ B n := by exact_mod_cast g.bpos n
    have hfac : 1 + 2/(B n:ℝ) ≤ 3 := by
      have := (div_le_iff₀ (by positivity : (0:ℝ)<B n)).mpr (show (2:ℝ) ≤ 2*B n by linarith)
      linarith
    calc
      T (n+1) ≤ _ := g.upper n (ha.trans h)
      _ ≤ 3 * T n := mul_le_mul_of_nonneg_right hfac (g.positive n)
      _ ≤ 3 * (3^(n-a)*T a) := by gcongr
      _ = _ := by rw [show n+1-a=(n-a)+1 by omega, pow_succ]; ring

/-- Over any bounded number of adjacent stages, the high quotient has negligible
logarithmic cost: the factor `d*2*3^d` is independent of the clock. -/
lemma Growth.high_cost (g : Growth T B start) {a : ℕ} (ha : start ≤ a) (d : ℕ) :
    T (a + d) - T a ≤ d * 2 * 3 ^ d * T a / (B a : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ba : (0:ℝ) < B a := by exact_mod_cast g.bpos a
    have bad : (0:ℝ) < B (a+d) := by exact_mod_cast g.bpos _
    have hb : (B a:ℝ) ≤ B (a+d) := by exact_mod_cast g.bmono (Nat.le_add_right a d)
    have hs : T (a+d+1) ≤ T (a+d) + 2 * (3^d*T a) / (B a:ℝ) := calc
      T (a+d+1) ≤ _ := g.upper _ (by omega)
      _ = T (a+d) + 2 * T (a+d) / (B (a+d):ℝ) := by ring
      _ ≤ _ := by
        have hT0 := g.positive a
        have hiter : T (a+d) ≤ 3^d*T a := by simpa only [Nat.add_sub_cancel_left] using g.upper_iter ha (Nat.le_add_right a d)
        gcongr
    have hT := g.positive a
    have hd : 0 ≤ (d:ℝ) := by positivity
    have hpow : 0 ≤ (3:ℝ)^d := by positivity
    rw [Nat.add_succ, Nat.cast_succ, pow_succ]
    apply le_trans (b := (d:ℝ) * 2 * 3^d * T a / (B a:ℝ) + 2 * (3^d * T a) / (B a:ℝ))
    · linarith
    · rw [←add_div, div_le_div_iff_of_pos_right ba]
      nlinarith [mul_nonneg hd (mul_nonneg hpow hT)]

end E66.Clock
