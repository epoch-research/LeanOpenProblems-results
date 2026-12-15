import Submission.LocDef
import Submission.PrEst

/-!
# Parameters for pairing

At `T = exp (log (log x) / 100)` one has `log x = T^100` and
`J x = exp (T^50)`. In particular we can afford `exp (T^15)` certificates
for *each* of `T^k` different lengths, for any fixed `k`. The choice
`k = c * b` below is made before sending `x` to infinity.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc.PairAux
open Real Finset Filter

def scale (x : ℝ) : ℝ := exp (log (log x) / 100)

lemma tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const
    (show (0:ℝ) < 100 by norm_num))

/-- The loss of a factor 1000 in the definition of `pairs` is harmless:
`T` eventually dominates the logarithm of every prime scale up to `T^k`. -/
private lemma density_large (k : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ P : ℝ, T ≤ P → P ≤ T^k → P/T ≤ ((block P).card:ℝ)/1000 := by
  obtain ⟨P₀, hblocks⟩ := eventually_atTop.mp blocks
  have hk : 0 < 2000 * ((k:ℝ) + 1) := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop P₀,
    isLittleO_log_id_atTop.bound (one_div_pos.mpr hk)] with T hT h₀ hlog
  have hT0 := zero_lt_one.trans hT
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hT.le),
    abs_of_nonneg hT0.le, one_div, inv_mul_eq_div] at hlog
  intro P hTP hPk
  have hP := hT0.trans_le hTP
  have h := log_le_log hP hPk
  rw [log_pow] at h
  have h' : 2000 * log P ≤ T := by
    linarith only [h, (le_div_iff₀' hk).mp hlog, log_nonneg hT.le]
  apply (div_le_iff₀ hT0).mpr
  linarith only [hP, (hblocks P (h₀.trans hTP)).1,
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (block P).card)]

private lemma budget {T : ℝ} {k : ℕ} (hT : 1000 ≤ T) (hk : (k:ℝ) ≤ T) :
    T^k * exp (T^15) ≤ exp (T^50) := by
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_exp]
  have h : (k:ℝ) * log T ≤ T^2 := by
    rw [sq]
    exact mul_le_mul hk (by linarith only [log_le_sub_one_of_pos hT0]) (log_nonneg hT1) hT0.le
  calc
    _ ≤ T^15 + T^15 := by
      linarith only [h.trans (pow_le_pow_right₀ hT1 (by decide : 2 ≤ 15))]
    _ = T^15 * 2 := by ring
    _ ≤ T^15 * T := mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity)
    _ = T^16 := (pow_succ T 15).symm
    _ ≤ T^50 := pow_le_pow_right₀ hT1 (by decide)

/-- Uniform estimates independent of the three blocks. -/
structure Growth (x T : ℝ) (k : ℕ) : Prop where
  hx : 0 < x
  hL : 1 ≤ log (log x)
  hT : 1000 ≤ T
  hlogT : log T = log (log x) / 100
  hlogx : log x = T^100
  hJ : 10 ≤ J x
  hX : J x ^ 100 ≤ x
  hbudget : T^k * exp (T^15) ≤ J x
  density : ∀ P : ℝ, T ≤ P → P ≤ T^k → P/T ≤ ((block P).card:ℝ)/1000

lemma growth (k : ℕ) : ∀ᶠ x : ℝ in atTop, Growth x (scale x) k := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    tendsto_scale.eventually (eventually_ge_atTop 1000),
    tendsto_scale.eventually (eventually_ge_atTop (k:ℝ)),
    tendsto_scale.eventually (density_large k)] with x hx hL hT hk hd
  let T := scale x
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hlogx : log x = T^100 := by
    dsimp only [T, scale]
    rw [← exp_nat_mul, show ((100:ℕ):ℝ) * (log (log x) / 100) = log (log x) by
      push_cast; ring, exp_log (log_pos hx)]
  have hsq : T^100 = (T^50)^2 := pow_mul T 50 2
  have hJ : J x = exp (T^50) := by
    rw [J, hlogx, hsq, Real.sqrt_sq (by positivity)]
  have h50 : T ≤ T^50 := le_self_pow₀ hT1 (by decide)
  have hx0 := zero_lt_one.trans hx
  refine ⟨hx0, hL, hT, log_exp _, hlogx, ?_, ?_, ?_, hd⟩
  · rw [hJ]
    linarith only [hT, h50, add_one_le_exp (T^50)]
  · rw [hJ, ← exp_nat_mul]
    apply (log_le_log_iff (exp_pos _) hx0).mp
    rw [log_exp, hlogx, hsq, sq]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hT, h50]) (by positivity)
  · rw [hJ]
    exact budget hT hk

/-- Input estimates shared by all the products `r*s` for a given regime.
The last three estimates leave room to round `x/(r*s)` up by at most two. -/
structure Ready (x R S P T : ℝ) (a₀ k b : ℕ) : Prop extends Growth x T k where
  win : Window x R S P
  hP4 : 4 ≤ P
  hTP : T^b ≤ P
  hH : 1 ≤ T^(b/100)
  hHJ : T^(b/100) ≤ J x
  hPH : 1000 * (T^(b/100))^6 * log x ≤ P
  hden : P/T ≤ ((block P).card:ℝ)/1000
  low : 2*P^2 ≤ x/(R*S)/4
  high : 2 * (x/(R*S)) ≤ T^k
  root : ∀ m : ℝ, 0 < m → m ≤ 2 * (x/(R*S)) →
    ∀ p ∈ block P, √(m/p) * T^(a₀+1) ≤ p

/-- In logarithmic coordinates the lower bound on `p` has substantial slack,
since `log p ≥ 0.46 log q` while `m ≤ 2q` and `T^b ≤ q^0.01`. -/
private lemma root_bound {q P T : ℝ} {a₀ b : ℕ} (hT : 1 ≤ T) (hP : 0 < P)
    (hq : 0 < q) (hql : 200 ≤ log q) (hlo : 0.46 * log q ≤ log P)
    (hsmall : 100 * ((b:ℝ) * log T) ≤ log q) (ha : a₀+1 ≤ b) :
    ∀ m : ℝ, 0 < m → m ≤ 2*q → ∀ p ∈ block P, √(m/p) * T^(a₀+1) ≤ p := by
  intro m hm hm' p hp
  have hpP := (mem_pr.mp hp).2.1
  have hp0 := hP.trans hpP
  have hT0 := zero_lt_one.trans_le hT
  have hlogm := log_le_log hm hm'
  rw [log_mul (by norm_num) hq.ne'] at hlogm
  have ha' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (log_nonneg hT)
  apply (log_le_log_iff (by positivity) hp0).mp
  rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity),
    log_div hm.ne' hp0.ne', log_pow]
  linarith only [hql, hlo, log_le_log hP hpP.le, hlogm, ha', hsmall,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma alignment_scale {x T P : ℝ} {b : ℕ} (hT : 1000 ≤ T) (hb : 200 ≤ b)
    (hx : log x = T^100) (hP : (T^b)^8 ≤ P) :
    1000 * (T^(b/100))^6 * log x ≤ P := by
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have ht := hT.trans (le_self_pow₀ hT1 (show b ≠ 0 by omega))
  have hH := pow_le_pow_right₀ hT1 (Nat.div_le_self b 100)
  have hl : log x ≤ T^b := hx.le.trans (pow_le_pow_right₀ hT1 (by omega))
  calc
    _ ≤ T^b * (T^b)^6 * T^b := by
      exact mul_le_mul (mul_le_mul ht (pow_le_pow_left₀ (by positivity) hH 6)
        (by positivity) (by positivity)) hl (by rw [hx]; positivity) (by positivity)
    _ = (T^b)^8 := by ring
    _ ≤ P := hP

/-- Pass from the real logarithmic window in `Regime` to the natural powers
required by compression. Here `b ≤ B ≤ 2*b` will come from `b = ⌊B⌋₊`. -/
lemma prepare {x R S P T B C : ℝ} {a₀ c b : ℕ} (g : Growth x T (c*b))
    (hC : 1 ≤ C) (hc : 1000*C ≤ (c:ℝ)) (hb₀ : 200 ≤ b) (ha : a₀+1 ≤ b)
    (hb : (b:ℝ) ≤ B) (hB : B ≤ 2*(b:ℝ)) (hr : Regime B C x R S P) :
    Ready x R S P T a₀ (c*b) b := by
  obtain ⟨w, hlo, hhi⟩ := hr
  let q := x/(R*S)
  have hS : 0 < S := zero_lt_one.trans w.hS
  have hR : 0 < R := by linarith only [hS, w.hR]
  have hq : 0 < q := div_pos g.hx (mul_pos hR hS)
  have hP := zero_lt_one.trans w.hP
  have hL := zero_lt_one.trans_le g.hL
  have hT1 : 1 ≤ T := by linarith only [g.hT]
  have hT := zero_lt_one.trans_le hT1
  have hb' : (200:ℝ) ≤ b := by exact_mod_cast hb₀
  have hqL : 200 ≤ log q := by
    have h := mul_le_mul (hb'.trans hb) g.hL zero_le_one (by linarith only [hb', hb])
    linarith only [h, hlo]
  have hsmall : 100 * ((b:ℝ) * log T) ≤ log q := by
    rw [g.hlogT]
    linarith only [mul_le_mul_of_nonneg_right hb hL.le, hlo]
  -- `P` is much larger than the lower power needed by compression. This
  -- extra room pays for the powers of `H` and `log x` in alignment.
  have hP8 : (T^b)^8 ≤ P := by
    apply (log_le_log_iff (by positivity) hP).mp
    rw [log_pow, log_pow]
    push_cast
    linarith only [w.hlo, hqL, hsmall]
  have hTP : T^b ≤ P := (le_self_pow₀ (one_le_pow₀ hT1) (by decide : 8 ≠ 0)).trans hP8
  have htP : T ≤ P := (le_self_pow₀ hT1 (by omega : b ≠ 0)).trans hTP
  have hlow : 2*P^2 ≤ q/4 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    apply (log_le_log_iff (by positivity) hq).mp
    rw [log_mul (by positivity) (by norm_num), log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith only [w.hhi, hqL, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  -- The generous choice of `c` absorbs the floor in `b` and the factor 2.
  have hcb : 500 * (C*B) ≤ (c:ℝ) * b := by
    linarith only [mul_le_mul_of_nonneg_left hB (zero_le_one.trans hC),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) b)]
  have hhigh : 2*q ≤ T^(c*b) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) hq.ne', log_pow, Nat.cast_mul, g.hlogT]
    linarith only [mul_le_mul_of_nonneg_right hcb hL.le, hhi, hqL,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hPk : P ≤ T^(c*b) := by
    have hpq : P ≤ q := (log_le_log_iff hP hq).mp (by linarith only [w.hhi, hqL])
    linarith only [hpq, hq, hhigh]
  have hc1 : 1 ≤ c := by
    exact_mod_cast (show (1:ℝ) ≤ c by linarith only [hc, hC])
  have hHJ : T^(b/100) ≤ J x := by
    refine (pow_le_pow_right₀ hT1 ((Nat.div_le_self b 100).trans
      (Nat.le_mul_of_pos_left b hc1))).trans (le_trans ?_ g.hbudget)
    apply le_mul_of_one_le_right (by positivity)
    linarith only [add_one_le_exp (T^15), show 0 ≤ T^15 by positivity]
  exact ⟨g, w, by linarith only [g.hT, htP], hTP, one_le_pow₀ hT1, hHJ,
    alignment_scale g.hT hb₀ g.hlogx hP8, g.density _ htP hPk, hlow, hhigh,
    root_bound hT1 hP hq hqL w.hlo hsmall ha⟩

end E970.Loc.PairAux
