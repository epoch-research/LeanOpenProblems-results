import Mathlib

/-!
# Rate budgets for the matched Gram endpoint

Write `B₁ = X^b₁`, `B₂ = X^b₂`. The costs considered here are
`(B₁ B₂)^2 X^(-κg)`, `B₁ X^(-κa)`, `B₁ B₂^(-θ)`, and `X^(-c(b₁))`.
For the two-heavy estimate one may instead pay `B₁² X^(-gain₂(b₂))`.
The inverse gains need not have any uniform positive lower bound as `b₁,b₂ → 0`.
These are scalar lemmas: they do not assume any analytic estimate for the chart.

* `choose_budgets_with_inverse`, `choose_two_heavy`: pick fixed powers in dependency order.
* `Budget.loss_le`, `Budget.heavyLoss_le`: all residuals cost at most `4 X^(-ν)`, `3 X^(-ν)`.
* `Budget.score_pos`: single-scale certificate. `score_uniform`, `heavy_score_uniform`
  in `Budget` work eventually for **all** real means `m ≥ Y^(-ν/8)`.
* `NearFull.eventually_sum_lt` (use `k := 4`), `NearFull.main_equiv`, `choose_positive_score`:
  the subpower-density version along any filter with `Tendsto Y l atTop`. For natural scales
  `Z`, use the real scale `fun t => (Z t : ℝ)` and `tendsto_natCast_atTop_atTop.comp hZ`.
* A fixed additive error without decay needs a separate bound;
  see `NearFull.eventually_sum_add_const_lt`. Coefficients of decaying errors need no such bound.

Verification: Lean 4.33.1, mathlib; `leanchecker` replay. `#print axioms` on every explicit
declaration below reports exactly `[propext, Classical.choice, Quot.sound]`.
-/

namespace E773.RateBudget

open Filter Asymptotics

/-- A common positive residual gain `ν` after paying the two budgets. -/
structure Budget (κg κa θ b₁ b₂ ν : ℝ) : Prop where
  b₁_pos : 0 < b₁
  separated : 10 * b₁ < b₂
  small : 10 * b₂ < κg
  gain_pos : 0 < ν
  gram : 2 * (b₁ + b₂) + ν ≤ κg
  atom₂ : 2 * b₁ + ν ≤ κa
  flat : b₁ + ν ≤ θ * b₂
  parity : ν ≤ b₁

variable {κg κa θ b₁ b₂ ν : ℝ}

lemma Budget.b₁_lt_b₂ (h : Budget κg κa θ b₁ b₂ ν) : b₁ < b₂ := by
  linarith only [h.b₁_pos, h.separated]

lemma Budget.b₂_pos (h : Budget κg κa θ b₁ b₂ ν) : 0 < b₂ := h.b₁_pos.trans h.b₁_lt_b₂

lemma Budget.atom (h : Budget κg κa θ b₁ b₂ ν) : b₁ + ν ≤ κa := by
  linarith only [h.atom₂, h.b₁_pos]

/-- Choose the smaller power *after* fixing `b₂`: thus `κa` may depend on `b₂`. -/
theorem choose_budgets_at (h₂ : 0 < b₂) (hG : 10 * b₂ < κg) (ha : 0 < κa) (ht : 0 < θ) :
    ∃ b₁ ν : ℝ, Budget κg κa θ b₁ b₂ ν := by
  let b₁ := min (b₂ / 20) (min (κa / 4) (θ * b₂ / 4))
  have h₁ : 0 < b₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs : b₁ ≤ b₂ / 20 := min_le_left ..
  have hm : b₁ ≤ min (κa / 4) (θ * b₂ / 4) := min_le_right ..
  have hA := hm.trans (min_le_left ..)
  have hT := hm.trans (min_le_right ..)
  exact ⟨b₁, b₁, h₁, by linarith, hG, h₁, by linarith, by linarith, by linarith, le_rfl⟩

/-- Choose both projection powers without consulting the inverse theorem. -/
theorem choose_budgets (κg κa θ : ℝ) (hg : 0 < κg) (ha : 0 < κa) (ht : 0 < θ) :
    ∃ b₁ b₂ ν : ℝ, Budget κg κa θ b₁ b₂ ν := by
  obtain ⟨b₁, ν, h⟩ := choose_budgets_at (κg := κg) (b₂ := κg / 20) (by positivity) (by linarith) ha ht
  exact ⟨b₁, _, ν, h⟩

/-- An extra positive cap can be imposed *after* `b₁,b₂` have been fixed. -/
theorem Budget.cap (h : Budget κg κa θ b₁ b₂ ν) {c : ℝ} (hc : 0 < c) :
    Budget κg κa θ b₁ b₂ (min ν c) := by
  have hle : min ν c ≤ ν := min_le_left ..
  exact ⟨h.b₁_pos, h.separated, h.small, lt_min h.gain_pos hc, by linarith only [hle, h.gram],
    by linarith only [hle, h.atom₂], by linarith only [hle, h.flat], hle.trans h.parity⟩

/-- For two inverse gains use their minimum for `gain`; e.g. a cap proportional
    to `b₁` may be included the same way. No continuity or monotonicity is needed. -/
theorem choose_budgets_with_inverse (hg : 0 < κg) (ha : 0 < κa) (ht : 0 < θ)
    (gain : ℝ → ℝ) (hi : ∀ b > 0, 0 < gain b) :
    ∃ b₁ b₂ ν : ℝ, Budget κg κa θ b₁ b₂ ν ∧ ν ≤ gain b₁ := by
  obtain ⟨b₁, b₂, ν, h⟩ := choose_budgets κg κa θ hg ha ht
  exact ⟨b₁, b₂, min ν (gain b₁), h.cap (hi b₁ h.b₁_pos), min_le_right ..⟩

/-- For the two calls to the heavy estimate, first fix `b₂`, then use `gain₂ b₂`
to fix `b₁`, and only then evaluate `gain₁ b₁`. The field `atom₂` gives
`2*b₁ + ν ≤ gain₂ b₂`. The two gain functions can of course be the same. -/
theorem choose_two_heavy (hg : 0 < κg) (gain₁ gain₂ : ℝ → ℝ)
    (h₁ : ∀ b > 0, 0 < gain₁ b) (h₂ : ∀ b > 0, 0 < gain₂ b) :
    ∃ b₁ b₂ ν : ℝ, Budget κg (gain₂ b₂) 1 b₁ b₂ ν ∧ ν ≤ gain₁ b₁ := by
  let b₂ := κg / 20
  have hb : 0 < b₂ := by dsimp [b₂]; positivity
  obtain ⟨b₁, ν, h⟩ := choose_budgets_at hb (κg := κg) (by dsimp [b₂]; linarith) (h₂ b₂ hb) one_pos
  exact ⟨b₁, b₂, min ν (gain₁ b₁), h.cap (h₁ b₁ h.b₁_pos), min_le_right ..⟩

/-- Convert the exponent inequalities into the four pointwise error estimates. -/
theorem Budget.rpow_bounds (h : Budget κg κa θ b₁ b₂ ν) {x c : ℝ} (hx : 1 ≤ x) (hi : ν ≤ c) :
    (x ^ b₁ * x ^ b₂) ^ 2 * x ^ (-κg) ≤ x ^ (-ν) ∧
    x ^ b₁ * x ^ (-κa) ≤ x ^ (-ν) ∧
    x ^ b₁ * (x ^ b₂) ^ (-θ) ≤ x ^ (-ν) ∧
    x ^ (-c) ≤ x ^ (-ν) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  refine ⟨?_, ?_, ?_, Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hi)⟩
  · rw [← Real.rpow_add hx', sq, ← Real.rpow_add hx', ← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h.gram])
  · rw [← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h.atom])
  · rw [← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h.flat])

/-- Allows a fixed flatness constant inside the residual power. -/
lemma div_rpow_budget {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (b θ : ℝ) :
    (D / x ^ b) ^ θ = D ^ θ * (x ^ b) ^ (-θ) := by
  rw [Real.div_rpow hD (Real.rpow_nonneg hx _), Real.rpow_neg (Real.rpow_nonneg hx _),
    div_eq_mul_inv]

/-- Combined residual, up to an overall fixed constant (including multiplicities). -/
noncomputable def loss (x κg κa θ b₁ b₂ c : ℝ) : ℝ :=
  (x ^ b₁ * x ^ b₂) ^ 2 * x ^ (-κg) + x ^ b₁ * (x ^ (-κa) + (x ^ b₂) ^ (-θ)) + x ^ (-c)

lemma Budget.loss_le (h : Budget κg κa θ b₁ b₂ ν) {x c : ℝ} (hx : 1 ≤ x) (hi : ν ≤ c) :
    loss x κg κa θ b₁ b₂ c ≤ 4 * x ^ (-ν) := by
  obtain ⟨hg, ha, ht, hc⟩ := h.rpow_bounds hx hi
  unfold loss
  linarith only [hg, ha, ht, hc]

/-- Combined two-heavy residual, with `κa = gain₂ b₂` and `c = gain₁ b₁`. -/
noncomputable def heavyLoss (x κg κa b₁ b₂ c : ℝ) : ℝ :=
  (x ^ b₁ * x ^ b₂) ^ 2 * x ^ (-κg) + (x ^ b₁) ^ 2 * x ^ (-κa) + x ^ (-c)

lemma Budget.heavyLoss_le (h : Budget κg κa θ b₁ b₂ ν) {x c : ℝ} (hx : 1 ≤ x) (hi : ν ≤ c) :
    heavyLoss x κg κa b₁ b₂ c ≤ 3 * x ^ (-ν) := by
  obtain ⟨hg, _, _, hc⟩ := h.rpow_bounds hx hi
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ha : (x ^ b₁) ^ 2 * x ^ (-κa) ≤ x ^ (-ν) := by
    rw [sq, ← Real.rpow_add hx', ← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h.atom₂])
  unfold heavyLoss
  linarith only [hg, ha, hc]

/-- The parity loss `2(d₁+d₂+d₁d₂)` for `dⱼ = D X^(-bⱼ)`. -/
lemma Budget.parity_loss_le (h : Budget κg κa θ b₁ b₂ ν) {x D : ℝ} (hx : 1 ≤ x) (hD : 0 ≤ D) :
    2 * (D * x ^ (-b₁) + D * x ^ (-b₂) + (D * x ^ (-b₁)) * (D * x ^ (-b₂))) ≤
      (4 * D + 2 * D ^ 2) * x ^ (-b₁) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hs := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg h.b₁_lt_b₂.le)) hD
  have hp : D ^ 2 * x ^ (-b₁) * x ^ (-b₂) ≤ D ^ 2 * x ^ (-b₁) :=
    mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr h.b₂_pos.le))
  linarith only [hs, hp]

/-- A finite lower bound for the square of the positive part. -/
theorem truncated_sq_lower {μ E : ℝ} (h : E ≤ μ ^ 2 / 4) :
    μ ^ 4 / 16 ≤ (max (μ ^ 2 / 2 - E) 0) ^ 2 := by
  calc
    μ ^ 4 / 16 = (μ ^ 2 / 4) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((show μ ^ 2 / 4 ≤ μ ^ 2 / 2 - E by linarith).trans
      (le_max_left _ _)) _

/-- Single-scale threshold. `C` bounds the fixed constants in the residuals;
`D` bounds the parity error, and `d` is the positive main-term coefficient. -/
theorem Budget.score_pos (h : Budget κg κa θ b₁ b₂ ν) {x c μ C D d : ℝ}
    (hx : 1 ≤ x) (hi : ν ≤ c) (hC : 0 ≤ C) (hd : 0 < d)
    (hpar : D * x ^ (-b₁) ≤ μ ^ 2 / 4) (herr : 4 * C * x ^ (-ν) < d * μ ^ 4 / 16) :
    0 < d * (max (μ ^ 2 / 2 - D * x ^ (-b₁)) 0) ^ 2 - C * loss x κg κa θ b₁ b₂ c := by
  linarith only [mul_le_mul_of_nonneg_left (truncated_sq_lower hpar) hd.le,
    mul_le_mul_of_nonneg_left (h.loss_le hx hi) hC, herr]

variable {α β ι : Type*} {l : Filter α} {Y μ : α → ℝ}

/-- Absorb a fixed constant into any strict exponent gap. -/
lemma eventually_const_mul_rpow_lt (hY : Tendsto Y l atTop) (K : ℝ) {a b d : ℝ}
    (hab : a < b) (hd : 0 < d) : ∀ᶠ t in l, K * Y t ^ a < d * Y t ^ b := by
  have hz : Tendsto (fun t => K * Y t ^ (-(b-a))) l (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp hY).const_mul K
  filter_upwards [hY.eventually_gt_atTop 0, hz.eventually_lt_const hd] with t hy ht
  calc
    K * Y t ^ a = (K * Y t ^ (-(b-a))) * Y t ^ b := by
      rw [mul_assoc, ← Real.rpow_add hy, show -(b-a)+b = a by ring]
    _ < _ := mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hy _)

/-- A uniform finite-score threshold: eventually at *every* mean `m ≥ Y^(-ν/8)`,
not just along a nearfull sequence. Apply with `u` the combined error and a
fixed constant `K` obtained after the powers have been chosen. -/
theorem eventually_uniform_score (hY : Tendsto Y l atTop) {u : α → ℝ} {K D b d : ℝ}
    (hν : 0 < ν) (hb : ν ≤ b) (hd : 0 < d) (hu : ∀ᶠ t in l, u t ≤ K * Y t ^ (-ν)) :
    ∀ᶠ t in l, ∀ m : ℝ, Y t ^ (-(ν/8)) ≤ m →
      0 < d * (max (m ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2 - u t := by
  have hs (k : ℕ) {a c : ℝ} (ha : a < -(ν/8) * (k : ℝ)) (hc : 0 < c) (A : ℝ) :
      ∀ᶠ t in l, A * Y t ^ a < c * (Y t ^ (-(ν/8))) ^ k := by
    filter_upwards [eventually_const_mul_rpow_lt hY A ha hc, hY.eventually_gt_atTop 0] with t ht hy
    rwa [← Real.rpow_mul_natCast hy.le]
  filter_upwards [hY.eventually_gt_atTop 0, hu, hs 2 (a := -b) (c := 1/4) (by norm_num; linarith)
    (by norm_num) D, hs 4 (a := -ν) (c := d/16) (by norm_num; linarith) (by positivity) K]
    with t hy he hp hr m hm
  have hm₂ := pow_le_pow_left₀ (Real.rpow_nonneg hy.le _) hm 2
  have hm₄ := pow_le_pow_left₀ (Real.rpow_nonneg hy.le _) hm 4
  have hmain := truncated_sq_lower (show D * Y t ^ (-b) ≤ m ^ 2 / 4 by linarith only [hp, hm₂])
  linarith only [he, hr, mul_le_mul_of_nonneg_left hmain hd.le, mul_le_mul_of_nonneg_left hm₄ hd.le]

/-- Subpower reciprocal density, along any filter, with varying scale `Y`. -/
def NearFull (l : Filter α) (Y μ : α → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ t in l, Y t ^ (-e) ≤ μ t

lemma NearFull.comp (h : NearFull l Y μ) {l' : Filter β} {s : β → α} (hs : Tendsto s l' l) :
    NearFull l' (Y ∘ s) (μ ∘ s) := fun e he => hs.eventually (h e he)

/-- In particular the definition does not change on replacing `Y` by `Y^100`. -/
lemma nearFull_rpow_iff {p : ℝ} (hp : 0 < p) (hY : ∀ᶠ t in l, 0 ≤ Y t) :
    NearFull l (fun t => Y t ^ p) μ ↔ NearFull l Y μ := by
  constructor
  · intro h e he
    filter_upwards [hY, h (e/p) (div_pos he hp)] with t ht hle
    calc
      Y t ^ (-e) = (Y t ^ p) ^ (-(e/p)) := by
        rw [← Real.rpow_mul ht]
        congr 1
        field_simp
      _ ≤ μ t := hle
  · intro h e he
    filter_upwards [hY, h (p*e) (mul_pos hp he)] with t ht hle
    simpa only [← Real.rpow_mul ht, mul_neg] using hle

lemma NearFull.eventually_pos (h : NearFull l Y μ) (hY : Tendsto Y l atTop) :
    ∀ᶠ t in l, 0 < μ t := by
  filter_upwards [hY.eventually_gt_atTop 0, h 1 one_pos] with t ht hμ
  exact (Real.rpow_pos_of_pos ht _).trans_le hμ

/-- No limit, measurability or upper bound of `μ` is required. Split the power
`e` into `k+1` equal pieces: one tends to zero, the other `k` are paid by `μ^k`. -/
theorem NearFull.rpow_neg_isLittleO_pow (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    {e : ℝ} (he : 0 < e) (k : ℕ) :
    (fun t => Y t ^ (-e)) =o[l] (fun t => μ t ^ k) := by
  let a := e / ((k : ℝ) + 1)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have ha : 0 < a := div_pos he hden
  have hae : a * ((k : ℝ) + 1) = e := div_mul_cancel₀ _ hden.ne'
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hY.eventually_gt_atTop 0, h a ha,
    ((tendsto_rpow_neg_atTop ha).comp hY).eventually_lt_const hε] with t hyt hμt ht
  have H : 0 < Y t ^ (-a) := Real.rpow_pos_of_pos hyt _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hyt.le _),
    Real.norm_of_nonneg (pow_nonneg (H.le.trans hμt) k)]
  calc
    Y t ^ (-e) = Y t ^ (-a) * (Y t ^ (-a)) ^ k := by
      rw [← Real.rpow_mul_natCast hyt.le, ← Real.rpow_add hyt, ← hae]
      congr 1
      ring
    _ ≤ ε * μ t ^ k := mul_le_mul ht.le (pow_le_pow_left₀ H.le hμt k) (pow_nonneg H.le k) hε.le

/-- Fixed coefficients of any sign and an arbitrary *fixed finite* set of errors. -/
theorem NearFull.sum_rpow_neg_isLittleO_pow (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (s : Finset ι) (A g : ι → ℝ) (hg : ∀ i ∈ s, 0 < g i) (k : ℕ) :
    (fun t => ∑ i ∈ s, A i * Y t ^ (-g i)) =o[l] (fun t => μ t ^ k) :=
  IsLittleO.fun_sum (A := fun i t => A i * Y t ^ (-g i)) fun i hi =>
    (h.rpow_neg_isLittleO_pow hY (hg i hi) k).const_mul_left (A i)

/-- Strict form for a prescribed positive constant; useful also for independently
obtained little-o estimates. -/
lemma eventually_lt_mul_of_isLittleO {u v : α → ℝ} (hu : u =o[l] v)
    (hv : ∀ᶠ t in l, 0 < v t) {c : ℝ} (hc : 0 < c) : ∀ᶠ t in l, u t < c * v t := by
  filter_upwards [hu.bound (half_pos hc), hv] with t ht hvt
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hvt.le] at ht
  exact ((le_abs_self _).trans ht).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) hvt)

theorem NearFull.eventually_rpow_lt (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (A : ℝ) {g c : ℝ} (hg : 0 < g) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ t in l, A * Y t ^ (-g) < c * μ t ^ k :=
  eventually_lt_mul_of_isLittleO ((h.rpow_neg_isLittleO_pow hY hg k).const_mul_left A)
    ((h.eventually_pos hY).mono fun _ ht => pow_pos ht k) hc

theorem NearFull.eventually_sum_lt (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (s : Finset ι) (A g : ι → ℝ) (hg : ∀ i ∈ s, 0 < g i) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ t in l, (∑ i ∈ s, A i * Y t ^ (-g i)) < c * μ t ^ k :=
  eventually_lt_mul_of_isLittleO (h.sum_rpow_neg_isLittleO_pow hY s A g hg k)
    ((h.eventually_pos hY).mono fun _ ht => pow_pos ht k) hc

/-- A bare additive constant, unlike a coefficient of a decaying power, needs
its own slack: without `hK` even `μ ≡ 1`, `K = 1`, `c = 1/2` is a counterexample. -/
theorem NearFull.eventually_sum_add_const_lt (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (s : Finset ι) (A g : ι → ℝ) (hg : ∀ i ∈ s, 0 < g i) (k : ℕ)
    {K c₀ c : ℝ} (hK : ∀ᶠ t in l, K ≤ c₀ * μ t ^ k) (hc : c₀ < c) :
    ∀ᶠ t in l, (∑ i ∈ s, A i * Y t ^ (-g i)) + K < c * μ t ^ k := by
  filter_upwards [h.eventually_sum_lt hY s A g hg (sub_pos.mpr hc) k, hK] with t ht hKt
  linarith only [ht, hKt]

/-- In particular the *untruncated* lower bound is eventually strictly positive. -/
theorem NearFull.eventually_main (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in l, 0 < μ t ^ 2 / 2 - D * Y t ^ (-b) ∧
      0 < (max (μ t ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2 ∧
      μ t ^ 4 / 16 ≤ (max (μ t ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2 := by
  filter_upwards [h.eventually_rpow_lt hY D hb (c := 1/4) (by norm_num) 2] with t ht
  have hp : 0 < μ t ^ 2 / 2 - D * Y t ^ (-b) := by linarith only [ht, sq_nonneg (μ t)]
  exact ⟨hp, pow_pos (hp.trans_le (le_max_left ..)) _, truncated_sq_lower (by linarith only [ht])⟩

/-- The exact asymptotic equivalent, not just a lower bound up to constants. -/
theorem NearFull.main_equiv (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (D : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun t => (max (μ t ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2) ~[l] (fun t => μ t ^ 4 / 4) := by
  let M := fun t => μ t ^ 2 / 2
  let E := fun t => D * Y t ^ (-b)
  have herr : E =o[l] M := by
    simpa only [M, E, div_eq_inv_mul] using
      (((h.rpow_neg_isLittleO_pow hY hb 2).const_mul_left D).const_mul_right (c := (2 : ℝ)⁻¹)
        (by norm_num))
  have hleft : (M - E) ^ 2 =ᶠ[l] (fun t => (max (μ t ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2) := by
    filter_upwards [h.eventually_main hY D hb] with t ht
    rw [max_eq_left ht.1.le]; rfl
  have hright : M ^ 2 =ᶠ[l] (fun t => μ t ^ 4 / 4) := Eventually.of_forall fun t => by
    change (μ t ^ 2 / 2) ^ 2 = μ t ^ 4 / 4
    ring
  exact (((IsEquivalent.refl.sub_isLittleO herr).pow 2).congr_left hleft).congr_right hright

/-- Positive truncated-square score against any fixed finite sum of power errors. -/
theorem NearFull.eventually_score_pos_sum (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (D : ℝ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (s : Finset ι) (A g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    ∀ᶠ t in l, 0 < d * (max (μ t ^ 2 / 2 - D * Y t ^ (-b)) 0) ^ 2 -
      ∑ i ∈ s, A i * Y t ^ (-g i) := by
  filter_upwards [h.eventually_main hY D hb, h.eventually_sum_lt hY s A g hg
    (c := d / 16) (by positivity) 4] with t hm he
  linarith only [mul_le_mul_of_nonneg_left hm.2.2 hd.le, he]

/-- Uniform threshold for the original four errors. -/
theorem Budget.score_uniform (B : Budget κg κa θ b₁ b₂ ν) (hY : Tendsto Y l atTop)
    {c C d : ℝ} (hi : ν ≤ c) (hC : 0 ≤ C) (hd : 0 < d) (D : ℝ) :
    ∀ᶠ t in l, ∀ m : ℝ, Y t ^ (-(ν/8)) ≤ m →
      0 < d * (max (m ^ 2 / 2 - D * Y t ^ (-b₁)) 0) ^ 2 - C * loss (Y t) κg κa θ b₁ b₂ c := by
  apply eventually_uniform_score hY (K := 4*C) B.gain_pos B.parity hd
  filter_upwards [hY.eventually_ge_atTop 1] with t ht
  linarith only [mul_le_mul_of_nonneg_left (B.loss_le ht hi) hC]

/-- Uniform threshold for the `B₁²` two-heavy loss. Apply to `choose_two_heavy`
with `κa = gain₂ b₂`, `c = gain₁ b₁`. -/
theorem Budget.heavy_score_uniform (B : Budget κg κa θ b₁ b₂ ν) (hY : Tendsto Y l atTop)
    {c C d : ℝ} (hi : ν ≤ c) (hC : 0 ≤ C) (hd : 0 < d) (D : ℝ) :
    ∀ᶠ t in l, ∀ m : ℝ, Y t ^ (-(ν/8)) ≤ m →
      0 < d * (max (m ^ 2 / 2 - D * Y t ^ (-b₁)) 0) ^ 2 - C * heavyLoss (Y t) κg κa b₁ b₂ c := by
  apply eventually_uniform_score hY (K := 3*C) B.gain_pos B.parity hd
  filter_upwards [hY.eventually_ge_atTop 1] with t ht
  linarith only [mul_le_mul_of_nonneg_left (B.heavyLoss_le ht hi) hC]

/-- For use with error constants obtained only *after* the powers have been fixed. -/
theorem Budget.eventually_score_pos (B : Budget κg κa θ b₁ b₂ ν) (h : NearFull l Y μ)
    (hY : Tendsto Y l atTop) {c C d : ℝ} (hi : ν ≤ c) (hC : 0 ≤ C) (hd : 0 < d) (D : ℝ) :
    ∀ᶠ t in l, 0 < d * (max (μ t ^ 2 / 2 - D * Y t ^ (-b₁)) 0) ^ 2 -
      C * loss (Y t) κg κa θ b₁ b₂ c := by
  filter_upwards [B.score_uniform hY hi hC hd D, h (ν/8) (div_pos B.gain_pos (by norm_num))]
    with t ht hm
  exact ht _ hm

/-- Ready-to-use endpoint: one simultaneous choice of powers for the whole filter. -/
theorem choose_positive_score (h : NearFull l Y μ) (hY : Tendsto Y l atTop)
    (hg : 0 < κg) (ha : 0 < κa) (ht : 0 < θ) (gain : ℝ → ℝ) (hi : ∀ b > 0, 0 < gain b)
    {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (D : ℝ) :
    ∃ b₁ b₂ ν : ℝ, Budget κg κa θ b₁ b₂ ν ∧ ν ≤ gain b₁ ∧
      ∀ᶠ t in l, 0 < d * (max (μ t ^ 2 / 2 - D * Y t ^ (-b₁)) 0) ^ 2 -
        C * loss (Y t) κg κa θ b₁ b₂ (gain b₁) := by
  obtain ⟨b₁, b₂, ν, B, hcap⟩ := choose_budgets_with_inverse hg ha ht gain hi
  exact ⟨b₁, b₂, ν, B, hcap, B.eventually_score_pos h hY hcap hC hd D⟩

end E773.RateBudget
