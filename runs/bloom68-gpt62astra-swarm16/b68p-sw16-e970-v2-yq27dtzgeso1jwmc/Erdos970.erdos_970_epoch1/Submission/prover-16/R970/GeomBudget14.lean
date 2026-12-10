import Submission.R970.Geometry14

/-!
# Numerical budgets for the geometric source lemma

One threshold in the **real** height works for all cells, boxes, densities,
templates, tested modes and prefixes at that height. `eventually_budget_div` even
allows an arbitrary fixed power of `log H` lost from the stretched-exponential
cell size. The fixed powers in this file are exact rational real exponents.
-/

namespace Erdos970.GeomBudget14
open Filter Real
open scoped Classical
noncomputable section

/-- Cutoff for the primitive line height. -/
abbrev cutoff (H : ℝ) : ℝ := H ^ (1 / 10000 : ℝ)
/-- Fraction of tests required for entry into the source dictionary. -/
abbrev beta (rho : ℝ) : ℝ := rho ^ 2 / 8
/-- The actual bound charged by `Geom14.no_source_le` per template. -/
abbrev cap (H Z rho : ℝ) : ℝ :=
  2 * (max (1 + 2 * Z / cutoff H) (2 / rho ^ 2) + 3) / rho ^ 3
/-- One tenth of the available exponent margin `1/10000 - 1/12500`. -/
abbrev share (H : ℝ) : ℝ := H ^ (1 / 500000 : ℝ)

/-- A height certificate, independent of the downstream data. `N` is the
common lower bound on cell cardinalities, not the size of a particular cell. -/
structure Budget (H C N : ℝ) : Prop where
  hH : 1 ≤ H
  hL : 1 ≤ log H
  mass : (2048 / log 2) * (log H) ^ (4*C + 1) ≤ N
  entropy : exp ((log H) ^ (9/10 : ℝ)) ≤ share H
  poly : (log H) ^ C ≤ share H
  constant : 12 ≤ share H

private theorem eventually_mass (C D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, (2048 / log 2) * L ^ (4*C + 1) ≤
      exp (c * L ^ (1/50 : ℝ)) / L ^ D := by
  let a := 4*C + 1 + D
  have h := ((tendsto_exp_mul_div_rpow_atTop (50*a) c hc).comp
    (tendsto_rpow_atTop (show 0 < (1/50 : ℝ) by norm_num))).eventually_ge_atTop (2048 / log 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with L hL hpay
  change 2048 / log 2 ≤ exp (c * L ^ (1/50 : ℝ)) / (L ^ (1/50 : ℝ)) ^ (50*a) at hpay
  rw [← rpow_mul hL.le, show (1/50 : ℝ) * (50*a) = a by ring] at hpay
  apply (le_div_iff₀ (rpow_pos_of_pos hL D)).mpr
  rw [mul_assoc, ← rpow_add hL]
  exact (le_div_iff₀ (rpow_pos_of_pos hL a)).mp hpay

private theorem eventually_entropy :
    ∀ᶠ H : ℝ in atTop, exp ((log H) ^ (9/10 : ℝ)) ≤ share H := by
  have h := ((tendsto_rpow_atTop (show 0 < (1/10 : ℝ) by norm_num)).comp
    tendsto_log_atTop).eventually_ge_atTop 500000
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_gt_atTop 0, h]
    with H hH hL hpay
  change 500000 ≤ (log H) ^ (1/10 : ℝ) at hpay
  have h₁ := mul_le_mul_of_nonneg_left hpay (rpow_nonneg hL.le (9/10))
  rw [← rpow_add hL, show (9/10 : ℝ) + 1/10 = 1 by norm_num, rpow_one] at h₁
  rw [share, rpow_def_of_pos hH, exp_le_exp]
  linarith only [h₁]

/-- Uniform even for `exp(c L^(1/50)) / L^D` tests. No sign conditions on
`C,D` and no data-dependent thresholds. -/
theorem eventually_budget_div (C D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, Budget H C (exp (c * (log H) ^ (1/50 : ℝ)) / (log H)^D) := by
  have hpoly := (isLittleO_log_rpow_rpow_atTop C (show 0 < (1/500000 : ℝ) by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_mass C D hc), eventually_entropy, hpoly,
    (tendsto_rpow_atTop (show 0 < (1/500000 : ℝ) by norm_num)).eventually_ge_atTop 12]
    with H hH hL hm he hp hk
  refine ⟨hH, hL, hm, he, ?_, hk⟩
  change ‖(log H)^C‖ ≤ 1 * ‖share H‖ at hp
  simpa only [Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hL) C),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hH) _), one_mul] using hp

/-- Common lower bound `exp(c * (log H)^(1/50))` on test cells. -/
theorem eventually_budget (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, Budget H C (exp (c * (log H) ^ (1/50 : ℝ))) := by
  simpa only [rpow_zero, div_one] using eventually_budget_div C 0 hc

/-- Natural heights, polynomial-loss form. -/
theorem eventually_budget_div_nat (C D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, Budget H C (exp (c * (log H) ^ (1/50 : ℝ)) / (log H)^D) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_budget_div C D hc)

/-- Natural heights, plain stretched-exponential form. -/
theorem eventually_budget_nat (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, Budget H C (exp (c * (log H) ^ (1/50 : ℝ))) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_budget C hc)

/-- Biased terminals for which no bounded-height dictionary member both fits
and is economical on the original prefix at the uniform final cutoff. -/
def noSource (H rho : ℝ) (I R : Finset ℕ) (phase : ℕ → ℤ) (m : ℕ) (rm : ℤ) : Finset ℕ :=
  I.filter fun P => ¬ ∃ B ∈ Pair14.dictionary (H^3) R phase (beta rho), Pair14.Fit B P (phase P) ∧
    ((SourceLift14.row B m rm).den : ℝ)*(1+|(B:ℝ)|/H) ≤ H ^ (1/1000 : ℝ)

namespace Budget
variable {H C N Z rho n J : ℝ} (b : Budget H C N)

include b

theorem hU : 0 < cutoff H := rpow_pos_of_pos (zero_lt_one.trans_le b.hH) _

theorem hZ (hlo : H ^ (9/25 : ℝ) ≤ Z) : 1 ≤ Z :=
  (one_le_rpow b.hH (by norm_num)).trans hlo

theorem hrho (hlo : (log H) ^ (-C) ≤ rho) : 0 < rho :=
  (rpow_pos_of_pos (zero_lt_one.trans_le b.hL) _).trans_le hlo

theorem hN : 0 < N := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  exact (mul_pos (div_pos (by norm_num) h₂) (rpow_pos_of_pos (zero_lt_one.trans_le b.hL) _)).trans_le b.mass

theorem nonempty {α : Type*} {R : Finset α} (hR : N ≤ (R.card : ℝ)) : R.Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos.mp (b.hN.trans_le hR))

theorem inv_rho_le (hlo : (log H) ^ (-C) ≤ rho) : rho⁻¹ ≤ (log H)^C := by
  rw [rpow_neg (zero_le_one.trans b.hL)] at hlo
  exact inv_le_of_inv_le₀ (rpow_pos_of_pos (zero_lt_one.trans_le b.hL) C) hlo

private theorem log_allowance (hlo : (log H) ^ (-C) ≤ rho) (hn : N ≤ n) :
    16 * log H / log 2 ≤ (beta rho ^ 2 / 2) * n := by
  have hL := zero_lt_one.trans_le b.hL
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hr := b.hrho hlo
  have hp : (log H) ^ (4*C + 1) = ((log H)^C)^4 * log H := by
    rw [rpow_add_one hL.ne', mul_comm (4:ℝ) C, ← rpow_mul_natCast hL.le C 4]
    norm_num
  have h := b.mass.trans hn
  rw [hp] at h
  have hscale : 16 * log H / log 2 * 128 / rho^4 ≤ n := calc
    _ = (16 * log H / log 2 * 128) * (rho⁻¹)^4 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ (16 * log H / log 2 * 128) * ((log H)^C)^4 := by
      gcongr
      exact b.inv_rho_le hlo
    _ = 2048 / log 2 * (((log H)^C)^4 * log H) := by simp only [div_eq_mul_inv]; ring
    _ ≤ n := h
  have h' := (div_le_iff₀ (pow_pos hr 4)).mp hscale
  unfold beta
  linarith only [h']

private theorem geom_log_le (hlo : H ^ (9/25 : ℝ) ≤ Z) (hhi : Z ≤ H ^ (9/20 : ℝ)) :
    log (8*Z^2) / log 2 ≤ 16 * log H / log 2 := by
  have hZ := zero_lt_one.trans_le (b.hZ hlo)
  have h := log_le_log hZ (hhi.trans (rpow_le_self_of_one_le b.hH (by norm_num)))
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  rw [log_mul (by norm_num) (pow_ne_zero _ hZ.ne'), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, b.hL, log_le_self (show (0 : ℝ) ≤ 8 by norm_num)]

/-- Pair-error hypothesis of `Geom14.no_source_le`. -/
theorem he₁ (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (log H) ^ (-C) ≤ rho) (hrhi : rho ≤ 1) (hn : N ≤ n) :
    beta rho * n + log (8*Z^2)/log 2 ≤ (rho^2/2)*n := by
  have hl := (b.geom_log_le hZlo hZhi).trans (b.log_allowance hrlo hn)
  have hp := pow_le_pow_of_le_one (b.hrho hrlo).le hrhi (show 2 ≤ 4 by decide)
  calc
    _ ≤ beta rho * n + (beta rho ^ 2 / 2)*n := by gcongr
    _ = (beta rho + beta rho ^ 2 / 2)*n := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (b.hN.le.trans hn)
      unfold beta
      linarith only [hp, sq_nonneg rho]

/-- Triple-error hypothesis of `Geom14.no_source_le`. -/
theorem he₂ (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (log H) ^ (-C) ≤ rho) (hrhi : rho ≤ 1) (hn : N ≤ n) :
    log (8*Z^2)/log 2 ≤ (rho^3/2)*n := by
  have hl := (b.geom_log_le hZlo hZhi).trans (b.log_allowance hrlo hn)
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (b.hN.le.trans hn))
  have hp := pow_le_pow_of_le_one (b.hrho hrlo).le hrhi (show 3 ≤ 4 by decide)
  unfold beta
  linarith only [hp, pow_nonneg (b.hrho hrlo).le 3]

/-- Pair-error hypothesis for the physical dictionary of height `H^3`. -/
theorem hlog (hrlo : (log H) ^ (-C) ≤ rho) (hn : N ≤ n) :
    log (2*(H^3)^2)/log 2 ≤ (beta rho ^ 2/2)*n := by
  apply le_trans _ (b.log_allowance hrlo hn)
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  have h := zero_lt_one.trans_le b.hH
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [b.hL, log_le_self (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact per-cell cap after the numerical logarithmic hypothesis is discharged. -/
theorem dictionary_card_le (R : Finset ℕ) (phase : ℕ → ℤ)
    (hrlo : (log H) ^ (-C) ≤ rho) (hR : N ≤ (R.card : ℝ)) (hp : ∀ r ∈ R, r.Prime) :
    ((Pair14.dictionary (H^3) R phase (beta rho)).card : ℝ) ≤ 2 / (beta rho)^2 :=
  Pair14.dictionary_card_le R phase (div_pos (pow_pos (b.hrho hrlo) _) (by norm_num))
    (b.nonempty hR) hp (b.hlog hrlo hR)

/-- Polynomial version, suitable for a subsequent union over cells. -/
theorem dictionary_card_poly (R : Finset ℕ) (phase : ℕ → ℤ)
    (hrlo : (log H) ^ (-C) ≤ rho) (hR : N ≤ (R.card : ℝ)) (hp : ∀ r ∈ R, r.Prime) :
    ((Pair14.dictionary (H^3) R phase (beta rho)).card : ℝ) ≤ 128 * (log H)^(4*C) := calc
  _ ≤ 2 / (beta rho)^2 := b.dictionary_card_le R phase hrlo hR hp
  _ = 128 * (rho⁻¹)^4 := by unfold beta; field_simp [(b.hrho hrlo).ne']; ring
  _ ≤ 128 * ((log H)^C)^4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (b.hrho hrlo).le) (b.inv_rho_le hrlo) 4) (by norm_num)
  _ = _ := by rw [← rpow_mul_natCast (zero_le_one.trans b.hL) C 4]; norm_num [mul_comm C]

private theorem share_sq : (share H)^2 = H ^ (1/250000 : ℝ) := by
  rw [share, ← rpow_mul_natCast (zero_le_one.trans b.hH)]
  norm_num

private theorem cutoff_cost {e : ℝ} (he : (1/250000 : ℝ) + 1/10000 ≤ e) :
    (share H)^2 * cutoff H ≤ H^e := by
  rw [b.share_sq, cutoff, ← rpow_add (zero_lt_one.trans_le b.hH)]
  exact rpow_le_rpow_of_exponent_le b.hH he

private theorem share_sq_le (hZlo : H ^ (9/25 : ℝ) ≤ Z) : (share H)^2 ≤ Z / cutoff H :=
  (le_div_iff₀ b.hU).mpr ((b.cutoff_cost (by norm_num)).trans hZlo)

/-- Available for a terminal whose lower box endpoint is known; `InBox` alone
only imposes an upper bound on the abscissa. -/
theorem cutoff_lt (hlo : H ^ (9/25 : ℝ) ≤ Z) : cutoff H < Z := by
  have h := b.share_sq_le hlo
  have h₁ : 1 < (share H)^2 := by nlinarith only [b.constant, sq_nonneg (share H - 1)]
  simpa using (lt_div_iff₀ b.hU).mp (h₁.trans_le h)

theorem hJH (hJ : J ≤ (log H)^C) : J ≤ H :=
  (hJ.trans b.poly).trans (rpow_le_self_of_one_le b.hH (by norm_num))

/-- Conductor on the *original* prefix after the physical lift. -/
theorem economy (hJ : J ≤ (log H)^C) : (1+J)*(5*cutoff H) ≤ H ^ (1/1000 : ℝ) := by
  have ha : 0 ≤ share H := (by norm_num : (0:ℝ) ≤ 12).trans b.constant
  have hpay : (1 + share H)*5 ≤ (share H)^2 := by
    nlinarith only [b.constant, mul_nonneg (sub_nonneg.mpr b.constant) ha]
  calc
    _ ≤ (1 + share H)*(5*cutoff H) := mul_le_mul_of_nonneg_right
      (add_le_add_right (hJ.trans b.poly) 1) (mul_nonneg (by norm_num) b.hU.le)
    _ = ((1 + share H)*5)*cutoff H := by ring
    _ ≤ (share H)^2 * cutoff H := mul_le_mul_of_nonneg_right hpay b.hU.le
    _ ≤ _ := b.cutoff_cost (by norm_num)

theorem hUH : 5*cutoff H ≤ H := by
  have h := b.economy (J := 0) (rpow_nonneg (zero_le_one.trans b.hL) C)
  simpa only [add_zero, one_mul] using h.trans (rpow_le_self_of_one_le b.hH (by norm_num))

/-- Even the weaker per-mode template bound `H^(1/100000)` leaves room for
all `L^C` modes. The joint exponent is `3/250000`. -/
theorem product_of_power {T M : ℝ} (hT : T ≤ H ^ (1/100000 : ℝ)) (hM₀ : 0 ≤ M)
    (hM : M ≤ (log H)^C) : T*M ≤ H ^ (3/250000 : ℝ) := calc
  _ ≤ H ^ (1/100000 : ℝ) * share H := mul_le_mul hT (hM.trans b.poly) hM₀
    (rpow_nonneg (zero_le_one.trans b.hH) _)
  _ = _ := by rw [share, ← rpow_add (zero_lt_one.trans_le b.hH)]; norm_num

/-- Adapter for a joint description/mode estimate: a product bound alone
suffices; nothing is assumed about how many templates realize a description. -/
theorem exceptional_of_product {W : ℝ} (hZlo : H ^ (9/25 : ℝ) ≤ Z)
    (hrlo : (log H) ^ (-C) ≤ rho) (hW : W ≤ H ^ (3/250000 : ℝ)) :
    W * cap H Z rho ≤ Z * H ^ (-1/12500 : ℝ) := by
  let A := share H
  let x := Z / cutoff H
  have hA : 12 ≤ A := b.constant
  have hA₁ : 1 ≤ A := by linarith only [hA]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁
  have hx : A^2 ≤ x := b.share_sq_le hZlo
  have hx₁ : 1 ≤ x := (one_le_pow₀ hA₁).trans hx
  have hinv : rho⁻¹ ≤ A := (b.inv_rho_le hrlo).trans b.poly
  have hr := b.hrho hrlo
  have hmax : max (1 + 2*Z/cutoff H) (2/rho^2) ≤ 3*x := by
    apply max_le
    · change 1 + 2*Z/cutoff H ≤ 3*(Z/cutoff H)
      rw [mul_div_assoc]
      change 1 + 2*x ≤ 3*x
      linarith only [hx₁]
    · have h : (rho⁻¹)^2 ≤ x := (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hinv 2).trans hx
      rw [div_eq_mul_inv, ← inv_pow]
      linarith only [h, hx₁]
  have hcap : cap H Z rho ≤ 12*x*A^3 := calc
    _ = (2*(max (1+2*Z/cutoff H) (2/rho^2) + 3))*(rho⁻¹)^3 := by rw [inv_pow]; rfl
    _ ≤ (12*x)*A^3 := mul_le_mul (by linarith only [hmax, hx₁])
      (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hinv 3) (by positivity) (by linarith only [hx₁])
  have hw' : W ≤ A^6 := hW.trans_eq (by
    change H ^ (3/250000 : ℝ) = (share H)^6
    rw [share, ← rpow_mul_natCast (zero_le_one.trans b.hH)]; norm_num)
  have hcap₀ : 0 ≤ cap H Z rho := by
    unfold cap
    have hh : 0 ≤ max (1 + 2*Z/cutoff H) (2/rho^2) := (by positivity : (0:ℝ) ≤ 2/rho^2).trans (le_max_right ..)
    positivity
  calc
    _ ≤ A^6 * (12*x*A^3) := mul_le_mul hw' hcap hcap₀ (pow_nonneg hA₀ 6)
    _ ≤ A^6 * (A*x*A^3) := by gcongr
    _ = Z * (A^10 / cutoff H) := by dsimp [x]; ring
    _ = _ := by
      change Z * ((share H)^10 / cutoff H) = _
      rw [share, cutoff, ← rpow_mul_natCast (zero_le_one.trans b.hH), ← rpow_sub (zero_lt_one.trans_le b.hH)]
      norm_num

/-- Total exception budget, including **both** the template count and the
number of tested modes. The inputs may be real upper bounds on counts. -/
theorem exceptional {T M : ℝ} (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hrlo : (log H) ^ (-C) ≤ rho)
    (hT : T ≤ exp ((log H) ^ (9/10 : ℝ))) (hM₀ : 0 ≤ M) (hM : M ≤ (log H)^C) :
    T*M * cap H Z rho ≤ Z * H ^ (-1/12500 : ℝ) := by
  apply b.exceptional_of_product hZlo hrlo
  exact b.product_of_power ((hT.trans b.entropy).trans
    (rpow_le_rpow_of_exponent_le b.hH (by norm_num))) hM₀ hM


section OneMode
variable {ι : Type*} (V : Finset ι) (I R : Finset ℕ) (phase pre tp : ℕ → ℤ) (theta : ι → ℕ → ℤ)
    {m v : ℕ} {rm rv : ℤ}
    (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (log H) ^ (-C) ≤ rho) (hrhi : rho ≤ 1) (hR : N ≤ (R.card : ℝ))
    (hpR : ∀ r ∈ R, r.Prime) (hpI : ∀ P ∈ I, P.Prime) (hgt : ∀ P ∈ I, cutoff H < P)
    (hbox : ∀ P ∈ I, Line14.InBox Z ((P : ℤ), tp P))
    (hm : 0 < m) (hmv : m ∣ v) (hcon : rv ≡ rm [ZMOD (m:ℤ)])
    (hr₀ : 0 ≤ rv) (hrv : rv < (v:ℤ)) (hJ : (v:ℝ)*Z/H ≤ J) (hJhi : J ≤ (log H)^C)
    (hterm : ∀ P ∈ I, phase P ≡ rv+(v:ℤ)*tp P [ZMOD (P:ℤ)])
    (hlocal : ∀ r ∈ R, phase r ≡ rv+(v:ℤ)*pre r [ZMOD (r:ℤ)])
    (hdense : ∀ P ∈ I, ∃ i ∈ V, rho*R.card ≤ ((Det14.Matches R pre (theta i) ((P:ℤ), tp P)).card : ℝ))
include hZlo hZhi hrlo hrhi hR hpR hpI hgt hbox hm hmv hcon hr₀ hrv hJ hJhi hterm hlocal hdense

/-- Apply the geometric inverse on the actual physical data, relaxing the
attained conductor bound to `H^(1/1000)`. Keep this per-mode output for unions. -/
theorem no_source_cap :
    ((noSource H rho I R phase m rm).card : ℝ) ≤ V.card * cap H Z rho := by
  classical
  have h := Geom14.no_source_le V I R phase pre tp theta b.hH (b.hZ hZlo) b.hU (b.hrho hrlo)
    (b.nonempty hR) hpR hpI hgt hbox hm hmv hcon hr₀ hrv hJ (b.hJH hJhi) b.hUH hterm hlocal hdense
    (b.he₁ hZlo hZhi hrlo hrhi hR) (b.he₂ hZlo hZhi hrlo hrhi hR)
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans h
  intro P hP
  obtain ⟨hI, hn⟩ := Finset.mem_filter.mp hP
  refine Finset.mem_filter.mpr ⟨hI, ?_⟩
  rintro ⟨B, hB, hfit, hecon⟩
  exact hn ⟨B, hB, hfit, hecon.trans (b.economy hJhi)⟩

/-- End-to-end caller when the producer budgets the *joint* mode-description
count (e.g. `Description4` at `κ = 3/250000, ε = 1`). -/
theorem no_source_le_of_product (M : ℕ) (hVM : (V.card : ℝ)*M ≤ H ^ (3/250000 : ℝ)) :
    (M : ℝ) * (noSource H rho I R phase m rm).card ≤ Z * H ^ (-1/12500 : ℝ) := by
  have h := b.no_source_cap V I R phase pre tp theta hZlo hZhi hrlo hrhi hR hpR hpI hgt hbox
    hm hmv hcon hr₀ hrv hJ hJhi hterm hlocal hdense
  calc
    _ ≤ (M : ℝ) * (V.card * cap H Z rho) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)
    _ = (V.card : ℝ) * M * cap H Z rho := by ring
    _ ≤ _ := b.exceptional_of_product hZlo hrlo hVM

/-- End-to-end caller, charging both the template count and a mode multiplicity.
Combine with `mode_union_of_scaled_le` on genuinely different modes. -/
theorem no_source_le (M : ℕ) (hV : (V.card : ℝ) ≤ exp ((log H) ^ (9/10 : ℝ)))
    (hM : (M : ℝ) ≤ (log H)^C) :
    (M : ℝ) * (noSource H rho I R phase m rm).card ≤ Z * H ^ (-1/12500 : ℝ) :=
  b.no_source_le_of_product V I R phase pre tp theta hZlo hZhi hrlo hrhi hR hpR hpI hgt hbox
    hm hmv hcon hr₀ hrv hJ hJhi hterm hlocal hdense M (b.product_of_power ((hV.trans b.entropy).trans
      (rpow_le_rpow_of_exponent_le b.hH (by norm_num))) (Nat.cast_nonneg M) hM)
end OneMode

/-- Pass from the scaled single-mode bounds to the actual union, even if
`S` is empty and without any disjointness hypothesis. -/
theorem mode_union_of_scaled_le {κ α : Type*} [DecidableEq α] (S : Finset κ) (E : κ → Finset α)
    (hZlo : H ^ (9/25 : ℝ) ≤ Z)
    (hE : ∀ i ∈ S, (S.card : ℝ) * (E i).card ≤ Z * H ^ (-1/12500 : ℝ)) :
    ((S.biUnion E).card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa using mul_nonneg (zero_le_one.trans (b.hZ hZlo))
      (rpow_nonneg (zero_le_one.trans b.hH) (-1/12500))
  · have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
    calc
      _ ≤ ∑ i ∈ S, ((E i).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := E))
      _ ≤ ∑ _i ∈ S, Z * H ^ (-1/12500 : ℝ) / S.card := Finset.sum_le_sum fun i hi =>
        (le_div_iff₀ hpos).mpr (by simpa only [mul_comm ((E i).card : ℝ)] using hE i hi)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ), div_mul_cancel₀ _ hpos.ne']

/-- Union across genuinely different modes. Templates, cells, densities, local
labels and biased terminal subcollections can all depend on the mode. -/
theorem mode_union_le {κ α : Type*} [DecidableEq α] (S : Finset κ) (E : κ → Finset α) (T : κ → ℕ)
    (density : κ → ℝ) (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hrlo : ∀ i ∈ S, (log H) ^ (-C) ≤ density i)
    (hM : (S.card : ℝ) ≤ (log H)^C) (hT : ∀ i ∈ S, (T i : ℝ) ≤ exp ((log H) ^ (9/10 : ℝ)))
    (hE : ∀ i ∈ S, ((E i).card : ℝ) ≤ T i * cap H Z (density i)) :
    ((S.biUnion E).card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) := by
  apply b.mode_union_of_scaled_le S E hZlo
  intro i hi
  calc
    _ ≤ S.card * ((T i : ℝ) * cap H Z (density i)) :=
      mul_le_mul_of_nonneg_left (hE i hi) (Nat.cast_nonneg _)
    _ = (T i : ℝ) * S.card * cap H Z (density i) := by ring
    _ ≤ _ := b.exceptional hZlo (hrlo i hi) (hT i hi) (Nat.cast_nonneg _) hM

end Budget
end
end Erdos970.GeomBudget14
