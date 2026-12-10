import Mathlib

/-!
# Uniform scales for the f185 graph rows

All analytic thresholds are taken in the ambient height `H`, before the radius, the
micro-scale, the word, and the graph height are chosen. Only the ordered real estimates
are proved here: no primality, congruence, source-lift, or dirty-filter input is used.
-/

namespace Erdos970.RowScales11

open Filter Real

/-- A multiplicative word bound from its entrywise log bounds. `le_exp_of_log_le`
works at zero as well, so we never take the logarithm of the product. -/
theorem prod_le_exp_length (u : List ℕ) (D : ℝ)
    (hp : ∀ p ∈ u, log (p : ℝ) ≤ D) :
    (u.prod : ℝ) ≤ exp ((u.length : ℝ) * D) := by
  induction u with
  | nil => simp
  | cons p u ih =>
    have hp' := le_exp_of_log_le (hp p List.mem_cons_self)
    have hu := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, Nat.cast_mul, List.length_cons, Nat.cast_add_one, add_mul, one_mul,
      exp_add, mul_comm (exp _)]
    exact mul_le_mul hp' hu (Nat.cast_nonneg _) (exp_pos _).le

/-- Any fixed sublinear power of `log H` in each entry's log is affordable in a
bounded-length word, for *every* fixed positive final height exponent `η`. -/
theorem eventually_word_prod_le (C s θ η : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hθ : θ < 1) (hη : 0 < η) :
    ∀ᶠ H : ℝ in atTop, ∀ u : List ℕ, (u.length : ℝ) ≤ s + 1 →
      (∀ p ∈ u, log (p : ℝ) ≤ C * (log H)^θ) → (u.prod : ℝ) ≤ H^η := by
  -- Reserve `δ * log H` for each of the at most `s+1` entries.
  let δ := η / (s + 1)
  have hs' : 0 < s + 1 := by linarith
  have hδ : 0 < δ := div_pos hη hs'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_log_atTop).eventually_ge_atTop (C/δ)]
    with H hH hroom
  have hL := log_pos hH
  have hcoeff : C ≤ (log H)^(1 - θ) * δ := (div_le_iff₀ hδ).mp hroom
  have hterm : C * (log H)^θ ≤ log H * δ := calc
    _ ≤ ((log H)^(1 - θ) * δ) * (log H)^θ :=
      mul_le_mul_of_nonneg_right hcoeff (rpow_nonneg hL.le θ)
    _ = _ := by rw [mul_right_comm, ← rpow_add hL, sub_add_cancel, rpow_one]
  intro u hlen hp
  calc
    (u.prod : ℝ) ≤ exp ((u.length : ℝ) * (C * (log H)^θ)) := prod_le_exp_length u _ hp
    _ ≤ exp ((s + 1) * (log H * δ)) := exp_le_exp.mpr
      (mul_le_mul hlen hterm (mul_nonneg hC (rpow_nonneg hL.le θ)) hs'.le)
    _ = H^η := by
      rw [rpow_def_of_pos (zero_lt_one.trans hH)]
      congr 1
      dsimp only [δ]
      field_simp [hs'.ne']

/-- A polylogarithm with any fixed real exponent and coefficient fits under any
positive height power. The exponential/power comparison is made at `log H`. -/
theorem eventually_const_mul_log_rpow_le (c a ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, c * (log H)^a ≤ H^ε := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    ((tendsto_exp_mul_div_rpow_atTop a ε hε).comp tendsto_log_atTop).eventually_ge_atTop c]
    with H hH h
  rw [rpow_def_of_pos (zero_lt_one.trans hH), mul_comm (log H)]
  exact (le_div_iff₀ (rpow_pos_of_pos (log_pos hH) a)).mp h

/-- Leave three units before flooring and subtracting two in `ℕ`. -/
private theorem floor_room {L A Q : ℝ} (hL : 16 ≤ L) (hA : 3 ≤ A) (hQ : L^A ≤ Q) :
    2 ≤ Q ∧ L^2 ≤ ((⌊Q⌋₊ - 2 : ℕ) : ℝ) := by
  have hL₂ : 2 ≤ L := by linarith
  have hthree : L^3 ≤ Q := by
    have h := (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) hA).trans hQ
    simpa only [rpow_ofNat] using h
  have hroom : L^2 + 3 ≤ Q := by
    nlinarith only [hL, hthree, sq_nonneg (L - 2), mul_nonneg (sub_nonneg.mpr hL₂) (sq_nonneg L)]
  have hQ₂ : 2 ≤ Q := by linarith only [hroom, sq_nonneg L]
  refine ⟨hQ₂, ?_⟩
  have hf : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hQ₂)
  rw [Nat.cast_sub hf, Nat.cast_ofNat]
  linarith only [hroom, Nat.lt_floor_add_one Q]

/-- Convert a log-window upper bound in `H` to a real log power in `R`. -/
private theorem upper_log_scale {L r A Q : ℝ} (hL : 16 ≤ L) (hr : 0.37 * L ≤ r)
    (hA : 3 ≤ A) (hQ : Q ≤ L^(2*A)) : Q ≤ r^(4*A) := by
  have hr₄ : 4 ≤ r := by linarith only [hL, hr]
  have hr₀ : 0 ≤ r := by linarith only [hr₄]
  have hs : L ≤ r^2 := by
    nlinarith only [hL, hr, mul_nonneg (sub_nonneg.mpr hr₄) hr₀]
  calc
    Q ≤ L^(2*A) := hQ
    _ ≤ (r^2)^(2*A) := rpow_le_rpow (by linarith) hs (by linarith)
    _ = r^(4*A) := by rw [← rpow_natCast_mul hr₀ 2 (2*A)]; norm_num [← mul_assoc]

/-- A nonnegative graph height below the envelope has square at most `R`. -/
theorem height_sq {R K : ℝ} (hR : 1 ≤ R) (hK₀ : 0 ≤ K) (hK : K ≤ R^(0.01 : ℝ)) :
    K^2 ≤ R := calc
  K^2 ≤ (R^(0.01 : ℝ))^2 := pow_le_pow_left₀ hK₀ hK 2
  _ = R^((0.01 : ℝ) * (2 : ℕ)) := (rpow_mul_natCast (zero_le_one.trans hR) _ 2).symm
  _ ≤ R := rpow_le_self_of_one_le hR (by norm_num)

/-- A denominator dominated by the graph height is smaller than every terminal above `R`. -/
theorem den_lt {R K b P : ℝ} (hR : 1 ≤ R) (hK : K ≤ R^(0.01 : ℝ)) (hb : b ≤ K)
    (hP : R < P) : b < P :=
  (hb.trans (hK.trans (rpow_le_self_of_one_le hR (by norm_num)))).trans_lt hP

/-- The natural comparison for an actual denominator and terminal. -/
theorem den_lt_nat {R K : ℝ} {b P : ℕ} (hR : 1 ≤ R) (hK : K ≤ R^(0.01 : ℝ))
    (hb : (b : ℝ) ≤ K) (hP : R < (P : ℝ)) : b < P :=
  Nat.cast_lt.mp (den_lt hR hK hb hP)

/-- All consequences on one admissible row, with no loss of uniformity in words,
graph heights or denominators. The floor and its subtraction are natural. -/
structure Envelope (A C s H R Q : ℝ) : Prop where
  one_lt_H : 1 < H
  one_lt_R : 1 < R
  two_le_Q : 2 ≤ Q
  log_sq_le : (log R)^2 ≤ ((⌊Q⌋₊ - 2 : ℕ) : ℝ)
  Q_le_log_rpow : Q ≤ (log R)^(4 * A)
  word_prod : ∀ u : List ℕ, (u.length : ℝ) ≤ s + 1 →
    (∀ p ∈ u, log (p : ℝ) ≤ C * (log H)^(0.08 : ℝ)) → (u.prod : ℝ) ≤ H^(0.001 : ℝ)
  absorb : 6 * Q * H^(0.002 : ℝ) ≤ R^(0.01 : ℝ)
  height_sq : ∀ {K : ℝ}, 0 ≤ K → K ≤ R^(0.01 : ℝ) → K^2 ≤ R
  den_lt : ∀ {K b P : ℝ}, K ≤ R^(0.01 : ℝ) → b ≤ K → R < P → b < P
  den_lt_nat : ∀ {K : ℝ} {b P : ℕ}, K ≤ R^(0.01 : ℝ) → (b : ℝ) ≤ K → R < (P : ℝ) → b < P

/-- A caller with a natural length limit need not rewrite a cast. -/
theorem Envelope.word_prod_nat {A C H R Q : ℝ} {s : ℕ} (e : Envelope A C s H R Q)
    (u : List ℕ) (hlen : u.length ≤ s + 1)
    (hp : ∀ p ∈ u, log (p : ℝ) ≤ C * (log H)^(0.08 : ℝ)) :
    (u.prod : ℝ) ≤ H^(0.001 : ℝ) := e.word_prod u (by exact_mod_cast hlen) hp

/-- One height threshold, uniformly for *all* radii and scales in the two windows. -/
theorem eventually_envelope (A C s : ℝ) (hA : 3 ≤ A) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∀ᶠ H : ℝ in atTop, ∀ R Q : ℝ,
      H^(0.37 : ℝ) ≤ R → R ≤ H^(0.43 : ℝ) →
      (log H)^A ≤ Q → Q ≤ (log H)^(2 * A) → Envelope A C s H R Q := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 16,
    eventually_word_prod_le C s 0.08 0.001 hC hs (by norm_num) (by norm_num),
    eventually_const_mul_log_rpow_le 6 (2*A) 0.0017 (by norm_num)] with H hH hL hu hmargin
  intro R Q hRlo hRhi hQlo hQhi
  have hH₀ := zero_lt_one.trans hH
  have hR : 1 < R := (one_lt_rpow hH (by norm_num : (0 : ℝ) < 0.37)).trans_le hRlo
  have hlow := log_le_log (rpow_pos_of_pos hH₀ _) hRlo
  rw [log_rpow hH₀] at hlow
  have hhigh : log R ≤ log H := log_le_log (zero_lt_one.trans hR)
    (hRhi.trans (rpow_le_self_of_one_le hH.le (by norm_num)))
  obtain ⟨hQ, hf⟩ := floor_room hL hA hQlo
  refine {
    one_lt_H := hH, one_lt_R := hR, two_le_Q := hQ
    log_sq_le := (pow_le_pow_left₀ (log_nonneg hR.le) hhigh 2).trans hf
    Q_le_log_rpow := upper_log_scale hL hlow hA hQhi
    word_prod := hu
    absorb := ?_
    height_sq := height_sq hR.le, den_lt := den_lt hR.le, den_lt_nat := den_lt_nat hR.le }
  -- Exactly the free exponent `.37 * .01 - .002 = .0017` absorbs the polylog.
  calc
    6 * Q * H^(0.002 : ℝ) ≤ H^(0.0017 : ℝ) * H^(0.002 : ℝ) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hQhi (by norm_num : (0 : ℝ) ≤ 6)).trans
        hmargin) (rpow_nonneg hH₀.le _)
    _ = (H^(0.37 : ℝ))^(0.01 : ℝ) := by rw [← rpow_add hH₀, ← rpow_mul hH₀.le]; norm_num
    _ ≤ R^(0.01 : ℝ) := rpow_le_rpow (rpow_nonneg hH₀.le _) hRlo (by norm_num)

/-- Restriction to integral heights; both the radius and the micro-scale stay real. -/
theorem eventually_envelope_nat (A C s : ℝ) (hA : 3 ≤ A) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∀ᶠ H : ℕ in atTop, ∀ R Q : ℝ,
      (H : ℝ)^(0.37 : ℝ) ≤ R → R ≤ (H : ℝ)^(0.43 : ℝ) →
      (log (H : ℝ))^A ≤ Q → Q ≤ (log (H : ℝ))^(2 * A) → Envelope A C s H R Q :=
  tendsto_natCast_atTop_atTop.eventually (eventually_envelope A C s hA hC hs)

/-- Same conditional envelope, taking each closed window as a pair of bounds. -/
theorem eventually_envelope_between (A C s : ℝ) (hA : 3 ≤ A) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∀ᶠ H : ℝ in atTop, ∀ R Q : ℝ,
      (H^(0.37 : ℝ) ≤ R ∧ R ≤ H^(0.43 : ℝ)) →
      ((log H)^A ≤ Q ∧ Q ≤ (log H)^(2 * A)) → Envelope A C s H R Q :=
  (eventually_envelope A C s hA hC hs).mono fun _ h R Q hr hq => h R Q hr.1 hr.2 hq.1 hq.2

/-- Paired-window form at natural ambient heights. -/
theorem eventually_envelope_between_nat (A C s : ℝ) (hA : 3 ≤ A) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∀ᶠ H : ℕ in atTop, ∀ R Q : ℝ,
      ((H : ℝ)^(0.37 : ℝ) ≤ R ∧ R ≤ (H : ℝ)^(0.43 : ℝ)) →
      ((log (H : ℝ))^A ≤ Q ∧ Q ≤ (log (H : ℝ))^(2 * A)) → Envelope A C s H R Q :=
  tendsto_natCast_atTop_atTop.eventually (eventually_envelope_between A C s hA hC hs)

end Erdos970.RowScales11
