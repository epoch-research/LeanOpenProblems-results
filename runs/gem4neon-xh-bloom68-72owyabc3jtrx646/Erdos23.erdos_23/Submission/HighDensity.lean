import Submission.WeightedGraph
import Submission.Haggkvist

open SimpleGraph BigOperators Finset

namespace Erdos23

section Delta5Algebra

/-- **5-term exact positive-integer cubic SOS identity on `Δ₅`**:
for any `x : ZMod 5 → ℝ` with `x k ≥ 0` and `∑ k, x k = 1`,
`∑ k, ((1 - x k - x (k + 1)) / 3) * (x k * x (k + 1)) ≤ 1 / 25`. -/
lemma c5_cubic_sos (x : ZMod 5 → ℝ) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k : ZMod 5, x k = 1) :
    ∑ k : ZMod 5, ((1 - x k - x (k + 1)) / 3) * (x k * x (k + 1)) ≤ 1 / 25 := by
  have hs : x 0 + x 1 + x 2 + x 3 + x 4 = 1 := by
    have h := zmod5_sum_shift x 0
    simp only [zero_add] at h
    linarith
  have hsum_lhs : ∑ k : ZMod 5, ((1 - x k - x (k + 1)) / 3) * (x k * x (k + 1)) =
      ((1 - x 0 - x 1) / 3) * (x 0 * x 1) +
      ((1 - x 1 - x 2) / 3) * (x 1 * x 2) +
      ((1 - x 2 - x 3) / 3) * (x 2 * x 3) +
      ((1 - x 3 - x 4) / 3) * (x 3 * x 4) +
      ((1 - x 4 - x 0) / 3) * (x 4 * x 0) := by
    have h := zmod5_sum_shift (fun k => ((1 - x k - x (k + 1)) / 3) * (x k * x (k + 1))) 0
    have h41 : (4 : ZMod 5) + 1 = 0 := by decide
    have h31 : (3 : ZMod 5) + 1 = 4 := by decide
    have h21 : (2 : ZMod 5) + 1 = 3 := by decide
    have h11 : (1 : ZMod 5) + 1 = 2 := by decide
    simp only [zero_add, h11, h21, h31, h41] at h
    exact h
  rw [hsum_lhs]
  let S := x 0 + x 1 + x 2 + x 3 + x 4
  have hS : S = 1 := hs
  -- Exact polynomial identity: 2 * (3 * S^3 - 25 * ∑ (S - x_i - x_{i+1}) x_i x_{i+1}) = ∑ x_i * Q_i(x)
  let Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e =>
    (a - b) ^ 2 + (a - e) ^ 2 +
    2 * (a - c) ^ 2 + 2 * (a - d) ^ 2 +
    16 * (b - c) ^ 2 + 16 * (e - d) ^ 2 +
    3 * (b - d) ^ 2 + 3 * (e - c) ^ 2 +
    (c - d) ^ 2
  have hQ_nn : ∀ a b c d e : ℝ, 0 ≤ Q a b c d e := fun a b c d e => by
    dsimp [Q]; positivity
  have hid :
      2 * (3 * S ^ 3 - 25 * ((S - x 0 - x 1) * (x 0 * x 1) +
        (S - x 1 - x 2) * (x 1 * x 2) +
        (S - x 2 - x 3) * (x 2 * x 3) +
        (S - x 3 - x 4) * (x 3 * x 4) +
        (S - x 4 - x 0) * (x 4 * x 0))) =
      x 0 * Q (x 0) (x 1) (x 2) (x 3) (x 4) +
      x 1 * Q (x 1) (x 2) (x 3) (x 4) (x 0) +
      x 2 * Q (x 2) (x 3) (x 4) (x 0) (x 1) +
      x 3 * Q (x 3) (x 4) (x 0) (x 1) (x 2) +
      x 4 * Q (x 4) (x 0) (x 1) (x 2) (x 3) := by
    dsimp [S, Q]
    ring
  have hnn : 0 ≤ x 0 * Q (x 0) (x 1) (x 2) (x 3) (x 4) +
      x 1 * Q (x 1) (x 2) (x 3) (x 4) (x 0) +
      x 2 * Q (x 2) (x 3) (x 4) (x 0) (x 1) +
      x 3 * Q (x 3) (x 4) (x 0) (x 1) (x 2) +
      x 4 * Q (x 4) (x 0) (x 1) (x 2) (x 3) := by
    have t0 := mul_nonneg (hx 0) (hQ_nn (x 0) (x 1) (x 2) (x 3) (x 4))
    have t1 := mul_nonneg (hx 1) (hQ_nn (x 1) (x 2) (x 3) (x 4) (x 0))
    have t2 := mul_nonneg (hx 2) (hQ_nn (x 2) (x 3) (x 4) (x 0) (x 1))
    have t3 := mul_nonneg (hx 3) (hQ_nn (x 3) (x 4) (x 0) (x 1) (x 2))
    have t4 := mul_nonneg (hx 4) (hQ_nn (x 4) (x 0) (x 1) (x 2) (x 3))
    linarith
  rw [hS] at hid
  linarith

/-- Elementary bound on the cyclic adjacent-product sum on `Δ₅`:
if `x k ≥ 0`, `∑ x k = 1`, and `∀ k, 97 / 2500 ≤ x k * x (k + 1)`, then
`2 * ∑ k, x k * x (k + 1) ≤ 10001 / 25000`. -/
lemma c5_adj_sum_le (x : ZMod 5 → ℝ) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k : ZMod 5, x k = 1)
    (hg : ∀ k : ZMod 5, (97 / 2500 : ℝ) ≤ x k * x (k + 1)) :
    2 * ∑ k : ZMod 5, x k * x (k + 1) ≤ 10001 / 25000 := by
  -- Pick j minimizing x k
  obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod 5)) x Finset.univ_nonempty
  -- Shift indices so a3 = x j is the minimum: a0 = x(j+2), a1 = x(j+3), a2 = x(j+4), a3 = x j, a4 = x(j+1)
  let a0 := x (j + 2)
  let a1 := x (j + 3)
  let a2 := x (j + 4)
  let t := x j
  let a4 := x (j + 1)
  have hsum5 : a0 + a1 + a2 + t + a4 = 1 := by
    have h := zmod5_sum_shift x j
    dsimp [a0, a1, a2, t, a4]; linarith
  have hS_eq : ∑ k : ZMod 5, x k * x (k + 1) =
      t * a4 + a4 * a0 + a0 * a1 + a1 * a2 + a2 * t := by
    have h := zmod5_sum_shift (fun k => x k * x (k + 1)) j
    have e1 : j + 1 + 1 = j + 2 := by ring
    have e2 : j + 2 + 1 = j + 3 := by ring
    have e3 : j + 3 + 1 = j + 4 := by ring
    have e4 : j + 4 + 1 = j := by
      have : ∀ z : ZMod 5, z + 4 + 1 = z := by decide
      exact this j
    rw [e1, e2, e3, e4] at h
    dsimp [a0, a1, a2, t, a4]; linarith
  rw [hS_eq]
  have ht_le_a0 : t ≤ a0 := hj_min (j + 2) (Finset.mem_univ _)
  have ht_le_a1 : t ≤ a1 := hj_min (j + 3) (Finset.mem_univ _)
  have ht_le_a2 : t ≤ a2 := hj_min (j + 4) (Finset.mem_univ _)
  have ht_le_a4 : t ≤ a4 := hj_min (j + 1) (Finset.mem_univ _)
  have ht_nn : 0 ≤ t := hx j
  have ht_le5 : t ≤ 1 / 5 := by linarith
  have hprod_2 : (97 / 2500 : ℝ) ≤ a2 * t := by
    have h := hg (j + 4)
    have e4 : j + 4 + 1 = j := (by decide : ∀ z : ZMod 5, z + 4 + 1 = z) j
    rw [e4] at h; exact h
  have hprod_4 : (97 / 2500 : ℝ) ≤ t * a4 := hg j
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := le_antisymm (not_lt.mp hle) ht_nn
    rw [ht0, zero_mul] at hprod_4
    linarith
  -- Key algebraic identity: S = (a0 + a2)*(a1 + a4) + t^2 - (a2 - t)*(a4 - t)
  have hid_S : t * a4 + a4 * a0 + a0 * a1 + a1 * a2 + a2 * t =
      (a0 + a2) * (a1 + a4) + t ^ 2 - (a2 - t) * (a4 - t) := by ring
  have hamgm : (a0 + a2) * (a1 + a4) ≤ (1 - t) ^ 2 / 4 := by
    have : ((a0 + a2) - (a1 + a4)) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hsum5]
  by_cases hcase : (97 / 2500 : ℝ) ≤ t ^ 2
  · -- Case 1: t^2 ≥ 97/2500 ⇒ t ≥ 1969/10000
    have ht_ge : (1969 / 10000 : ℝ) ≤ t := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hprod_nn : 0 ≤ (a2 - t) * (a4 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hid_S, hamgm, hprod_nn]
  · -- Case 2: t^2 < 97/2500 ⇒ (a2 - t)*(a4 - t) ≥ (97/2500 / t - t)^2
    push Not at hcase
    have ha2_ge : (97 / 2500 : ℝ) / t ≤ a2 := (div_le_iff₀ ht_pos).mpr hprod_2
    have ha4_ge : (97 / 2500 : ℝ) / t ≤ a4 := (div_le_iff₀ ht_pos).mpr (by linarith)
    have hd_pos : 0 ≤ (97 / 2500 : ℝ) / t - t := by
      rw [sub_nonneg, le_div_iff₀ ht_pos]; linarith
    have hprod_ge : ((97 / 2500 : ℝ) / t - t) ^ 2 ≤ (a2 - t) * (a4 - t) := by
      have h1 : (97 / 2500 : ℝ) / t - t ≤ a2 - t := by linarith
      have h2 : (97 / 2500 : ℝ) / t - t ≤ a4 - t := by linarith
      nlinarith
    -- Multiply by 2*t^2 > 0 to clear denominators and use exact rational SOS on [0, 1/5]
    have hq_nn : 0 ≤ -t ^ 4 + 2 * t ^ 3 - (6379 / 12500 : ℝ) * t ^ 2 + (9409 / 1562500 : ℝ) := by
      have hid_q : -t ^ 4 + 2 * t ^ 3 - (6379 / 12500 : ℝ) * t ^ 2 + (9409 / 1562500 : ℝ) =
          (t - 489 / 2500) ^ 2 * (t * (1 / 5 - t) + (1761 / 1250) * t + 983137 / 6250000) +
          (1 - 5 * t) * (136297423 / 39062500000000) +
          (5 * t) * (17959423 / 39062500000000) := by ring
      rw [hid_q]
      have h1 : 0 ≤ t * (1 / 5 - t) := mul_nonneg ht_nn (by linarith)
      have h2 : 0 ≤ (t - 489 / 2500) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ t * (1 / 5 - t) + (1761 / 1250) * t + 983137 / 6250000 := by linarith
      have h4 : 0 ≤ (t - 489 / 2500) ^ 2 * (t * (1 / 5 - t) + (1761 / 1250) * t + 983137 / 6250000) :=
        mul_nonneg h2 h3
      linarith
    have hmul_sq : 2 * t ^ 2 * (t * a4 + a4 * a0 + a0 * a1 + a1 * a2 + a2 * t) ≤
        (10001 / 25000 : ℝ) * t ^ 2 := by
      have hclear : t ^ 2 * ((97 / 2500 : ℝ) / t - t) ^ 2 = ((97 / 2500 : ℝ) - t ^ 2) ^ 2 := by
        field_simp
      have hstep : t * a4 + a4 * a0 + a0 * a1 + a1 * a2 + a2 * t ≤
          (1 - t) ^ 2 / 4 + t ^ 2 - ((97 / 2500 : ℝ) / t - t) ^ 2 := by
        linarith [hid_S, hamgm, hprod_ge]
      have hstep2 : 2 * t ^ 2 * (t * a4 + a4 * a0 + a0 * a1 + a1 * a2 + a2 * t) ≤
          2 * t ^ 2 * ((1 - t) ^ 2 / 4 + t ^ 2) - 2 * (t ^ 2 * ((97 / 2500 : ℝ) / t - t) ^ 2) := by
        have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
        nlinarith only [hstep, ht2]
      rw [hclear] at hstep2
      nlinarith only [hstep2, hq_nn]
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    nlinarith only [hmul_sq, ht2_pos]

/-- For `d : ZMod 5 → ℝ` with `0 ≤ d k ≤ 531/2500`, `∑ d k ≤ 47/125`, and
`∑ d k * d (k + 1) ≤ 3/25000`, there exists `j : ZMod 5` such that
`d (j - 1) + d (j + 1) + 3 * (d j + d (j + 2) + d (j + 3)) ≤ 379 / 1000`. -/
lemma residual_vertex_class_bound (d : ZMod 5 → ℝ)
    (hd_nn : ∀ k, 0 ≤ d k)
    (hd_le : ∀ k, d k ≤ 531 / 2500)
    (hd_sum : ∑ k : ZMod 5, d k ≤ 47 / 125)
    (hd_adj : ∑ k : ZMod 5, d k * d (k + 1) ≤ 3 / 25000) :
    ∃ j : ZMod 5, d (j - 1) + d (j + 1) + 3 * (d j + d (j + 2) + d (j + 3)) ≤ 379 / 1000 := by
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 5)) d Finset.univ_nonempty
  have hsum_i : d i + d (i + 1) + d (i + 2) + d (i + 3) + d (i + 4) ≤ 47 / 125 := by
    have h := zmod5_sum_shift d i; linarith
  have hadj_i : d i * d (i + 1) + d (i + 1) * d (i + 2) + d (i + 2) * d (i + 3) +
      d (i + 3) * d (i + 4) + d (i + 4) * d i ≤ 3 / 25000 := by
    have h := zmod5_sum_shift (fun k => d k * d (k + 1)) i
    have e1 : i + 1 + 1 = i + 2 := by ring
    have e2 : i + 2 + 1 = i + 3 := by ring
    have e3 : i + 3 + 1 = i + 4 := by ring
    have e4 : i + 4 + 1 = i := (by decide : ∀ z : ZMod 5, z + 4 + 1 = z) i
    rw [e1, e2, e3, e4] at h
    linarith
  have hnn_prods : 0 ≤ d (i + 1) * d (i + 2) ∧ 0 ≤ d (i + 3) * d (i + 4) ∧
      0 ≤ d i * d (i + 1) ∧ 0 ≤ d (i + 2) * d (i + 3) ∧ 0 ≤ d (i + 4) * d i :=
    ⟨mul_nonneg (hd_nn _) (hd_nn _), mul_nonneg (hd_nn _) (hd_nn _),
     mul_nonneg (hd_nn _) (hd_nn _), mul_nonneg (hd_nn _) (hd_nn _),
     mul_nonneg (hd_nn _) (hd_nn _)⟩
  -- Helper: given a, b, c ≥ 0 and p, q ≥ 0 with p ≤ 531/2500, p + q + a + b + c ≤ 47/125,
  -- a ≤ p, c ≤ p, b ≤ q, and p*a + q*b + p*c ≤ 3/25000, then p + q + 3*(a + b + c) ≤ 379/1000.
  have hcore : ∀ p q a b c : ℝ,
      0 ≤ p → 0 ≤ q → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      p ≤ 531 / 2500 → q ≤ p → a ≤ p → b ≤ q → c ≤ p →
      p + q + a + b + c ≤ 47 / 125 →
      p * a + q * b + p * c ≤ 3 / 25000 →
      p + q + 3 * (a + b + c) ≤ 379 / 1000 := by
    intro p q a b c hp hq ha hb hc hp_le hqp hap hbq hcp hsum_5 hadj_3
    by_cases hq_small : q ≤ 2 / 25
    · -- Case 1: q ≤ 2/25 ⇒ a + b + c ≤ 19/1000 via Cauchy-Schwarz
      have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hsq_le : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 / 25000 := by
        have h1 : a ^ 2 ≤ p * a := by nlinarith only [ha, hap]
        have h2 : b ^ 2 ≤ q * b := by nlinarith only [hb, hbq]
        have h3 : c ^ 2 ≤ p * c := by nlinarith only [hc, hcp]
        linarith only [h1, h2, h3, hadj_3]
      have habc : a + b + c ≤ 19 / 1000 := by
        by_contra hgt
        push Not at hgt
        nlinarith only [hgt, hsq, hsq_le]
      linarith only [hp_le, hq_small, habc]
    · -- Case 2: q > 2/25 (and p ≥ q > 2/25) ⇒ (2/25)*(a + b + c) ≤ 3/25000 ⇒ a + b + c ≤ 3/2000
      push Not at hq_small
      have hlin : (2 / 25 : ℝ) * (a + b + c) ≤ p * a + q * b + p * c := by
        have h1 : (2 / 25 : ℝ) * a ≤ p * a := by nlinarith only [ha, hq_small, hqp]
        have h2 : (2 / 25 : ℝ) * b ≤ q * b := by nlinarith only [hb, hq_small]
        have h3 : (2 / 25 : ℝ) * c ≤ p * c := by nlinarith only [hc, hq_small, hqp]
        linarith only [h1, h2, h3]
      linarith only [hlin, hadj_3, hsum_5]
  by_cases hcmp : d (i + 3) ≤ d (i + 2)
  · refine ⟨i + 1, ?_⟩
    have e1 : i + 1 - 1 = i := by ring
    have e2 : i + 1 + 1 = i + 2 := by ring
    have e3 : i + 1 + 2 = i + 3 := by ring
    have e4 : i + 1 + 3 = i + 4 := by ring
    rw [e1, e2, e3, e4]
    exact hcore (d i) (d (i + 2)) (d (i + 1)) (d (i + 3)) (d (i + 4))
      (hd_nn _) (hd_nn _) (hd_nn _) (hd_nn _) (hd_nn _)
      (hd_le i) (hi_max (i + 2) (Finset.mem_univ _))
      (hi_max (i + 1) (Finset.mem_univ _)) hcmp
      (hi_max (i + 4) (Finset.mem_univ _))
      (by linarith) (by linarith)
  · push Not at hcmp
    refine ⟨i + 4, ?_⟩
    have e1 : i + 4 - 1 = i + 3 := by ring
    have e2 : i + 4 + 1 = i := (by decide : ∀ z : ZMod 5, z + 4 + 1 = z) i
    have e3 : i + 4 + 2 = i + 1 := (by decide : ∀ z : ZMod 5, z + 4 + 2 = z + 1) i
    have e4 : i + 4 + 3 = i + 2 := (by decide : ∀ z : ZMod 5, z + 4 + 3 = z + 2) i
    rw [e1, e2, e3, e4]
    have hcore_res := hcore (d i) (d (i + 3)) (d (i + 4)) (d (i + 2)) (d (i + 1))
      (hd_nn _) (hd_nn _) (hd_nn _) (hd_nn _) (hd_nn _)
      (hd_le i) (hi_max (i + 3) (Finset.mem_univ _))
      (hi_max (i + 4) (Finset.mem_univ _)) hcmp.le
      (hi_max (i + 1) (Finset.mem_univ _))
      (by linarith) (by linarith)
    linarith

end Delta5Algebra

section ShavingHelpers

variable {V : Type*} [Fintype V]

/-- Continuity of `weightedDeg G · v` as a function of `w : V → ℝ`. -/
lemma continuous_weightedDeg (G : SimpleGraph V) (v : V) :
    Continuous (fun w : V → ℝ => weightedDeg G w v) := by
  classical
  unfold weightedDeg
  refine continuous_finsetSum _ fun u _ => ?_
  by_cases h : G.Adj v u
  · simp only [if_pos h]; exact continuous_apply u
  · simp only [if_neg h]; exact continuous_const

/-- Exact change in `edgeWeight` when reducing vertex `v`'s weight by `ε`. -/
lemma edgeWeight_shave [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (v : V) (ε : ℝ) :
    edgeWeight G (fun u => if u = v then w v - ε else w u) =
    edgeWeight G w - 2 * ε * weightedDeg G w v := by
  classical
  let w' : V → ℝ := fun u => if u = v then w v - ε else w u
  change edgeWeight G w' = edgeWeight G w - 2 * ε * weightedDeg G w v
  have hdiff : edgeWeight G w - edgeWeight G w' = 2 * ε * weightedDeg G w v := by
    unfold edgeWeight
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ x : V,
        (∑ y : V, if G.Adj x y then w x * w y else 0) -
        (∑ y : V, if G.Adj x y then w' x * w' y else 0) =
        (if x = v then ε * weightedDeg G w v else 0) +
        (if G.Adj v x then ε * w x else 0) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      by_cases hxv : x = v
      · subst hxv
        rw [if_pos rfl, if_neg (G.loopless.irrefl x), add_zero]
        unfold weightedDeg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp
        · by_cases hadj : G.Adj x y
          · simp [w', hadj, hyx]; ring
          · simp [hadj]
      · rw [if_neg hxv, zero_add]
        have hsingle : ∑ y : V, ((if G.Adj x y then w x * w y else 0) -
            (if G.Adj x y then w' x * w' y else 0)) =
            (if G.Adj x v then w x * w v else 0) -
            (if G.Adj x v then w' x * w' v else 0) := by
          refine Finset.sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (Finset.mem_univ v)).elim)
          simp [w', hxv, hyv]
        rw [hsingle]
        by_cases hadj : G.Adj v x
        · rw [if_pos hadj.symm, if_pos hadj.symm, if_pos hadj]
          simp [w', hxv]; ring
        · have hadj' : ¬ G.Adj x v := fun h => hadj h.symm
          rw [if_neg hadj', if_neg hadj', if_neg hadj]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ x : V, (if x = v then ε * weightedDeg G w v else 0) = ε * weightedDeg G w v := by simp
    have hs2 : ∑ x : V, (if G.Adj v x then ε * w x else 0) = ε * weightedDeg G w v := by
      unfold weightedDeg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hs1, hs2]; ring
  linarith

/-- Reduction bound on `D2` when shaving `ε ∈ [0, w v]` from vertex `v`:
`D2 G w - (1 / 2) * ε * weightedDeg G w v ≤ D2 G w'`. -/
lemma D2_shave_ge [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (v : V) (ε : ℝ)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ w v) :
    D2 G w - (1 / 2 : ℝ) * ε * weightedDeg G w v ≤
    D2 G (fun u => if u = v then w v - ε else w u) := by
  classical
  let w' : V → ℝ := fun u => if u = v then w v - ε else w u
  change D2 G w - (1 / 2 : ℝ) * ε * weightedDeg G w v ≤ D2 G w'
  obtain ⟨f₀, hf₀⟩ := exists_optimal_coloring G w'
  -- Ensure f has badDeg_{w'}(v) ≤ (1/2) * weightedDeg G w v while keeping badEdges G w' f = D2 G w'
  let f_flip : V → Bool := fun u => if u = v then !f₀ v else f₀ u
  -- Difference in badEdges(w', f_flip) - badEdges(w', f₀)
  have hflip_diff : badEdges G w' f_flip - badEdges G w' f₀ =
      (w v - ε) * ((∑ u : V, if G.Adj v u ∧ f₀ u ≠ f₀ v then w u else 0) -
                   (∑ u : V, if G.Adj v u ∧ f₀ u = f₀ v then w u else 0)) := by
    unfold badEdges
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : V,
        (∑ y : V, if G.Adj x y ∧ f_flip x = f_flip y then w' x * w' y else 0) -
        (∑ y : V, if G.Adj x y ∧ f₀ x = f₀ y then w' x * w' y else 0) =
        (if x = v then (w v - ε) * ((∑ y : V, if G.Adj v y ∧ f₀ y ≠ f₀ v then w y else 0) -
                                    (∑ y : V, if G.Adj v y ∧ f₀ y = f₀ v then w y else 0)) else 0) +
        ((if G.Adj v x ∧ f₀ x ≠ f₀ v then (w v - ε) * w x else 0) -
         (if G.Adj v x ∧ f₀ x = f₀ v then (w v - ε) * w x else 0)) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      by_cases hxv : x = v
      · subst hxv
        rw [if_pos rfl, if_neg (fun h => G.loopless.irrefl x h.1),
            if_neg (fun h => G.loopless.irrefl x h.1), sub_zero, add_zero,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp
        · have hfx : f_flip x = !f₀ x := by simp [f_flip]
          have hfy : f_flip y = f₀ y := by simp [f_flip, hyx]
          have hne_iff : f_flip x = f_flip y ↔ f₀ y ≠ f₀ x := by
            rw [hfx, hfy]; cases f₀ x <;> cases f₀ y <;> decide
          by_cases hadj : G.Adj x y
          · by_cases heq : f₀ y = f₀ x
            · rw [if_neg (by simp [hne_iff, heq]), if_pos ⟨hadj, heq.symm⟩,
                  if_neg (by simp [heq]), if_pos ⟨hadj, heq⟩]
              simp [w', hyx]
            · rw [if_pos ⟨hadj, hne_iff.mpr heq⟩, if_neg (fun h => heq h.2.symm),
                  if_pos ⟨hadj, heq⟩, if_neg (by simp [heq])]
              simp [w', hyx]
          · simp [hadj]
      · rw [if_neg hxv, zero_add]
        have hsingle : ∑ y : V,
            ((if G.Adj x y ∧ f_flip x = f_flip y then w' x * w' y else 0) -
             (if G.Adj x y ∧ f₀ x = f₀ y then w' x * w' y else 0)) =
            (if G.Adj x v ∧ f_flip x = f_flip v then w' x * w' v else 0) -
            (if G.Adj x v ∧ f₀ x = f₀ v then w' x * w' v else 0) := by
          refine Finset.sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (Finset.mem_univ v)).elim)
          simp [f_flip, hxv, hyv]
        rw [hsingle]
        have hfx : f_flip x = f₀ x := by simp [f_flip, hxv]
        have hfv : f_flip v = !f₀ v := by simp [f_flip]
        have hne_iff : f_flip x = f_flip v ↔ f₀ x ≠ f₀ v := by
          rw [hfx, hfv]; cases f₀ x <;> cases f₀ v <;> decide
        by_cases hadj : G.Adj v x
        · by_cases heq : f₀ x = f₀ v
          · rw [if_neg (by simp [hne_iff, heq]), if_pos ⟨hadj.symm, heq⟩,
                if_neg (by simp [heq]), if_pos ⟨hadj, heq⟩]
            simp [w', hxv]; ring
          · rw [if_pos ⟨hadj.symm, hne_iff.mpr heq⟩, if_neg (by simp [heq]),
                if_pos ⟨hadj, heq⟩, if_neg (by simp [heq])]
            simp [w', hxv]; ring
        · have hadj' : ¬ G.Adj x v := fun h => hadj h.symm
          simp [hadj, hadj']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ x : V, (if x = v then (w v - ε) * ((∑ y : V, if G.Adj v y ∧ f₀ y ≠ f₀ v then w y else 0) -
        (∑ y : V, if G.Adj v y ∧ f₀ y = f₀ v then w y else 0)) else 0) =
        (w v - ε) * ((∑ y : V, if G.Adj v y ∧ f₀ y ≠ f₀ v then w y else 0) -
        (∑ y : V, if G.Adj v y ∧ f₀ y = f₀ v then w y else 0)) := by simp
    have hs2 : ∑ x : V, (if G.Adj v x ∧ f₀ x ≠ f₀ v then (w v - ε) * w x else 0) =
        (w v - ε) * ∑ x : V, if G.Adj v x ∧ f₀ x ≠ f₀ v then w x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hs3 : ∑ x : V, (if G.Adj v x ∧ f₀ x = f₀ v then (w v - ε) * w x else 0) =
        (w v - ε) * ∑ x : V, if G.Adj v x ∧ f₀ x = f₀ v then w x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hs1, hs2, hs3]; ring
  have hsum_deg_g : ∀ g : V → Bool,
      (∑ u : V, if G.Adj v u ∧ g u = g v then w u else 0) +
      (∑ u : V, if G.Adj v u ∧ g u ≠ g v then w u else 0) = weightedDeg G w v := by
    intro g
    rw [← Finset.sum_add_distrib]
    unfold weightedDeg
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : G.Adj v u <;> by_cases h2 : g u = g v <;> simp [h1, h2]
  -- Pick f ∈ {f₀, f_flip} optimal for w' with badDeg ≤ (1/2) weightedDeg G w v
  have hex_f : ∃ f : V → Bool, badEdges G w' f = D2 G w' ∧
      (∑ u : V, if G.Adj v u ∧ f u = f v then w u else 0) ≤ (1 / 2 : ℝ) * weightedDeg G w v := by
    by_cases hpos : 0 < w v - ε
    · refine ⟨f₀, hf₀, ?_⟩
      have hff : badEdges G w' f₀ ≤ badEdges G w' f_flip := by
        rw [hf₀]; exact D2_le_badEdges G w' f_flip
      have hnn := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (w v - ε) *
        ((∑ u : V, if G.Adj v u ∧ f₀ u ≠ f₀ v then w u else 0) -
         (∑ u : V, if G.Adj v u ∧ f₀ u = f₀ v then w u else 0))) hpos
      linarith [hsum_deg_g f₀]
    · have hzero : w v - ε = 0 := le_antisymm (not_lt.mp hpos) (by linarith)
      have hflip_eq : badEdges G w' f_flip = D2 G w' := by
        rw [hzero, zero_mul] at hflip_diff; linarith
      by_cases hle : (∑ u : V, if G.Adj v u ∧ f₀ u = f₀ v then w u else 0) ≤
          (1 / 2 : ℝ) * weightedDeg G w v
      · exact ⟨f₀, hf₀, hle⟩
      · refine ⟨f_flip, hflip_eq, ?_⟩
        have hswap : (∑ u : V, if G.Adj v u ∧ f_flip u = f_flip v then w u else 0) =
            (∑ u : V, if G.Adj v u ∧ f₀ u ≠ f₀ v then w u else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases huv : u = v
          · subst huv; simp
          · have hfu : f_flip u = f₀ u := by simp [f_flip, huv]
            have hfv : f_flip v = !f₀ v := by simp [f_flip]
            have hiff : f_flip u = f_flip v ↔ f₀ u ≠ f₀ v := by
              rw [hfu, hfv]; cases f₀ u <;> cases f₀ v <;> decide
            by_cases hadj : G.Adj v u
            · simp [hadj, hiff]
            · simp [hadj]
        rw [hswap]; linarith [hsum_deg_g f₀]
  obtain ⟨f, hf_eq, hf_deg⟩ := hex_f
  -- Compute badEdges G w f - badEdges G w' f = ε * badDeg(v, f)
  have hdiff_bad : badEdges G w f - badEdges G w' f =
      ε * ∑ u : V, if G.Adj v u ∧ f u = f v then w u else 0 := by
    unfold badEdges
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : V,
        (∑ y : V, if G.Adj x y ∧ f x = f y then w x * w y else 0) -
        (∑ y : V, if G.Adj x y ∧ f x = f y then w' x * w' y else 0) =
        (if x = v then ε * ∑ y : V, if G.Adj v y ∧ f y = f v then w y else 0 else 0) +
        (if G.Adj v x ∧ f x = f v then ε * w x else 0) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      by_cases hxv : x = v
      · subst hxv
        rw [if_pos rfl, if_neg (fun h => G.loopless.irrefl x h.1), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp
        · by_cases hxy : G.Adj x y ∧ f x = f y
          · have hxy' : G.Adj x y ∧ f y = f x := ⟨hxy.1, hxy.2.symm⟩
            rw [if_pos hxy, if_pos hxy, if_pos hxy']
            simp [w', hyx]; ring
          · have hxy' : ¬ (G.Adj x y ∧ f y = f x) := fun h => hxy ⟨h.1, h.2.symm⟩
            rw [if_neg hxy, if_neg hxy, if_neg hxy']; ring
      · rw [if_neg hxv, zero_add]
        have hsingle : ∑ y : V,
            ((if G.Adj x y ∧ f x = f y then w x * w y else 0) -
             (if G.Adj x y ∧ f x = f y then w' x * w' y else 0)) =
            (if G.Adj x v ∧ f x = f v then w x * w v else 0) -
            (if G.Adj x v ∧ f x = f v then w' x * w' v else 0) := by
          refine Finset.sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (Finset.mem_univ v)).elim)
          simp [w', hxv, hyv]
        rw [hsingle]
        by_cases hxv_adj : G.Adj v x ∧ f x = f v
        · have h' : G.Adj x v ∧ f x = f v := ⟨hxv_adj.1.symm, hxv_adj.2⟩
          rw [if_pos h', if_pos h', if_pos hxv_adj]
          simp [w', hxv]; ring
        · have h' : ¬ (G.Adj x v ∧ f x = f v) := fun h => hxv_adj ⟨h.1.symm, h.2⟩
          rw [if_neg h', if_neg h', if_neg hxv_adj]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ x : V, (if x = v then ε * ∑ y : V, if G.Adj v y ∧ f y = f v then w y else 0 else 0) =
        ε * ∑ y : V, if G.Adj v y ∧ f y = f v then w y else 0 := by simp
    have hs2 : ∑ x : V, (if G.Adj v x ∧ f x = f v then ε * w x else 0) =
        ε * ∑ x : V, if G.Adj v x ∧ f x = f v then w x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hs1, hs2]; ring
  have hle : D2 G w ≤ badEdges G w f := D2_le_badEdges G w f
  have hmul := mul_le_mul_of_nonneg_left hf_deg hε_nn
  linarith

end ShavingHelpers

section HighDensityReduction

/-- **High-Density Reduction Theorem**:
If `M` is a `CounterexampleMaximizer` with `edgeWeight M.G M.w ≥ 1999 / 5000` (`0.3998`),
then there exists a normalized nonnegative weight `w_hat` on `M.V` with
`edgeWeight M.G w_hat ≥ 2001 / 5000` (`0.4002`) and `D2 M.G w_hat > 97 / 2500` (`0.0388`).
(Case A is completely eliminated via `weighted_haggkvist` + `c5_cubic_sos`; Case B produces `w_hat`.) -/
theorem high_density_reduction (M : CounterexampleMaximizer)
    (hrho : (1999 / 5000 : ℝ) ≤ edgeWeight M.G M.w) :
    ∃ w_hat : M.V → ℝ,
      (∀ v, 0 ≤ w_hat v) ∧
      totalWeight w_hat = 1 ∧
      (2001 / 5000 : ℝ) ≤ edgeWeight M.G w_hat ∧
      (97 / 2500 : ℝ) < D2 M.G w_hat := by
  classical
  let c : ℝ := 47 / 125
  let W0 : ℝ := 99 / 100
  -- Compact feasible set K of shaved weightings
  let K : Set (M.V → ℝ) := { w' |
    (∀ v, 0 ≤ w' v ∧ w' v ≤ M.w v) ∧
    W0 ≤ totalWeight w' ∧
    (∀ v, (M.w v - w' v) * (weightedDeg M.G w' v - c) ≤ 0) ∧
    edgeWeight M.G M.w - 2 * c * (1 - totalWeight w') ≤ edgeWeight M.G w' ∧
    D2 M.G M.w - (c / 2) * (1 - totalWeight w') ≤ D2 M.G w' }
  have hK_nonempty : K.Nonempty := by
    refine ⟨M.w, fun v => ⟨(M.w_pos v).le, le_rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [M.w_sum]; norm_num [W0]
    · intro v; simp
    · rw [M.w_sum]; simp
    · rw [M.w_sum]; simp
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.univ.pi fun v : M.V => Set.Icc (0 : ℝ) (M.w v)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : K ⊆ Set.univ.pi fun v : M.V => Set.Icc (0 : ℝ) (M.w v) := by
      intro w' hw' v _; exact hw'.1 v
    have hclosed : IsClosed K := by
      have h1 : IsClosed {w' : M.V → ℝ | ∀ v, 0 ≤ w' v ∧ w' v ≤ M.w v} := by
        have : {w' : M.V → ℝ | ∀ v, 0 ≤ w' v ∧ w' v ≤ M.w v} =
            ⋂ v : M.V, ({w' | 0 ≤ w' v} ∩ {w' | w' v ≤ M.w v}) := by ext; simp
        rw [this]
        exact isClosed_iInter fun v =>
          (isClosed_le continuous_const (continuous_apply v)).inter
          (isClosed_le (continuous_apply v) continuous_const)
      have h2 : IsClosed {w' : M.V → ℝ | W0 ≤ totalWeight w'} :=
        isClosed_le continuous_const continuous_totalWeight
      have h3 : IsClosed {w' : M.V → ℝ | ∀ v, (M.w v - w' v) * (weightedDeg M.G w' v - c) ≤ 0} := by
        have : {w' : M.V → ℝ | ∀ v, (M.w v - w' v) * (weightedDeg M.G w' v - c) ≤ 0} =
            ⋂ v : M.V, {w' | (M.w v - w' v) * (weightedDeg M.G w' v - c) ≤ 0} := by ext; simp
        rw [this]
        exact isClosed_iInter fun v =>
          isClosed_le ((continuous_const.sub (continuous_apply v)).mul
            ((continuous_weightedDeg M.G v).sub continuous_const)) continuous_const
      have h4 : IsClosed {w' : M.V → ℝ | edgeWeight M.G M.w - 2 * c * (1 - totalWeight w') ≤ edgeWeight M.G w'} :=
        isClosed_le (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_totalWeight)))
          (continuous_edgeWeight M.G)
      have h5 : IsClosed {w' : M.V → ℝ | D2 M.G M.w - (c / 2) * (1 - totalWeight w') ≤ D2 M.G w'} :=
        isClosed_le (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_totalWeight)))
          (continuous_D2 M.G)
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    exact hbox.of_isClosed_subset hclosed hsub
  -- Minimize totalWeight on K
  obtain ⟨w', hw'_mem, hw'_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty continuous_totalWeight.continuousOn
  rcases hw'_mem with ⟨hw'_bnd, hw'_W0, hw'_shav, hw'_E, hw'_D2⟩
  let W := totalWeight w'
  let μ := 1 - W
  have hW_le1 : W ≤ 1 := by
    calc W = ∑ v : M.V, w' v := rfl
      _ ≤ ∑ v : M.V, M.w v := Finset.sum_le_sum fun v _ => (hw'_bnd v).2
      _ = 1 := M.w_sum
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ_le : μ ≤ 1 / 100 := by dsimp [μ, W0] at *; linarith
  -- Case split: W = W0 (Case B) vs W > W0 (Case A)
  by_cases hcaseB : W = W0
  · -- CASE B: W = 99/100; normalize w_hat = (100/99) * w'
    refine ⟨fun v => (100 / 99 : ℝ) * w' v, ?_, ?_, ?_, ?_⟩
    · intro v; exact mul_nonneg (by norm_num) (hw'_bnd v).1
    · rw [totalWeight_smul]; change (100 / 99 : ℝ) * W = 1; rw [hcaseB]; norm_num [W0]
    · rw [edgeWeight_smul]
      have hE' : (1999 / 5000 : ℝ) - 2 * (47 / 125) * (1 / 100) ≤ edgeWeight M.G w' := by
        have h1 : 1 - totalWeight w' = 1 / 100 := by change 1 - W = 1 / 100; rw [hcaseB]; norm_num [W0]
        rw [h1] at hw'_E
        dsimp [c] at hw'_E
        linarith
      linarith
    · rw [D2_smul]
      have hD2' : (1 / 25 : ℝ) - ((47 / 125) / 2) * (1 / 100) < D2 M.G w' := by
        have h1 : 1 - totalWeight w' = 1 / 100 := by change 1 - W = 1 / 100; rw [hcaseB]; norm_num [W0]
        rw [h1] at hw'_D2
        dsimp [c] at hw'_D2
        linarith [M.γ_eq, M.γ_gt]
      linarith
  · -- CASE A: W > W0 = 99/100; derive False!
    exfalso
    have hW_gt : W0 < W := lt_of_le_of_ne hw'_W0 (Ne.symm hcaseB)
    have hW_pos : 0 < W := by dsimp [W0] at hW_gt; linarith
    -- Step A1: Every v with w' v > 0 has weightedDeg M.G w' v > c = 47/125
    have hdeg_pos : ∀ v : M.V, 0 < w' v → c < weightedDeg M.G w' v := by
      intro v hv_pos
      by_contra hle
      push Not at hle
      let ε := min (w' v) (W - W0)
      have hε_pos : 0 < ε := lt_min hv_pos (by linarith)
      have hε_le_w : ε ≤ w' v := min_le_left _ _
      have hε_le_W : ε ≤ W - W0 := min_le_right _ _
      let w'' : M.V → ℝ := fun u => if u = v then w' v - ε else w' u
      have hW'' : totalWeight w'' = W - ε := by
        have hsub : totalWeight w' - totalWeight w'' = ε := by
          unfold totalWeight
          rw [← Finset.sum_sub_distrib]
          have : ∀ u : M.V, w' u - w'' u = if u = v then ε else 0 := fun u => by
            dsimp [w'']; split_ifs with h
            · subst h; ring
            · ring
          simp [this]
        change W - totalWeight w'' = ε at hsub
        linarith
      have hw''_mem : w'' ∈ K := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro u; dsimp [w'']; split_ifs with h
          · subst h; exact ⟨by linarith, by linarith [(hw'_bnd u).2]⟩
          · exact hw'_bnd u
        · rw [hW'']; linarith
        · intro u
          have hdeg_le : weightedDeg M.G w'' u ≤ weightedDeg M.G w' u := by
            unfold weightedDeg
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · dsimp [w'']; split_ifs with hxv
              · subst hxv; linarith
              · exact le_rfl
            · exact le_rfl
          by_cases huv : u = v
          · subst huv
            have hdeg_eq : weightedDeg M.G w'' u ≤ c := hdeg_le.trans hle
            exact mul_nonpos_of_nonneg_of_nonpos (by dsimp [w'']; simp; linarith [(hw'_bnd u).2]) (by linarith)
          · have hu_eq : w'' u = w' u := by simp [w'', huv]
            rw [hu_eq]
            by_cases heq : w' u = M.w u
            · rw [heq, sub_self, zero_mul]
            · have hpos_diff : 0 < M.w u - w' u := lt_of_le_of_ne (by linarith [(hw'_bnd u).2]) (by intro h; apply heq; linarith)
              have hdu : weightedDeg M.G w' u - c ≤ 0 := nonpos_of_mul_nonpos_right (hw'_shav u) hpos_diff
              exact mul_nonpos_of_nonneg_of_nonpos hpos_diff.le (by linarith)
        · rw [edgeWeight_shave, hW'']
          have : 2 * ε * weightedDeg M.G w' v ≤ 2 * c * ε := by nlinarith only [hle, hε_pos]
          change edgeWeight M.G M.w - 2 * c * (1 - W) ≤ edgeWeight M.G w' at hw'_E
          linarith only [this, hw'_E]
        · have hsh := D2_shave_ge M.G w' v ε hε_pos.le hε_le_w
          rw [hW'']
          have hmul : ε * weightedDeg M.G w' v ≤ ε * c := mul_le_mul_of_nonneg_left hle hε_pos.le
          have : (1 / 2 : ℝ) * ε * weightedDeg M.G w' v ≤ (c / 2) * ε := by
            calc (1 / 2 : ℝ) * ε * weightedDeg M.G w' v = (1 / 2 : ℝ) * (ε * weightedDeg M.G w' v) := by ring
              _ ≤ (1 / 2 : ℝ) * (ε * c) := mul_le_mul_of_nonneg_left hmul (by norm_num)
              _ = (c / 2) * ε := by ring
          change D2 M.G M.w - (c / 2) * (1 - W) ≤ D2 M.G w' at hw'_D2
          linarith only [hsh, this, hw'_D2]
      have hmin_le : W ≤ totalWeight w'' := hw'_min hw''_mem
      linarith
    -- Step A2: Hence every v has EITHER w' v = M.w v (v ∈ S) OR w' v = 0 (v ∈ R) with weightedDeg w' v ≤ c!
    have hdichot : ∀ v : M.V, w' v = M.w v ∨ (w' v = 0 ∧ weightedDeg M.G w' v ≤ c) := by
      intro v
      by_cases hpos : 0 < w' v
      · left
        have hgt := hdeg_pos v hpos
        by_contra hne
        have hdiff_pos : 0 < M.w v - w' v := lt_of_le_of_ne (by linarith [(hw'_bnd v).2]) (by intro h; apply hne; linarith)
        have : 0 < (M.w v - w' v) * (weightedDeg M.G w' v - c) := mul_pos hdiff_pos (by linarith)
        linarith [hw'_shav v]
      · right
        have h0 : w' v = 0 := le_antisymm (not_lt.mp hpos) (hw'_bnd v).1
        have hdiff_pos : 0 < M.w v - w' v := by rw [h0, sub_zero]; exact M.w_pos v
        have hle : weightedDeg M.G w' v - c ≤ 0 := nonpos_of_mul_nonpos_right (hw'_shav v) hdiff_pos
        exact ⟨h0, by linarith⟩
    -- Define S = {v | 0 < w' v} and apply weighted_haggkvist on G|_S with hat_w = w'/W
    let S_set : Finset M.V := Finset.univ.filter (fun v => 0 < w' v)
    let R_set : Finset M.V := Finset.univ \ S_set
    have hS_eq : ∀ v ∈ S_set, w' v = M.w v := fun v hv => by
      have hpos : 0 < w' v := (Finset.mem_filter.mp hv).2
      rcases hdichot v with h | ⟨h0, _⟩
      · exact h
      · linarith
    have hR_zero : ∀ v ∈ R_set, w' v = 0 := fun v hv => by
      have hnot : ¬ (0 < w' v) := by
        simp only [R_set, S_set, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hv
        exact hv
      exact le_antisymm (not_lt.mp hnot) (hw'_bnd v).1
    have hR_deg : ∀ v ∈ R_set, weightedDeg M.G w' v ≤ c := fun v hv => by
      have h0 := hR_zero v hv
      rcases hdichot v with h | ⟨_, hle⟩
      · linarith [M.w_pos v]
      · exact hle
    have hdisj_SR : Disjoint S_set R_set := Finset.disjoint_sdiff
    have hunion_SR : S_set ∪ R_set = Finset.univ := by ext v; simp [R_set]
    have hW_S : ∑ v ∈ S_set, M.w v = W := by
      have h1 : ∑ v ∈ S_set, M.w v = ∑ v ∈ S_set, w' v := Finset.sum_congr rfl fun v hv => (hS_eq v hv).symm
      rw [h1]
      have h2 : ∑ v ∈ R_set, w' v = 0 := Finset.sum_eq_zero fun v hv => hR_zero v hv
      have h3 : (∑ v ∈ S_set, w' v) + (∑ v ∈ R_set, w' v) = W := by
        rw [← Finset.sum_union hdisj_SR, hunion_SR]; rfl
      linarith
    have hμ_R : ∑ v ∈ R_set, M.w v = μ := by
      have h3 : (∑ v ∈ S_set, M.w v) + (∑ v ∈ R_set, M.w v) = 1 := by
        rw [← Finset.sum_union hdisj_SR, hunion_SR]; exact M.w_sum
      dsimp [μ]; linarith
    -- Induce graph on Subtype S_sub = {v : M.V // 0 < w' v}
    let S_sub := {v : M.V // 0 < w' v}
    let GS : SimpleGraph S_sub := M.G.induce {v : M.V | 0 < w' v}
    let wS : S_sub → ℝ := fun v => w' v.1 / W
    have hGS_cf : GS.CliqueFree 3 := by
      rw [cliqueFree_three_iff]
      intro a b d hab hbd had
      exact (cliqueFree_three_iff M.G).mp M.cf a.1 b.1 d.1 hab hbd had
    have hwS_nn : ∀ v : S_sub, 0 ≤ wS v := fun v => div_nonneg (hw'_bnd v.1).1 hW_pos.le
    have hwS_sum : totalWeight wS = 1 := by
      unfold totalWeight
      dsimp [wS]
      rw [← Finset.sum_div]
      have hsum_sub : ∑ v : S_sub, w' v.1 = W := by
        have h1 : ∑ v ∈ S_set, w' v = W := by
          have h2 : ∑ v ∈ R_set, w' v = 0 := Finset.sum_eq_zero fun v hv => hR_zero v hv
          have h3 : (∑ v ∈ S_set, w' v) + (∑ v ∈ R_set, w' v) = W := by
            rw [← Finset.sum_union hdisj_SR, hunion_SR]; rfl
          linarith
        rw [← h1]
        refine Finset.sum_bij (fun (v : S_sub) _ => v.1) ?_ ?_ ?_ ?_
        · intro v _; simp [S_set, v.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv; simp only [S_set, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_sub, div_self hW_pos.ne']
    have hwS_deg : ∀ v : S_sub, (3 / 8 : ℝ) < weightedDeg GS wS v := by
      intro v
      have hdeg_eq : weightedDeg GS wS v = weightedDeg M.G w' v.1 / W := by
        unfold weightedDeg
        dsimp [wS]
        trans (∑ u : S_sub, (if GS.Adj v u then w' u.1 else 0) / W)
        · exact Finset.sum_congr rfl fun u _ => by by_cases h : GS.Adj v u <;> simp [h]
        rw [← Finset.sum_div]
        congr 1
        have hsplit : ∑ u : M.V, (if M.G.Adj v.1 u then w' u else 0) =
            ∑ u ∈ S_set, (if M.G.Adj v.1 u then w' u else 0) := by
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ u ∈ R_set, (if M.G.Adj v.1 u then w' u else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => by simp [hR_zero u hu]
          linarith
        rw [hsplit]
        refine Finset.sum_bij (fun (u : S_sub) _ => u.1) ?_ ?_ ?_ ?_
        · intro u _; simp [S_set, u.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro u hu; simp only [S_set, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      rw [hdeg_eq, lt_div_iff₀ hW_pos]
      have hgt := hdeg_pos v.1 v.2
      dsimp [c] at hgt
      nlinarith
    -- Apply Weighted Häggkvist to (GS, wS)!
    obtain ⟨φS, hφS⟩ := weighted_haggkvist GS wS hGS_cf hwS_nn hwS_sum hwS_deg
    -- Define the 5 parts P k ⊆ S_set and their weights x k, hat_x k
    let P : ZMod 5 → Finset M.V := fun k =>
      Finset.univ.filter fun v => ∃ h : 0 < w' v, φS ⟨v, h⟩ = k
    have hP_sub : ∀ k, P k ⊆ S_set := fun k v hv => by
      simp only [P, S_set, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.1
    have hP_disj : ∀ i j : ZMod 5, i ≠ j → Disjoint (P i) (P j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      rcases hvi with ⟨h1, e1⟩; rcases hvj with ⟨h2, e2⟩
      exact hij (e1.symm.trans e2)
    have hP_union : (Finset.univ : Finset (ZMod 5)).biUnion P = S_set := by
      ext v
      simp only [P, S_set, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro h; exact ⟨φS ⟨v, h⟩, h, rfl⟩
    have hP_adj : ∀ {u v : M.V} {i j : ZMod 5}, u ∈ P i → v ∈ P j → M.G.Adj u v →
        j = i + 1 ∨ j = i - 1 := by
      intro u v i j hui hvj huv
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hui hvj
      rcases hui with ⟨hu, eu⟩; rcases hvj with ⟨hv, ev⟩
      have hadj : GS.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have h := hφS ⟨u, hu⟩ ⟨v, hv⟩ hadj
      rw [eu, ev] at h; exact h
    let x : ZMod 5 → ℝ := fun k => ∑ v ∈ P k, w' v
    let hx : ZMod 5 → ℝ := fun k => x k / W
    have hx_nn : ∀ k, 0 ≤ hx k := fun k =>
      div_nonneg (Finset.sum_nonneg fun v _ => (hw'_bnd v).1) hW_pos.le
    have hx_sum_x : ∑ k : ZMod 5, x k = W := by
      have h1 : ∑ k : ZMod 5, x k = ∑ v ∈ S_set, w' v := by
        rw [← hP_union, Finset.sum_biUnion (fun i _ j _ hij => hP_disj i j hij)]
      rw [h1]
      have h2 : ∑ v ∈ R_set, w' v = 0 := Finset.sum_eq_zero fun v hv => hR_zero v hv
      have h3 : (∑ v ∈ S_set, w' v) + (∑ v ∈ R_set, w' v) = W := by
        rw [← Finset.sum_union hdisj_SR, hunion_SR]; rfl
      linarith
    have hx_sum : ∑ k : ZMod 5, hx k = 1 := by
      dsimp [hx]; rw [← Finset.sum_div, hx_sum_x, div_self hW_pos.ne']
    -- Define the 5 base colorings g_k on S_set: true iff φS v ∈ {k, k+1, k+3}
    let colS : ZMod 5 → ZMod 5 → Bool := fun k m =>
      decide (m = k ∨ m = k + 1 ∨ m = k + 3)
    -- Step A3: For every k, badEdges M.G w' (gk) ≤ x k * x (k + 1), hence D2 M.G w' ≤ x k * x (k + 1)
    have hbad_gk_le : ∀ k : ZMod 5,
        badEdges M.G w' (fun v => if h : 0 < w' v then colS k (φS ⟨v, h⟩) else false) ≤ x k * x (k + 1) := by
      intro k
      let gk : M.V → Bool := fun v => if h : 0 < w' v then colS k (φS ⟨v, h⟩) else false
      change badEdges M.G w' gk ≤ x k * x (k + 1)
      unfold badEdges
      -- Restrict double sum to S_set × S_set and decompose into P i × P j
      have hS2 : ∑ u : M.V, ∑ v : M.V, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) =
          ∑ i : ZMod 5, ∑ j : ZMod 5, ∑ u ∈ P i, ∑ v ∈ P j,
            (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) := by
        have h1 : ∀ u : M.V, ∑ v : M.V, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) =
            ∑ v ∈ S_set, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) := by
          intro u
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ v ∈ R_set, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hR_zero v hv]
          linarith
        simp_rw [h1]
        have h2 : ∑ u : M.V, ∑ v ∈ S_set, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) =
            ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) := by
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by simp [hR_zero u hu]
          linarith
        rw [h2, ← hP_union, Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      rw [hS2]
      -- Only adjacent pairs (i, j) with colS k i = colS k j are (k, k+1) and (k+1, k)
      have hpair_only : ∀ i j : ZMod 5,
          (j = i + 1 ∨ j = i - 1) → colS k i = colS k j →
          (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k) := by
        have hall : ∀ k0 i0 j0 : ZMod 5,
            (j0 = i0 + 1 ∨ j0 = i0 - 1) → colS k0 i0 = colS k0 j0 →
            (i0 = k0 ∧ j0 = k0 + 1) ∨ (i0 = k0 + 1 ∧ j0 = k0) := by decide
        exact hall k
      have hblock_le : ∀ i j : ZMod 5,
          ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) ≤
          if (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k) then x i * x j else 0 := by
        intro i j
        by_cases hgood : (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k)
        · rw [if_pos hgood]
          calc ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0)
              ≤ ∑ u ∈ P i, ∑ v ∈ P j, w' u * w' v := by
                refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (hw'_bnd u).1 (hw'_bnd v).1
            _ = x i * x j := by
                dsimp [x]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        · rw [if_neg hgood]
          have h0 : ∀ u ∈ P i, ∀ v ∈ P j, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) = 0 := by
            intro u hu v hv
            rw [if_neg]
            rintro ⟨hadj, hcol⟩
            have hadj_ij := hP_adj hu hv hadj
            have hgu : gk u = colS k i := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rcases hu with ⟨hup, eup⟩; simp [gk, hup, eup]
            have hgv : gk v = colS k j := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              rcases hv with ⟨hvp, evp⟩; simp [gk, hvp, evp]
            rw [hgu, hgv] at hcol
            exact hgood (hpair_only i j hadj_ij hcol)
          have hsum0 : ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v ∧ gk u = gk v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => h0 u hu v hv
          linarith
      have htot_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hblock_le i j
      have hsum_eval : ∑ i : ZMod 5, ∑ j : ZMod 5,
          (if (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k) then x i * x j else 0) =
          2 * (x k * x (k + 1)) := by
        have hne : k ≠ k + 1 := (by decide : ∀ z : ZMod 5, z ≠ z + 1) k
        have hinner : ∀ i : ZMod 5,
            ∑ j : ZMod 5, (if (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k) then x i * x j else 0) =
            (if i = k then x k * x (k + 1) else 0) + (if i = k + 1 then x (k + 1) * x k else 0) := by
          intro i
          by_cases hik : i = k
          · subst hik
            have hiff : ∀ j : ZMod 5, ((i = i ∧ j = i + 1) ∨ (i = i + 1 ∧ j = i)) ↔ j = i + 1 := fun j => by
              simp [hne]
            have hrew : ∑ j : ZMod 5, (if (i = i ∧ j = i + 1) ∨ (i = i + 1 ∧ j = i) then x i * x j else 0) =
                ∑ j : ZMod 5, (if j = i + 1 then x i * x j else 0) :=
              Finset.sum_congr rfl fun j _ => if_congr (hiff j) rfl rfl
            rw [hrew, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos rfl, if_neg hne, add_zero]
          · by_cases hik1 : i = k + 1
            · subst hik1
              have hne' : k + 1 ≠ k := hne.symm
              have hiff : ∀ j : ZMod 5, ((k + 1 = k ∧ j = k + 1) ∨ (k + 1 = k + 1 ∧ j = k)) ↔ j = k := fun j => by
                simp [hne']
              have hrew : ∑ j : ZMod 5, (if (k + 1 = k ∧ j = k + 1) ∨ (k + 1 = k + 1 ∧ j = k) then x (k + 1) * x j else 0) =
                  ∑ j : ZMod 5, (if j = k then x (k + 1) * x j else 0) :=
                Finset.sum_congr rfl fun j _ => if_congr (hiff j) rfl rfl
              rw [hrew, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_neg hne', if_pos rfl, zero_add]
            · simp [hik, hik1]
        simp_rw [hinner, Finset.sum_add_distrib]
        simp; ring
      linarith
    have hD2_le_xx : ∀ k : ZMod 5, D2 M.G w' ≤ x k * x (k + 1) := fun k =>
      (D2_le_badEdges M.G w' _).trans (hbad_gk_le k)
    -- Step A4: Lower bound hx k * hx (k + 1) ≥ 97 / 2500
    have hhx_prod_ge : ∀ k : ZMod 5, (97 / 2500 : ℝ) ≤ hx k * hx (k + 1) := by
      intro k
      have h1 : (1 / 25 : ℝ) - (c / 2) * μ < D2 M.G w' := by
        change D2 M.G M.w - (c / 2) * μ ≤ D2 M.G w' at hw'_D2
        linarith only [hw'_D2, M.γ_eq, M.γ_gt]
      have h2 : (97 / 2500 : ℝ) * W ^ 2 ≤ (1 / 25 : ℝ) - (c / 2) * μ := by
        -- Concave quadratic on μ ∈ [0, 1/100]
        have hid_g : ((1 / 25 : ℝ) - (c / 2) * μ) - (97 / 2500 : ℝ) * (1 - μ) ^ 2 =
            (97 / 2500 : ℝ) * μ * (1 / 100 - μ) +
            (3 / 2500 : ℝ) * (1 - 100 * μ) +
            (2303 / 25000000 : ℝ) * (100 * μ) := by dsimp [c]; ring
        have hW_eq : W = 1 - μ := by dsimp [μ]; ring
        rw [hW_eq]
        have t1 : 0 ≤ (97 / 2500 : ℝ) * μ * (1 / 100 - μ) := by nlinarith only [hμ_nn, hμ_le]
        linarith only [hid_g, t1, hμ_nn, hμ_le]
      have h3 : (97 / 2500 : ℝ) * W ^ 2 ≤ x k * x (k + 1) := by linarith only [h1, h2, hD2_le_xx k]
      dsimp [hx]
      rw [div_mul_div_comm, ← sq, le_div_iff₀ (sq_pos_of_pos hW_pos)]
      exact h3
    -- Step A5: Upper bound 2 * ∑ k, hx k * hx (k + 1) ≤ 10001 / 25000, hence μ ≤ 3/550 and missing edge bound!
    have h2S_le := c5_adj_sum_le hx hx_nn hx_sum hhx_prod_ge
    -- Exact missing-edge decomposition of edgeWeight M.G w'
    have hE_miss : edgeWeight M.G w' +
        ∑ k : ZMod 5, ∑ u ∈ P k, ∑ v ∈ P (k + 1), (if ¬ M.G.Adj u v then 2 * (w' u * w' v) else 0) =
        2 * ∑ k : ZMod 5, x k * x (k + 1) := by
      -- Restrict edgeWeight M.G w' to S_set × S_set and decompose over P i × P j
      have hE_S : edgeWeight M.G w' =
          ∑ i : ZMod 5, ∑ j : ZMod 5, ∑ u ∈ P i, ∑ v ∈ P j,
            (if M.G.Adj u v then w' u * w' v else 0) := by
        unfold edgeWeight
        have h1 : ∀ u : M.V, ∑ v : M.V, (if M.G.Adj u v then w' u * w' v else 0) =
            ∑ v ∈ S_set, (if M.G.Adj u v then w' u * w' v else 0) := by
          intro u
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ v ∈ R_set, (if M.G.Adj u v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hR_zero v hv]
          linarith
        simp_rw [h1]
        have h2 : ∑ u : M.V, ∑ v ∈ S_set, (if M.G.Adj u v then w' u * w' v else 0) =
            ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v then w' u * w' v else 0) := by
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by simp [hR_zero u hu]
          linarith
        rw [h2, ← hP_union, Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      -- Only j = i + 1 or j = i - 1 can have edges!
      have hE_adj : edgeWeight M.G w' =
          2 * ∑ k : ZMod 5, ∑ u ∈ P k, ∑ v ∈ P (k + 1), (if M.G.Adj u v then w' u * w' v else 0) := by
        rw [hE_S]
        have hinner : ∀ i : ZMod 5,
            ∑ j : ZMod 5, ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v then w' u * w' v else 0) =
            (∑ u ∈ P i, ∑ v ∈ P (i + 1), (if M.G.Adj u v then w' u * w' v else 0)) +
            (∑ u ∈ P i, ∑ v ∈ P (i - 1), (if M.G.Adj u v then w' u * w' v else 0)) := by
          intro i
          have hne : i + 1 ≠ i - 1 := (by decide : ∀ z : ZMod 5, z + 1 ≠ z - 1) i
          have hsub : ∑ j : ZMod 5, ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v then w' u * w' v else 0) =
              ∑ j ∈ ({i + 1, i - 1} : Finset (ZMod 5)),
                ∑ u ∈ P i, ∑ v ∈ P j, (if M.G.Adj u v then w' u * w' v else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
            rw [if_neg]
            intro hadj
            rcases hP_adj hu hv hadj with h | h
            · exact hj.1 h
            · exact hj.2 h
          rw [hsub, Finset.sum_pair hne]
        simp_rw [hinner, Finset.sum_add_distrib]
        -- Reindex second sum by k = i - 1 (so i = k + 1) and swap u, v
        have hswap_sum : ∑ i : ZMod 5, ∑ u ∈ P i, ∑ v ∈ P (i - 1), (if M.G.Adj u v then w' u * w' v else 0) =
            ∑ k : ZMod 5, ∑ u ∈ P k, ∑ v ∈ P (k + 1), (if M.G.Adj u v then w' u * w' v else 0) := by
          have hperm := Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5))
            (fun k => ∑ u ∈ P k, ∑ v ∈ P (k + 1), (if M.G.Adj u v then w' u * w' v else 0))
            (fun i => ∑ u ∈ P i, ∑ v ∈ P (i - 1), (if M.G.Adj u v then w' u * w' v else 0))
            (fun k => by
              change (∑ u ∈ P k, ∑ v ∈ P (k + 1), if M.G.Adj u v then w' u * w' v else 0) =
                ∑ u ∈ P (k + 1), ∑ v ∈ P (k + 1 - 1), if M.G.Adj u v then w' u * w' v else 0
              rw [add_sub_cancel_right, Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
              by_cases hadj : M.G.Adj v u
              · rw [if_pos hadj, if_pos hadj.symm]; ring
              · rw [if_neg hadj, if_neg (fun h => hadj h.symm)])
          exact hperm.symm
        rw [hswap_sum]; ring
      rw [hE_adj, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hxx : 2 * (x k * x (k + 1)) = ∑ u ∈ P k, ∑ v ∈ P (k + 1), 2 * (w' u * w' v) := by
        dsimp [x]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hxx]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : M.G.Adj u v <;> simp [hadj]
    have hsum_x_le : 2 * ∑ k : ZMod 5, x k * x (k + 1) ≤ (10001 / 25000 : ℝ) * W ^ 2 := by
      have hscale : ∑ k : ZMod 5, x k * x (k + 1) = W ^ 2 * ∑ k : ZMod 5, hx k * hx (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [hx]; field_simp [hW_pos.ne']
      rw [hscale]
      nlinarith only [h2S_le, sq_nonneg W]
    have hmiss_nn : 0 ≤ ∑ k : ZMod 5, ∑ u ∈ P k, ∑ v ∈ P (k + 1),
        (if ¬ M.G.Adj u v then 2 * (w' u * w' v) else 0) :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        by_cases hadj : M.G.Adj u v
        · rw [if_neg (not_not.mpr hadj)]
        · rw [if_pos hadj]
          exact mul_nonneg (by norm_num) (mul_nonneg (hw'_bnd u).1 (hw'_bnd v).1)
    have hE_low : (1999 / 5000 : ℝ) - 2 * c * μ ≤ edgeWeight M.G w' := by
      change edgeWeight M.G M.w - 2 * c * μ ≤ edgeWeight M.G w' at hw'_E
      exact (sub_le_sub_right hrho (2 * c * μ)).trans hw'_E
    have hmiss_le : ∑ k : ZMod 5, ∑ u ∈ P k, ∑ v ∈ P (k + 1),
        (if ¬ M.G.Adj u v then 2 * (w' u * w' v) else 0) ≤ 3 / 12500 := by
      have hW_eq : W = 1 - μ := by dsimp [μ]; ring
      have hdiff_le : (10001 / 25000 : ℝ) * (1 - μ) ^ 2 - ((1999 / 5000 : ℝ) - 2 * c * μ) ≤
          3 / 12500 - (11 / 250 : ℝ) * μ := by
        dsimp [c]; nlinarith only [hμ_nn, hμ_le]
      rw [hW_eq] at hsum_x_le
      linarith only [hE_miss, hsum_x_le, hE_low, hdiff_le, hμ_nn]
    have hμ_hi : μ ≤ 3 / 550 := by
      have hW_eq : W = 1 - μ := by dsimp [μ]; ring
      have hdiff_le : (10001 / 25000 : ℝ) * (1 - μ) ^ 2 - ((1999 / 5000 : ℝ) - 2 * c * μ) ≤
          3 / 12500 - (11 / 250 : ℝ) * μ := by
        dsimp [c]; nlinarith only [hμ_nn, hμ_le]
      rw [hW_eq] at hsum_x_le
      linarith only [hE_miss, hmiss_nn, hsum_x_le, hE_low, hdiff_le]
    -- Step A6: Bounds on hx k and λ k = (1 - hx k - hx (k + 1)) / 3
    have hhx_pair_ge : ∀ k : ZMod 5, (1969 / 5000 : ℝ) ≤ hx k + hx (k + 1) := by
      intro k
      have hsq : (hx k + hx (k + 1)) ^ 2 ≥ 4 * (hx k * hx (k + 1)) := by
        nlinarith only [sq_nonneg (hx k - hx (k + 1))]
      have hprod := hhx_prod_ge k
      have hnn_sum : 0 ≤ hx k + hx (k + 1) := add_nonneg (hx_nn _) (hx_nn _)
      by_contra hlt
      push Not at hlt
      nlinarith only [hlt, hsq, hprod, hnn_sum]
    have hx_part_le : ∀ k : ZMod 5, x k ≤ 531 / 2500 := by
      intro k
      have hfull := zmod5_sum_shift hx k
      have h1 := hhx_pair_ge (k + 1)
      have h2 := hhx_pair_ge (k + 3)
      have e1 : k + 1 + 1 = k + 2 := by ring
      have e2 : k + 3 + 1 = k + 4 := by ring
      rw [e1] at h1; rw [e2] at h2
      have hhx_le : hx k ≤ 531 / 2500 := by linarith only [hfull, hx_sum, h1, h2]
      have hx_eq : x k = W * hx k := by dsimp [hx]; field_simp [hW_pos.ne']
      rw [hx_eq]
      nlinarith only [hx_nn k, hhx_le, hW_le1]
    let lam : ZMod 5 → ℝ := fun k => (1 - hx k - hx (k + 1)) / 3
    have hlam_nn : ∀ k, 0 ≤ lam k := by
      intro k
      have hfull := zmod5_sum_shift hx k
      dsimp [lam]
      linarith [hx_nn (k + 2), hx_nn (k + 3), hx_nn (k + 4)]
    have hlam_sum : ∑ k : ZMod 5, lam k = 1 := by
      have h1 : ∑ k : ZMod 5, lam k = (∑ _k : ZMod 5, (1 : ℝ) - ∑ k : ZMod 5, hx k - ∑ k : ZMod 5, hx (k + 1)) / 3 := by
        dsimp [lam]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hshift : ∑ k : ZMod 5, hx (k + 1) = ∑ k : ZMod 5, hx k :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) (fun k => hx (k + 1)) hx (fun _ => rfl)
      rw [h1, hshift, hx_sum]
      norm_num
    have hlam_le : ∀ k, lam k ≤ 3031 / 15000 := fun k => by
      dsimp [lam]; linarith [hhx_pair_ge k]
    -- Step A7: For every u ∈ R_set, assign class j(u) ∈ ZMod 5 via residual_vertex_class_bound
    let dR : M.V → ZMod 5 → ℝ := fun u k => ∑ v ∈ P k, if M.G.Adj u v then w' v else 0
    have hdR_bound : ∀ u ∈ R_set, ∃ j : ZMod 5,
        dR u (j - 1) + dR u (j + 1) + 3 * (dR u j + dR u (j + 2) + dR u (j + 3)) ≤ 379 / 1000 := by
      intro u hu
      refine residual_vertex_class_bound (dR u) ?_ ?_ ?_ ?_
      · intro k; exact Finset.sum_nonneg fun v _ => by split_ifs; exact (hw'_bnd v).1; exact le_rfl
      · intro k
        have hle_x : dR u k ≤ x k := Finset.sum_le_sum fun v _ => by
          split_ifs; exact le_rfl; exact (hw'_bnd v).1
        exact hle_x.trans (hx_part_le k)
      · have hsum_d : ∑ k : ZMod 5, dR u k = weightedDeg M.G w' u := by
          dsimp [dR]
          rw [← Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab), hP_union]
          unfold weightedDeg
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have h0 : ∑ v ∈ R_set, (if M.G.Adj u v then w' v else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hR_zero v hv]
          linarith
        rw [hsum_d]; exact hR_deg u hu
      · -- By triangle-freeness, every (a, b) ∈ (N(u)∩P k) × (N(u)∩P(k+1)) is a non-edge!
        have h2d : 2 * ∑ k : ZMod 5, dR u k * dR u (k + 1) ≤
            ∑ k : ZMod 5, ∑ a ∈ P k, ∑ b ∈ P (k + 1), (if ¬ M.G.Adj a b then 2 * (w' a * w' b) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [dR]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hua : M.G.Adj u a
          · by_cases hub : M.G.Adj u b
            · have hnab : ¬ M.G.Adj a b := fun hab =>
                (cliqueFree_three_iff M.G).mp M.cf u a b hua hab hub
              rw [if_pos hua, if_pos hub, if_pos hnab]
            · rw [if_pos hua, if_neg hub, mul_zero, mul_zero]
              by_cases hab : M.G.Adj a b
              · rw [if_neg (not_not.mpr hab)]
              · rw [if_pos hab]
                exact mul_nonneg (by norm_num) (mul_nonneg (hw'_bnd a).1 (hw'_bnd b).1)
          · rw [if_neg hua, zero_mul, mul_zero]
            by_cases hab : M.G.Adj a b
            · rw [if_neg (not_not.mpr hab)]
            · rw [if_pos hab]
              exact mul_nonneg (by norm_num) (mul_nonneg (hw'_bnd a).1 (hw'_bnd b).1)
        linarith
    choose jR hjR using fun u : {u : M.V // u ∈ R_set} => hdR_bound u.1 u.2
    -- Define the 5 extended colorings F k on ALL of M.V!
    let F : ZMod 5 → M.V → Bool := fun k v =>
      if h : 0 < w' v then colS k (φS ⟨v, h⟩)
      else decide (k = jR ⟨v, by
        simp only [R_set, S_set, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
        exact h⟩ + 2)
    -- Step A8: Upper bound badEdges M.G M.w (F k) by S×S + 2*(R×S) + R×R
    let wR : M.V → ℝ := fun v => if v ∈ R_set then M.w v else 0
    have hwR_nn : ∀ v, 0 ≤ wR v := fun v => by dsimp [wR]; split_ifs; exact (M.w_pos v).le; exact le_rfl
    have hwR_tot : totalWeight wR = μ := by
      unfold totalWeight; dsimp [wR]
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun v : M.V => v ∈ R_set) = R_set := by ext v; simp
      rw [this]; exact hμ_R
    have hbad_Fk : ∀ k : ZMod 5,
        badEdges M.G M.w (F k) ≤ x k * x (k + 1) +
          (∑ u ∈ R_set, M.w u * ∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) +
          (1 / 4 : ℝ) * μ ^ 2 := by
      intro k
      -- Split badEdges into S×S, S×R, R×S, R×R
      have hsplit : badEdges M.G M.w (F k) =
          badEdges M.G w' (F k) +
          (∑ u ∈ R_set, M.w u * ∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) +
          badEdges M.G wR (F k) := by
        unfold badEdges
        have hsum_all : ∀ g : M.V → M.V → ℝ,
            ∑ u : M.V, ∑ v : M.V, g u v =
            (∑ u ∈ S_set, ∑ v ∈ S_set, g u v) +
            (∑ u ∈ S_set, ∑ v ∈ R_set, g u v) +
            (∑ u ∈ R_set, ∑ v ∈ S_set, g u v) +
            (∑ u ∈ R_set, ∑ v ∈ R_set, g u v) := by
          intro g
          rw [← hunion_SR, Finset.sum_union hdisj_SR]
          have hs1 : ∑ u ∈ S_set, ∑ v ∈ S_set ∪ R_set, g u v =
              (∑ u ∈ S_set, ∑ v ∈ S_set, g u v) + (∑ u ∈ S_set, ∑ v ∈ R_set, g u v) := by
            simp_rw [Finset.sum_union hdisj_SR, Finset.sum_add_distrib]
          have hs2 : ∑ u ∈ R_set, ∑ v ∈ S_set ∪ R_set, g u v =
              (∑ u ∈ R_set, ∑ v ∈ S_set, g u v) + (∑ u ∈ R_set, ∑ v ∈ R_set, g u v) := by
            simp_rw [Finset.sum_union hdisj_SR, Finset.sum_add_distrib]
          rw [hs1, hs2]; ring
        rw [hsum_all]
        have hSS : ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) =
            ∑ u : M.V, ∑ v : M.V, (if M.G.Adj u v ∧ F k u = F k v then w' u * w' v else 0) := by
          rw [hsum_all]
          have h1 : ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then w' u * w' v else 0) =
              ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hS_eq u hu, hS_eq v hv]
          have h2 : ∑ u ∈ S_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v hv => by simp [hR_zero v hv]
          have h3 : ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ => by simp [hR_zero u hu]
          have h4 : ∑ u ∈ R_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then w' u * w' v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ => by simp [hR_zero u hu]
          linarith
        have hRR : ∑ u ∈ R_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) =
            ∑ u : M.V, ∑ v : M.V, (if M.G.Adj u v ∧ F k u = F k v then wR u * wR v else 0) := by
          rw [hsum_all]
          have hS_wR : ∀ u ∈ S_set, wR u = 0 := fun u hu => by
            dsimp [wR]; rw [if_neg]; exact Finset.disjoint_left.mp hdisj_SR hu
          have h1 : ∑ u ∈ S_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then wR u * wR v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ => by simp [hS_wR u hu]
          have h2 : ∑ u ∈ S_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then wR u * wR v else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ => by simp [hS_wR u hu]
          have h3 : ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then wR u * wR v else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v hv => by simp [hS_wR v hv]
          have h4 : ∑ u ∈ R_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then wR u * wR v else 0) =
              ∑ u ∈ R_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by simp [wR, hu, hv]
          linarith
        have hSR_sym : ∑ u ∈ S_set, ∑ v ∈ R_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) =
            ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : M.G.Adj u v ∧ F k u = F k v
          · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]; ring
          · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
        have hRS_eq : ∑ u ∈ R_set, ∑ v ∈ S_set, (if M.G.Adj u v ∧ F k u = F k v then M.w u * M.w v else 0) =
            ∑ u ∈ R_set, M.w u * ∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hS_eq v hv]; split_ifs <;> ring
        rw [hSS, hRR, hSR_sym, hRS_eq]; ring
      rw [hsplit]
      -- Bound badEdges M.G w' (F k) ≤ x k * x (k + 1) by reusing hbad_gk_le!
      have hbad_w' : badEdges M.G w' (F k) ≤ x k * x (k + 1) := by
        let gk : M.V → Bool := fun v => if h : 0 < w' v then colS k (φS ⟨v, h⟩) else false
        have heq_bad : badEdges M.G w' (F k) = badEdges M.G w' gk := by
          unfold badEdges; congr 1
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : 0 < w' u
          · by_cases hv : 0 < w' v
            · simp [F, gk, hu, hv]
            · have h0 : w' v = 0 := le_antisymm (not_lt.mp hv) (hw'_bnd v).1
              simp [h0]
          · have h0 : w' u = 0 := le_antisymm (not_lt.mp hu) (hw'_bnd u).1
            simp [h0]
        rw [heq_bad]
        exact hbad_gk_le k
      -- Bound badEdges M.G wR (F k) ≤ (1/2) * edgeWeight M.G wR ≤ (1/4) * μ^2 by Mantel!
      have hbad_wR : badEdges M.G wR (F k) ≤ (1 / 4 : ℝ) * μ ^ 2 := by
        have h1 : badEdges M.G wR (F k) ≤ (1 / 2 : ℝ) * edgeWeight M.G wR := by
          unfold badEdges edgeWeight
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          by_cases h1 : M.G.Adj u v
          · by_cases h2 : F k u = F k v
            · simp [h1, h2]
            · simp [h1, h2]; exact mul_nonneg (hwR_nn u) (hwR_nn v)
          · simp [h1]
        have h2 := weighted_mantel M.G M.cf hwR_nn
        rw [hwR_tot] at h2
        linarith
      linarith
    -- Step A9: For every u ∈ R_set, ∑ k, badDeg_S(u, F k) = d_{j-1} + d_{j+1} + 3*(d_j + d_{j+2} + d_{j+3}) ≤ 379/1000
    have hbadDeg_sum : ∀ u ∈ R_set,
        ∑ k : ZMod 5, (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) ≤ 379 / 1000 := by
      intro u hu
      have hnot_pos : ¬ (0 < w' u) := by
        simp only [R_set, S_set, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hu
        exact hu
      let j := jR ⟨u, hu⟩
      have hterm_k : ∀ k : ZMod 5,
          (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) =
          ∑ m : ZMod 5, if decide (k = j + 2) = colS k m then dR u m else 0 := by
        intro k
        rw [← hP_union, Finset.sum_biUnion (fun a _ b _ hab => hP_disj a b hab)]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hFu : F k u = decide (k = j + 2) := by
          simp only [F, dif_neg hnot_pos, j]
        by_cases hcol : decide (k = j + 2) = colS k m
        · rw [if_pos hcol]
          dsimp [dR]
          refine Finset.sum_congr rfl fun v hv => ?_
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv with ⟨hvp, evp⟩
          have hFv : F k v = colS k m := by simp [F, hvp, evp]
          rw [hFu, hFv]
          simp only [hcol, and_true]
        · rw [if_neg hcol]
          refine Finset.sum_eq_zero fun v hv => ?_
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv with ⟨hvp, evp⟩
          have hFv : F k v = colS k m := by simp [F, hvp, evp]
          rw [hFu, hFv]
          rw [if_neg (fun h => hcol h.2)]
      simp_rw [hterm_k]
      rw [Finset.sum_comm]
      -- Count how many k ∈ ZMod 5 satisfy decide (k = j + 2) = colS k m for each m!
      have hcnt : ∀ m : ZMod 5,
          (∑ k : ZMod 5, if decide (k = j + 2) = colS k m then dR u m else 0) =
          (if m = j - 1 ∨ m = j + 1 then (1 : ℝ) else 3) * dR u m := by
        intro m
        have hcount_nat : ∀ j0 m0 : ZMod 5,
            ((Finset.univ : Finset (ZMod 5)).filter (fun k => decide (k = j0 + 2) = colS k m0)).card =
            if m0 = j0 - 1 ∨ m0 = j0 + 1 then 1 else 3 := by decide
        have hsum_c : (∑ k : ZMod 5, if decide (k = j + 2) = colS k m then dR u m else 0) =
            (((Finset.univ : Finset (ZMod 5)).filter (fun k => decide (k = j + 2) = colS k m)).card : ℝ) * dR u m := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_c, hcount_nat j m]
        split_ifs <;> norm_num
      simp_rw [hcnt]
      have hshift_sum := zmod5_sum_shift (fun m => (if m = j - 1 ∨ m = j + 1 then (1 : ℝ) else 3) * dR u m) j
      rw [hshift_sum]
      have c0 : ¬ (j = j - 1 ∨ j = j + 1) := (by decide : ∀ z : ZMod 5, ¬ (z = z - 1 ∨ z = z + 1)) j
      have c1 : j + 1 = j - 1 ∨ j + 1 = j + 1 := Or.inr rfl
      have c2 : ¬ (j + 2 = j - 1 ∨ j + 2 = j + 1) := (by decide : ∀ z : ZMod 5, ¬ (z + 2 = z - 1 ∨ z + 2 = z + 1)) j
      have c3 : ¬ (j + 3 = j - 1 ∨ j + 3 = j + 1) := (by decide : ∀ z : ZMod 5, ¬ (z + 3 = z - 1 ∨ z + 3 = z + 1)) j
      have c4 : j + 4 = j - 1 := (by decide : ∀ z : ZMod 5, z + 4 = z - 1) j
      rw [if_neg c0, if_pos c1, if_neg c2, if_neg c3, c4, if_pos (Or.inl rfl)]
      have hbd := hjR ⟨u, hu⟩
      dsimp [j] at *
      linarith only [hbd]
    -- Step A10: Take the weighted average ∑ k, lam k * badEdges M.G M.w (F k) ≤ 1/25!
    have havg : D2 M.G M.w ≤ (1 / 25 : ℝ) * W ^ 2 + μ * ((3031 / 15000 : ℝ) * (379 / 1000)) + (1 / 4 : ℝ) * μ ^ 2 := by
      have h1 : D2 M.G M.w = ∑ k : ZMod 5, lam k * D2 M.G M.w := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
      rw [h1]
      calc ∑ k : ZMod 5, lam k * D2 M.G M.w
          ≤ ∑ k : ZMod 5, lam k * badEdges M.G M.w (F k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (D2_le_badEdges M.G M.w (F k)) (hlam_nn k)
        _ ≤ ∑ k : ZMod 5, lam k * (x k * x (k + 1) +
              (∑ u ∈ R_set, M.w u * ∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) +
              (1 / 4 : ℝ) * μ ^ 2) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbad_Fk k) (hlam_nn k)
        _ = (∑ k : ZMod 5, lam k * (x k * x (k + 1))) +
            (∑ u ∈ R_set, M.w u * ∑ k : ZMod 5, lam k * (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0)) +
            (1 / 4 : ℝ) * μ ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun v _ => by ring
            · rw [← Finset.sum_mul, hlam_sum, one_mul]
        _ ≤ (1 / 25 : ℝ) * W ^ 2 + μ * ((3031 / 15000 : ℝ) * (379 / 1000)) + (1 / 4 : ℝ) * μ ^ 2 := by
            have hterm1 : ∑ k : ZMod 5, lam k * (x k * x (k + 1)) ≤ (1 / 25 : ℝ) * W ^ 2 := by
              have hsos := c5_cubic_sos hx hx_nn hx_sum
              have hscale : ∑ k : ZMod 5, lam k * (x k * x (k + 1)) =
                  W ^ 2 * ∑ k : ZMod 5, lam k * (hx k * hx (k + 1)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [hx]; field_simp [hW_pos.ne']
              rw [hscale]
              dsimp [lam] at hsos ⊢
              nlinarith only [hsos, sq_nonneg W]
            have hterm2 : ∑ u ∈ R_set, M.w u * ∑ k : ZMod 5, lam k *
                (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) ≤
                μ * ((3031 / 15000 : ℝ) * (379 / 1000)) := by
              calc ∑ u ∈ R_set, M.w u * ∑ k : ZMod 5, lam k *
                    (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0)
                  ≤ ∑ u ∈ R_set, M.w u * ((3031 / 15000 : ℝ) * (379 / 1000)) := by
                    refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (M.w_pos u).le
                    calc ∑ k : ZMod 5, lam k * (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0)
                        ≤ ∑ k : ZMod 5, (3031 / 15000 : ℝ) * (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) := by
                          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlam_le k) ?_
                          exact Finset.sum_nonneg fun v _ => by split_ifs; exact (hw'_bnd v).1; exact le_rfl
                      _ = (3031 / 15000 : ℝ) * ∑ k : ZMod 5, (∑ v ∈ S_set, if M.G.Adj u v ∧ F k u = F k v then w' v else 0) :=
                          (Finset.mul_sum _ _ _).symm
                      _ ≤ (3031 / 15000 : ℝ) * (379 / 1000) :=
                          mul_le_mul_of_nonneg_left (hbadDeg_sum u hu) (by norm_num)
                _ = μ * ((3031 / 15000 : ℝ) * (379 / 1000)) := by
                    rw [← Finset.sum_mul, hμ_R]
            linarith only [hterm1, hterm2]
    -- Final contradiction: RHS ≤ 1/25 < M.γ = D2 M.G M.w!
    have hW_eq : W = 1 - μ := by dsimp [μ]; ring
    rw [hW_eq] at havg
    have hfinal : (1 / 25 : ℝ) * (1 - μ) ^ 2 + μ * ((3031 / 15000 : ℝ) * (379 / 1000)) + (1 / 4 : ℝ) * μ ^ 2 ≤ 1 / 25 := by
      have : (1 / 25 : ℝ) * (1 - μ) ^ 2 + μ * ((3031 / 15000 : ℝ) * (379 / 1000)) + (1 / 4 : ℝ) * μ ^ 2 - 1 / 25 =
          μ * ((29 / 100 : ℝ) * μ + (3031 / 15000 : ℝ) * (379 / 1000) - 2 / 25) := by ring
      rw [← sub_nonpos, this]
      exact mul_nonpos_of_nonneg_of_nonpos hμ_nn (by linarith only [hμ_hi])
    linarith only [havg, hfinal, M.γ_eq, M.γ_gt]

end HighDensityReduction

end Erdos23
