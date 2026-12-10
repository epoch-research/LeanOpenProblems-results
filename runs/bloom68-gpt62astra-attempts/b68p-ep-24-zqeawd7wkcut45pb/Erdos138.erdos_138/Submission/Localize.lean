import FormalConjecturesUtil

/-!
# Step localization for parallel probes

At each dilation we have a common small denominator for all the slopes. Separation of
rational numbers forces the approximant at dilation `u` to be `u` times the first
approximant. A probe divisible by the first denominator then gives the integral
rational part of the final coordinate.
-/

namespace E138

/-- Fractions with small denominators cannot differ by at most `3/H` unless equal. -/
private lemma close_fractions {s H d e : ℕ} {a b : ℤ}
    (hgap : 3 * (s : ℝ) ^ 2 < H) (hd : 1 ≤ d) (hds : d < s) (he : 1 ≤ e) (hes : e < s)
    (h : |(a : ℝ) / d - (b : ℝ) / e| ≤ 3 / (H : ℝ)) :
    (a : ℝ) / d = (b : ℝ) / e := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he0 : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hH0 : (0 : ℝ) < H := lt_of_le_of_lt (by positivity) hgap
  have hcross : |(a : ℝ) * e - (b : ℝ) * d| < 1 := calc
    _ = |(a : ℝ) / d - (b : ℝ) / e| * ((d : ℝ) * e) := by
      rw [← abs_of_pos (mul_pos hd0 he0), ← abs_mul]
      congr 1
      field_simp
    _ ≤ 3 / (H : ℝ) * ((d : ℝ) * e) := mul_le_mul_of_nonneg_right h (by positivity)
    _ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hH0]
      apply lt_of_le_of_lt _ hgap
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Nat.cast_le.mpr hds.le) (Nat.cast_le.mpr hes.le)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hZ : |a * (e : ℤ) - b * (d : ℤ)| < 1 := by exact_mod_cast hcross
  apply (div_eq_div_iff hd0.ne' he0.ne').mpr
  exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp hZ)

/-- Dividing the integer approximant by a positive denominator does not worsen its error. -/
private lemma approx_div {d : ℕ} {a : ℤ} {x ε : ℝ} (hd : 1 ≤ d)
    (h : |(d : ℝ) * x - (a : ℝ)| ≤ ε) : |x - (a : ℝ) / d| ≤ ε := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc
    |x - (a : ℝ) / d| = |((d : ℝ) * x - (a : ℝ)) / d| := by
      congr 1
      field_simp
    _ = |(d : ℝ) * x - (a : ℝ)| / d := by rw [abs_div, abs_of_pos hd0]
    _ ≤ |(d : ℝ) * x - (a : ℝ)| := div_le_self (abs_nonneg _) (by exact_mod_cast hd)
    _ ≤ ε := h

/-- If every dilation up to `U` has a common short denominator, and for each possible
such denominator the final slope is a divisible multiple of a probe, then the final
slope lies within `1/(H*U)` of an integer. No finiteness assumption on `I` is needed. -/
theorem localize_step {I : Type*} {s U H : ℕ} (b : I → ℝ) (v : ℝ)
    (hs : 2 ≤ s) (hU : 1 ≤ U) (hH : 16 * s ^ 3 ≤ H)
    (happrox : ∀ u : ℕ, 1 ≤ u → u ≤ U → ∃ j : ℕ, 1 ≤ j ∧ j < s ∧
      ∀ t : I, ∃ n : ℤ, |(j : ℝ) * (u : ℝ) * b t - (n : ℝ)| ≤ 1 / (H : ℝ))
    (hprobe : ∀ j : ℕ, 1 ≤ j → j < s → ∃ (t : I) (P : ℕ),
      j ∣ P ∧ P ≤ U ∧ v = (P : ℝ) * b t)
    (hfinal : ∃ t : I, v = b t) :
    ∃ z : ℤ, |v - (z : ℝ)| ≤ 1 / ((H : ℝ) * U) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hgap : 3 * (s : ℝ) ^ 2 < H := calc
    _ < (16 * (s : ℝ)) * (s : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = 16 * (s : ℝ) ^ 3 := by ring
    _ ≤ H := by exact_mod_cast hH
  obtain ⟨j, hj, hjs, hn⟩ := happrox 1 le_rfl hU
  choose n hn using hn
  let r (t : I) : ℝ := (n t : ℝ) / j
  have hr (t : I) : |b t - r t| ≤ 1 / (H : ℝ) :=
    approx_div hj (by simpa only [Nat.cast_one, mul_one] using hn t)
  -- No wrapping: at each dilation the new fraction must equal the predicted one.
  have drift (u : ℕ) (hu : u ≤ U) (t : I) :
      |(u : ℝ) * (b t - r t)| ≤ 1 / (H : ℝ) := by
    induction u with
    | zero => simp
    | succ u ih =>
      obtain ⟨k, hk, hks, hm⟩ := happrox u.succ (Nat.succ_pos _) hu
      obtain ⟨m, hm⟩ := hm t
      have hnew : |(u.succ : ℝ) * b t - (m : ℝ) / k| ≤ 1 / (H : ℝ) :=
        approx_div hk (by simpa only [mul_assoc] using hm)
      have hadd : |(u.succ : ℝ) * (b t - r t)| ≤ 1 / (H : ℝ) + 1 / (H : ℝ) := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact (abs_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hu)) (hr t))
      have hdist : |(u.succ : ℝ) * r t - (m : ℝ) / k| ≤ 3 / (H : ℝ) := calc
        _ ≤ |(u.succ : ℝ) * r t - (u.succ : ℝ) * b t| +
              |(u.succ : ℝ) * b t - (m : ℝ) / k| := abs_sub_le _ _ _
        _ ≤ (1 / (H : ℝ) + 1 / (H : ℝ)) + 1 / (H : ℝ) := by
          apply add_le_add _ hnew
          rwa [abs_sub_comm, ← mul_sub]
        _ = 3 / (H : ℝ) := by ring
      have hfrac : (u.succ : ℝ) * r t = (((u.succ : ℤ) * n t : ℤ) : ℝ) / j := by
        simp [r, mul_div_assoc]
      have heq : (u.succ : ℝ) * r t = (m : ℝ) / k := by
        rw [hfrac] at hdist ⊢
        exact close_fractions hgap hj hjs hk hks hdist
      rwa [mul_sub, heq]
  -- At dilation P the probe's rational part is already an integer.
  obtain ⟨t₀, h₀⟩ := hfinal
  obtain ⟨t, P, ⟨q, hq⟩, hPU, hvP⟩ := hprobe j hj hjs
  let z : ℤ := (q : ℤ) * n t
  have hz : (P : ℝ) * r t = (z : ℝ) := by
    simp only [hq, Nat.cast_mul, r, z, Int.cast_mul, Int.cast_natCast]
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    field_simp
  have hvz : |v - (z : ℝ)| ≤ 1 / (H : ℝ) := by
    rw [hvP, ← hz, ← mul_sub]
    exact drift P hPU t
  have hdist : |r t₀ - (z : ℝ)| ≤ 3 / (H : ℝ) := calc
    _ ≤ |r t₀ - v| + |v - (z : ℝ)| := abs_sub_le _ _ _
    _ ≤ 1 / (H : ℝ) + 1 / (H : ℝ) := by
      apply add_le_add _ hvz
      rw [abs_sub_comm, h₀]
      exact hr t₀
    _ ≤ 3 / (H : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hrz : r t₀ = (z : ℝ) := by
    have h := close_fractions (a := n t₀) (b := z) (e := 1) hgap hj hjs le_rfl hs
      (by simpa [r] using hdist)
    simpa [r] using h
  refine ⟨z, ?_⟩
  have hU0 : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hscaled := drift U le_rfl t₀
  rw [← h₀, hrz, abs_mul, abs_of_pos hU0] at hscaled
  rw [← div_div, le_div_iff₀ hU0, mul_comm]
  exact hscaled

end E138
