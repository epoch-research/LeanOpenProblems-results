import Submission.SixVertexClassify
import Submission.OrbitAgeComponents

/-!
# Full `Θ(n^(3/2))` bounds for the proper `3+3` case

The prime-field incidence graphs in `C4Lower` give the lower bound on an
unbounded subsequence.  We also pad those graphs to every large order using
Bertrand's postulate and the existing monotonicity lemma for graphs with no
isolated vertices.  The constants below are intentionally non-sharp.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertex

/-- Bertrand's postulate gives a prime whose square is within a fixed factor
of any sufficiently large order, with enough room to pad the incidence graph. -/
theorem prime_square_scale (n : ℕ) (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * p^2 ≤ n ∧ n ≤ 8 * p^2 := by
  let q := Nat.sqrt (n / 2)
  let k := q / 2
  have hq2 : 2 ≤ q := by
    apply Nat.le_sqrt.mpr
    omega
  have hk0 : k ≠ 0 := by
    dsimp [k]
    omega
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.bertrand k hk0
  have hpq : p ≤ q := by
    dsimp [k] at hpk
    omega
  have hqp : q + 1 ≤ 2 * p := by
    dsimp [k] at hkp
    omega
  have hqlo : q * q ≤ n / 2 := Nat.sqrt_le (n / 2)
  have hqhi : n / 2 < (q + 1) * (q + 1) := by
    simpa [q, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (n / 2)
  have hnhi : n < ((q + 1) * (q + 1)) * 2 :=
    (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hqhi
  have hp2 : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
  have hq2p : (q + 1) * (q + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hqp hqp
  have hdiv := Nat.mul_div_le n 2
  refine ⟨p, hp, ?_, ?_⟩ <;> nlinarith

/-- The four-cycle has no isolated vertices. -/
theorem cycle4_has_no_isolates : ∀ v : Fin 4, ∃ w, (cycleGraph 4).Adj v w := by
  intro v
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- Padding by isolated vertices preserves `C₄`-freeness, so this extremal
number is nondecreasing in the host order. -/
theorem extremal_cycle4_monotone : Monotone (fun n => extremalNumber n (cycleGraph 4)) :=
  OrbitAgeComponents.extremal_mono_of_no_isolates (cycleGraph 4) cycle4_has_no_isolates

/-- A convenient, non-sharp real-power estimate used for padding. -/
theorem rpow_three_halves_eight_bound (x : ℝ) (hx : 0 ≤ x) :
    (8 * x^2) ^ (3 / 2 : ℝ) ≤ 64 * x^3 := by
  have h8 : (8 : ℝ) ^ (3 / 2 : ℝ) ≤ 64 := by
    calc
      (8 : ℝ) ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 64 := by norm_num
  have heq : (8 * x^2) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ (3 / 2 : ℝ) * x^3 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg x)]
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h8 (pow_nonneg hx _)

open scoped Classical in
/-- The prime-field `C₄`-free constructions can be padded to every order
`n ≥ 8`, giving a uniform lower bound rather than just a subsequence. -/
theorem extremal_cycle4_lower_all_large (n : ℕ) (hn : 8 ≤ n) :
    (1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      (extremalNumber n (cycleGraph 4) : ℝ) := by
  obtain ⟨p, hp, hpn, hnp⟩ := prime_square_scale n hn
  have hnum : p^3 ≤ extremalNumber n (cycleGraph 4) :=
    (Erdos713.C4Lower.extremalNumber_lower_prime p hp).trans (extremal_cycle4_monotone hpn)
  have hnum' : (p : ℝ)^3 ≤ (extremalNumber n (cycleGraph 4) : ℝ) := by exact_mod_cast hnum
  have hnp' : (n : ℝ) ≤ 8 * (p : ℝ)^2 := by exact_mod_cast hnp
  have hpower : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (8 * (p : ℝ)^2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hnp' (by norm_num)
  have hb := rpow_three_halves_eight_bound (p : ℝ) (by positivity)
  linarith

open scoped Classical in
/-- Every forbidden graph containing `C₄` has a uniform `Ω(n^(3/2))` bound. -/
theorem extremal_contains_C4_lower_all_large {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) (n : ℕ) (hn : 8 ≤ n) :
    (1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (extremalNumber n H : ℝ) := by
  have hmono : (extremalNumber n (cycleGraph 4) : ℝ) ≤ (extremalNumber n H : ℝ) := by
    exact_mod_cast hc4.extremalNumber_le (n := n)
  exact (extremal_cycle4_lower_all_large n hn).trans hmono

open scoped Classical in
/-- Every graph between `C₄` and `K₃,₃ − e` has full two-sided
`Θ(n^(3/2))` extremal growth, not just a lower subsequence. -/
theorem cyclic_subgraph_K33Minus_isTheta {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) (hsub : H ⊑ K33Minus) :
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ⟨extremal_subgraph_K33Minus_isBigO H hsub, ?_⟩
  refine Asymptotics.IsBigO.of_bound 64 ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hlow := extremal_contains_C4_lower_all_large H hc4 n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

/-- In particular `ex(n,K₃,₃−e) = Θ(n^(3/2))`. -/
theorem K33Minus_isTheta :
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n K33Minus : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  cyclic_subgraph_K33Minus_isTheta K33Minus cycle4_contained_K33Minus (IsContained.refl _)

end Erdos713SixVertex
