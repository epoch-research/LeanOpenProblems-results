import Submission.SixVertexTheta
import Submission.SixVertexC6Upper
import Submission.SixVertexK33Lower

/-!
# Full two-sided bounds for `C₆` and `K₃,₃`

The explicit prime-field constructions have matching lower bounds along
unbounded subsequences.  Bertrand's postulate supplies primes at the right
scale, and adding isolated vertices pads the constructions to all large host
orders.  Sharp multiplicative constants are not needed.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertexTheta

/-- For `n ≥ 16` there is a prime `p` with `2p³ ≤ n ≤ 16p³`. -/
theorem prime_cube_scale (n : ℕ) (hn : 16 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * p^3 ≤ n ∧ n ≤ 16 * p^3 := by
  let q := Nat.nthRoot 3 (n / 2)
  let k := q / 2
  have hq2 : 2 ≤ q := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    norm_num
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
  have hqlo : q^3 ≤ n / 2 := Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0))
  have hqhi : n / 2 < (q + 1)^3 := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (n / 2)
  have hnhi : n < (q + 1)^3 * 2 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hqhi
  have hp3 : p^3 ≤ q^3 := Nat.pow_le_pow_left hpq 3
  have hq2p : (q + 1)^3 ≤ (2 * p)^3 := Nat.pow_le_pow_left hqp 3
  have hdiv := Nat.mul_div_le n 2
  refine ⟨p, hp, ?_, ?_⟩ <;> nlinarith

/-- The six-cycle has no isolated vertices. -/
theorem cycle6_has_no_isolates : ∀ v : Fin 6, ∃ w, (cycleGraph 6).Adj v w := by
  intro v
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩

/-- `K₃,₃` has no isolated vertices. -/
theorem K33_has_no_isolates : ∀ v : Fin 3 ⊕ Fin 3,
    ∃ w, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj v w := by
  intro v
  cases v with
  | inl i => exact ⟨Sum.inr 0, by simp⟩
  | inr i => exact ⟨Sum.inl 0, by simp⟩

theorem extremal_cycle6_monotone : Monotone (fun n => extremalNumber n (cycleGraph 6)) :=
  OrbitAgeComponents.extremal_mono_of_no_isolates (cycleGraph 6) cycle6_has_no_isolates

theorem extremal_K33_monotone : Monotone (fun n =>
    extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))) :=
  OrbitAgeComponents.extremal_mono_of_no_isolates
    (completeBipartiteGraph (Fin 3) (Fin 3)) K33_has_no_isolates

/-- Non-sharp scaling estimate for the `C₆` construction. -/
theorem rpow_four_thirds_sixteen_bound (x : ℝ) (hx : 0 ≤ x) :
    (16 * x^3) ^ (4 / 3 : ℝ) ≤ 256 * x^4 := by
  have h16 : (16 : ℝ) ^ (4 / 3 : ℝ) ≤ 256 := by
    calc
      (16 : ℝ) ^ (4 / 3 : ℝ) ≤ (16 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 256 := by norm_num
  have heq : (16 * x^3) ^ (4 / 3 : ℝ) = (16 : ℝ) ^ (4 / 3 : ℝ) * x^4 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hx _)]
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h16 (pow_nonneg hx _)

/-- Non-sharp scaling estimate for the `K₃,₃` norm graph. -/
theorem rpow_five_thirds_sixteen_bound (x : ℝ) (hx : 0 ≤ x) :
    (16 * x^3) ^ (5 / 3 : ℝ) ≤ 256 * x^5 := by
  have h16 : (16 : ℝ) ^ (5 / 3 : ℝ) ≤ 256 := by
    calc
      (16 : ℝ) ^ (5 / 3 : ℝ) ≤ (16 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 256 := by norm_num
  have heq : (16 * x^3) ^ (5 / 3 : ℝ) = (16 : ℝ) ^ (5 / 3 : ℝ) * x^5 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hx _)]
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h16 (pow_nonneg hx _)

open scoped Classical in
/-- All sufficiently large orders have a `C₆`-free graph with
`Ω(n^(4/3))` edges. -/
theorem extremal_C6_lower_all_large (n : ℕ) (hn : 16 ≤ n) :
    (1 / 256 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) ≤
      (extremalNumber n (cycleGraph 6) : ℝ) := by
  obtain ⟨p, hp, hpn, hnp⟩ := prime_cube_scale n hn
  have hnum : p^4 ≤ extremalNumber n (cycleGraph 6) :=
    (Erdos713SixVertexC6.extremal_lower_prime p hp).trans (extremal_cycle6_monotone hpn)
  have hnum' : (p : ℝ)^4 ≤ (extremalNumber n (cycleGraph 6) : ℝ) := by exact_mod_cast hnum
  have hnp' : (n : ℝ) ≤ 16 * (p : ℝ)^3 := by exact_mod_cast hnp
  have hpower : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (16 * (p : ℝ)^3) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hnp' (by norm_num)
  have hb := rpow_four_thirds_sixteen_bound (p : ℝ) (by positivity)
  linarith

open scoped Classical in
/-- All sufficiently large orders have a `K₃,₃`-free graph with
`Ω(n^(5/3))` edges. -/
theorem extremal_K33_lower_all_large (n : ℕ) (hn : 16 ≤ n) :
    (1 / 1024 : ℝ) * (n : ℝ) ^ (5 / 3 : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  obtain ⟨p, hp, hpn, hnp⟩ := prime_cube_scale n hn
  have hsize : 2 * p^2 * (p - 1) ≤ 2 * p^3 := by
    calc
      2 * p^2 * (p - 1) ≤ 2 * p^2 * p := by gcongr; omega
      _ = 2 * p^3 := by ring
  have hnum : p^5 ≤ 4 * extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) :=
    (Erdos713SixVertexK33Lower.prime_fifth_le_four_extremal p hp).trans
      (Nat.mul_le_mul_left 4 (extremal_K33_monotone (hsize.trans hpn)))
  have hnum' : (p : ℝ)^5 ≤ 4 *
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by exact_mod_cast hnum
  have hnp' : (n : ℝ) ≤ 16 * (p : ℝ)^3 := by exact_mod_cast hnp
  have hpower : (n : ℝ) ^ (5 / 3 : ℝ) ≤ (16 * (p : ℝ)^3) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hnp' (by norm_num)
  have hb := rpow_five_thirds_sixteen_bound (p : ℝ) (by positivity)
  linarith

open scoped Classical in
/-- Full `Θ(n^(4/3))` extremal growth for the six-cycle. -/
theorem cycle6_isTheta :
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  refine ⟨Erdos713SixVertexC6.extremal_C6_isBigO, ?_⟩
  refine Asymptotics.IsBigO.of_bound 256 ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hlow := extremal_C6_lower_all_large n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

open scoped Classical in
/-- Full `Θ(n^(5/3))` extremal growth for `K₃,₃`. -/
theorem K33_isTheta :
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  refine ⟨Erdos713SixVertexK33.extremal_K33_isBigO, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1024 ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hlow := extremal_K33_lower_all_large n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

end Erdos713SixVertexTheta
