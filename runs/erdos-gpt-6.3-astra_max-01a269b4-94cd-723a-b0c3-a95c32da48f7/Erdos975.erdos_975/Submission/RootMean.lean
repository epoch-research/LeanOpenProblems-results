import Submission.GoodPrimes
import Submission.PrimeRoots
import Submission.IdealMobius

/-!
# Mean number of roots modulo an integer

The root count is a Dirichlet convolution of the ideal count and a function
with absolutely convergent Dirichlet series at `1`. Only a first-order asymptotic
for the number of ideals is needed.
-/

noncomputable section

open Filter Polynomial ArithmeticFunction Finset NumberField
open scoped Topology nonZeroDivisors

namespace Erdos975

/-- Average over positive indices up through `x`. -/
def avg (a : ArithmeticFunction ℝ) (x : ℝ) : ℝ := (∑ n ∈ Icc 1 ⌊x⌋₊, a n) / x

private lemma sum_convolution (a b : ArithmeticFunction ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (a * b) i = ∑ d ∈ Icc 1 n, a d * ∑ j ∈ Icc 1 (n / d), b j := by
  simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun ⟨_, i, j⟩ => ⟨i, j⟩) (fun ⟨d, j⟩ => ⟨d * j, d, j⟩)
    ?_ ?_ ?_ (by rintro ⟨i, j⟩ _; rfl) (by rintro ⟨_, i, j⟩ _; rfl)
  · rintro ⟨m, i, j⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    rcases h with ⟨⟨hm, hn⟩, rfl, h0⟩
    obtain ⟨hj, hi⟩ := Nat.pos_of_mul_pos_left hm, Nat.pos_of_mul_pos_right hm
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.le_mul_of_pos_right _ hj).trans hn⟩,
      mem_Icc.mpr ⟨hj, (Nat.le_div_iff_mul_le hi).mpr ((mul_comm j i).le.trans hn)⟩⟩
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    rcases h with ⟨⟨hi, -⟩, hj, hn⟩
    exact ⟨⟨Nat.mul_pos hi hj, (mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le hi).mp hn)⟩,
      trivial, (Nat.mul_pos hi hj).ne'⟩
  · rintro ⟨m, i, j⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    rw [← h.2.1]

private lemma avg_conv (a b : ArithmeticFunction ℝ) (x : ℝ) :
    avg (a * b) x = ∑' d : ℕ, a d / d * avg b (x / d) := by
  rw [avg, sum_convolution, Finset.sum_div, tsum_eq_sum (s := Icc 1 ⌊x⌋₊)]
  · refine sum_congr rfl fun d hd => ?_
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
    rw [avg, Nat.floor_div_natCast, div_mul_div_comm, mul_div_cancel₀ _ hd'.ne']
  · intro d hd
    by_cases h : d = 0
    · simp [h]
    · have hlt : ⌊x⌋₊ < d := lt_of_not_ge fun h' => hd (mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr h, h'⟩)
      simp [avg, Nat.floor_div_natCast, Nat.div_eq_of_lt hlt]

lemma avg_bound {a : ArithmeticFunction ℝ} {c : ℝ} (ha : Tendsto (avg a) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ x : ℝ, ‖avg a x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (ha.norm.comp tendsto_natCast_atTop_atTop).bddAbove_range
  have hb (n : ℕ) : ‖avg a n‖ ≤ C := hC ⟨n, rfl⟩
  refine ⟨C, fun x => le_trans ?_ (hb ⌊x⌋₊)⟩
  by_cases hx : x < 1
  · simp [avg, Nat.floor_eq_zero.mpr hx]
  have hx' : 0 < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero
    (mt Nat.floor_eq_zero.mp hx)
  have h0 : 0 ≤ x := by linarith
  rw [avg, avg, Nat.floor_natCast, norm_div, norm_div, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg hx'.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx' (Nat.floor_le h0)

private lemma tendsto_avg_convolution {a b : ArithmeticFunction ℝ} {c : ℝ}
    (ha : Summable (fun n => ‖a n / (n : ℝ)‖)) (hb : Tendsto (avg b) atTop (𝓝 c)) :
    Tendsto (avg (a * b)) atTop (𝓝 ((∑' n, a n / (n : ℝ)) * c)) := by
  obtain ⟨C, hC⟩ := avg_bound hb
  simp_rw [funext (avg_conv a b), ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (ha.mul_right C) ?_ ?_
  · intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    exact tendsto_const_nhds.mul (hb.comp (tendsto_id.atTop_div_const (by positivity)))
  · exact Eventually.of_forall fun x d => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (hC (x/d)) (norm_nonneg _))

/-- The analytic input from the asymptotic for ideals in all classes. -/
lemma idealCount_mean (K : Type) [Field K] [NumberField K] :
    Tendsto (avg (idealCount K)) atTop (𝓝 (dedekindZeta_residue K)) := by
  refine (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hcount : ∑ n ∈ Icc 1 ⌊x⌋₊, idealCount K n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) :=
    sum_congr rfl fun n hn => idealCount_apply K (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
  rw [avg, hcount, ← Nat.cast_sum]
  simp only [← Nat.le_floor_iff hx]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The average root count tends to a strictly positive number. -/
theorem rho_mean (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (avg (rhoFun f)) atTop (𝓝 c) := by
  obtain ⟨K, inst1, inst2, N, hgood⟩ := rho_good_primes f hd hi
  obtain ⟨b, C, hb, hinv, hC, hbpos⟩ := idealCount_inverse K
  obtain ⟨D, hD⟩ := rho_prime_pow_bound f hd hi
  have hD' (p : ℕ) (hp : p.Prime) (j : ℕ) : |rhoFun f (p^j)| ≤ (D : ℝ) := by
    simpa using hD p hp j
  let a := rhoFun f * b
  have ha : a.IsMultiplicative := (rhoFun_isMultiplicative f).mul hb
  have hpr (p : ℕ) (hp : p.Prime) (hN : N ≤ p) : a p = 0 := by
    have h₁ : idealCount K 1 = 1 := by
      have he := DFunLike.congr_fun hinv 1
      simpa [hb.1] using he
    have h := DFunLike.congr_fun hinv p
    rw [mul_at_prime _ _ hp, ArithmeticFunction.one_apply_ne hp.ne_one] at h
    change (rhoFun f * b) p = 0
    rwa [mul_at_prime _ _ hp, hgood p hp hN, (rhoFun_isMultiplicative f).1, ← h₁]
  have hfac (p : ℕ) (hp : p.Prime) : eFactor a p ≠ 0 := by
    have hs := wTerm_summable hp (hD' p hp)
    have h : 0 < eFactor (rhoFun f) p := hs.tsum_pos
      (fun i => by simp only [wTerm, rhoFun_apply]; positivity) 0
      (by rw [wTerm, pow_zero, (rhoFun_isMultiplicative f).1]; norm_num)
    rw [show a = rhoFun f * b from rfl, eFactor_mul hp hs (wTerm_summable hp (hC p hp))]
    exact (mul_pos h (hbpos p hp)).ne'
  have hrel : a * idealCount K = rhoFun f := by
    rw [show a = rhoFun f * b by rfl, mul_assoc, mul_comm b, hinv, mul_one]
  obtain ⟨habs, hne⟩ := euler_correction ha
    (fun p hp => prime_power_bound_of_mul hp (hD' p hp) (hC p hp)) hpr hfac
  have ht := tendsto_avg_convolution habs (idealCount_mean K)
  rw [hrel] at ht
  refine ⟨_, lt_of_le_of_ne (ge_of_tendsto ht ?_)
    (Ne.symm (mul_ne_zero hne (dedekindZeta_residue_ne_zero K))), ht⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [avg, rhoFun_apply]; positivity

end Erdos975
