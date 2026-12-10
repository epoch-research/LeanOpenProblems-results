import Submission.HNRadial.RadialAction

/-! # Polynomial cancellation from affine cancellation

The finite-shift argument takes place on scalar functions in `LocalIntegral.LocalFun`.
The vector sums used for the pointwise Gram identity are finite; neither completeness
of the inner product space nor measurability of the representation is needed.
-/

noncomputable section

namespace RadialAction

open Polynomial LocalIntegral MeasureTheory

/-- Subtracting two distinct translates of a nonconstant real polynomial drops its
natural degree by exactly one. -/
theorem natDegree_taylor_sub_taylor (P : ℝ[X]) (hd : 0 < P.natDegree) {a b : ℝ} (hab : a ≠ b) :
    (taylor a P - taylor b P).natDegree = P.natDegree - 1 := by
  let k := P.natDegree - 1
  have hder : (hasseDeriv k P).natDegree = 1 := by
    rw [natDegree_hasseDeriv]; dsimp [k]; omega
  obtain ⟨c, hc, e, he⟩ := natDegree_eq_one.mp hder
  have hcoeff : (taylor a P - taylor b P).coeff k ≠ 0 := by
    simp only [coeff_sub, taylor_coeff, ← he, eval_add, eval_mul, eval_C, eval_X]
    rw [show c * a + e - (c * b + e) = c * (a - b) by ring]
    exact mul_ne_zero hc (sub_ne_zero.mpr hab)
  have hlow := le_natDegree_of_ne_zero hcoeff
  have hne : taylor a P - taylor b P ≠ 0 := fun hz => by simp [hz] at hcoeff
  have hp : P ≠ 0 := ne_zero_of_natDegree_gt hd
  have hhigh := degree_sub_lt_left (p := taylor a P) (q := taylor b P)
    (by simp) (by simpa using hp) (by simp)
  rw [degree_eq_natDegree hne, degree_taylor, degree_eq_natDegree hp, Nat.cast_lt] at hhigh
  dsimp [k] at hlow
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : Rep H)

private lemma local_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LocalFun) (t : ℝ) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi, LocalIntegral.add_apply, ih]

/-- The local function for one summand of the Gram matrix of shifted vector fields. -/
private def Rep.shiftGram (ψ : LocalFun) (v : H) (u : ℝ → ℝ) (a b : ℝ) : LocalFun :=
  T.weightedCoeff (product (shift a ψ) (shift b ψ)) v v (fun t => u (t+a) - u (t+b))

private lemma Rep.Λ_shiftGram_self (ψ : LocalFun) (v : H) (u : ℝ → ℝ) (a : ℝ) :
    Λ (T.shiftGram ψ v u a a) = ‖v‖ ^ 2 * Λ (product ψ ψ) := by
  have he : T.shiftGram ψ v u a a = (‖v‖ ^ 2) • shift a (product ψ ψ) := by
    ext t
    simp [Rep.shiftGram, T.zero, mul_comm]
  rw [he, map_smul, Λ_shift, smul_eq_mul]

/-- Unnormalized sum of the shifted vector fields. -/
private def Rep.shiftSum {ι : Type*} (s : Finset ι) (h : ι → ℝ) (ψ : LocalFun) (v : H)
    (u : ℝ → ℝ) (t : ℝ) : H := ∑ i ∈ s, ψ (t + h i) • T.U (u (t + h i)) v

private lemma Rep.shiftSum_pair {ι : Type*} (s : Finset ι) (h : ι → ℝ) (ψ : LocalFun) (v w : H)
    (u : ℝ → ℝ) (t : ℝ) :
    (∑ i ∈ s, shift (h i) (T.weightedCoeff ψ v w u)) t = inner ℝ (T.shiftSum s h ψ v u t) w := by
  simp only [local_sum_apply, shift_apply, Rep.weightedCoeff_apply, Rep.shiftSum, sum_inner,
    real_inner_smul_left]

private lemma Rep.shiftSum_gram {ι : Type*} (s : Finset ι) (h : ι → ℝ) (ψ : LocalFun) (v : H)
    (u : ℝ → ℝ) (t : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, T.shiftGram ψ v u (h i) (h j)) t =
      inner ℝ (T.shiftSum s h ψ v u t) (T.shiftSum s h ψ v u t) := by
  simp only [Rep.shiftSum, sum_inner]
  simp only [inner_sum]
  simp only [local_sum_apply, Rep.shiftGram, Rep.weightedCoeff_apply, product_apply, shift_apply,
    real_inner_smul_left, real_inner_smul_right, T.inner_move, mul_assoc, mul_left_comm]

/-- Cauchy–Schwarz for a sum of shifts whose off-diagonal Gram integrals vanish.
The two sides grow as `s.card ^ 2` and `s.card`, respectively. -/
private lemma Rep.finite_shift_estimate {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (ψ : LocalFun) (v w : H) (u : ℝ → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hs : ∀ i, Function.support (shift (h i) (T.weightedCoeff ψ v w u)) ⊆ K)
    (hoff : ∀ i j, i ≠ j → Λ (T.shiftGram ψ v u (h i) (h j)) = 0) :
    ((s.card : ℝ) * Λ (T.weightedCoeff ψ v w u)) ^ 2 ≤
      (volume.real K * ‖w‖ ^ 2 * (‖v‖ ^ 2 * Λ (product ψ ψ))) * s.card := by
  classical
  let f := T.weightedCoeff ψ v w u
  let F : LocalFun := ∑ i ∈ s, shift (h i) f
  let G : LocalFun := ∑ i ∈ s, ∑ j ∈ s, T.shiftGram ψ v u (h i) (h j)
  have hsF : Function.support F ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro t ht
    dsimp only [F]
    rw [local_sum_apply]
    exact Finset.sum_eq_zero fun i _ => Function.support_subset_iff'.mp (hs i) t ht
  have hF : Λ F = (s.card : ℝ) * Λ f := by simp [F, map_sum, nsmul_eq_mul]
  have hG : Λ G = (s.card : ℝ) * (‖v‖ ^ 2 * Λ (product ψ ψ)) := by
    simp only [G, map_sum]
    calc
      _ = ∑ _i ∈ s, ‖v‖ ^ 2 * Λ (product ψ ψ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => hoff i j hji.symm), T.Λ_shiftGram_self]
      _ = _ := by simp [nsmul_eq_mul]
  have hFG : Λ (product F F) ≤ Λ ((‖w‖ ^ 2) • G) := by
    apply Λ_mono
    intro t
    rw [product_apply, LocalIntegral.smul_apply]
    rw [show F t = _ from T.shiftSum_pair s h ψ v w u t,
      show G t = _ from T.shiftSum_gram s h ψ v u t, mul_comm (‖w‖ ^ 2)]
    simpa only [real_inner_self_eq_norm_sq w] using
      real_inner_mul_inner_self_le (T.shiftSum s h ψ v u t) w
  calc
    ((s.card : ℝ) * Λ f) ^ 2 = Λ F ^ 2 := by rw [hF]
    _ ≤ volume.real K * Λ (product F F) := sq_Λ_le_compact hK hsF
    _ ≤ volume.real K * Λ ((‖w‖ ^ 2) • G) := mul_le_mul_of_nonneg_left hFG (by positivity)
    _ = _ := by rw [map_smul, smul_eq_mul, hG]; ring

private lemma eq_zero_of_shift_bound (x C : ℝ) (h : ∀ n : ℕ, ((n : ℝ) * x) ^ 2 ≤ C * n) :
    x = 0 := by
  by_contra hx
  have hx' : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / x ^ 2))
  have hn' : 0 < (n : ℝ) := (le_max_left ..).trans_lt hn
  have hc : C < (n : ℝ) * x ^ 2 := (div_lt_iff₀ hx').mp ((le_max_right ..).trans_lt hn)
  nlinarith only [h n, mul_lt_mul_of_pos_right hc hn']

/-- Cancellation follows if all unequal-shift correlations vanish. No regularity
is required of the parameter or the weight in this finite-shift step. -/
theorem Rep.cancel_of_shift_differences (ψ : LocalFun) (v w : H) (u : ℝ → ℝ)
    (hoff : ∀ a b : ℝ, a ≠ b → Λ (T.weightedCoeff (product (shift a ψ) (shift b ψ))
      v v (fun t => u (t + a) - u (t + b))) = 0) :
    Λ (T.weightedCoeff ψ v w u) = 0 := by
  let h (i : ℕ) : ℝ := ((i : ℝ) + 2)⁻¹
  have hinj : Function.Injective h := by
    intro i j hij
    simpa [h] using hij
  have hb (i : ℕ) : |h i| ≤ 1 := by
    dsimp [h]
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  obtain ⟨K, hK, -, hs⟩ := exists_common_support (compactSupport (T.weightedCoeff ψ v w u))
  apply eq_zero_of_shift_bound _ (volume.real K * ‖w‖ ^ 2 * (‖v‖ ^ 2 * Λ (product ψ ψ)))
  intro n
  simpa only [Finset.card_range] using T.finite_shift_estimate (Finset.range n) h ψ v w u hK
    (fun i => hs (h i) (hb i)) (fun i j hij => hoff (h i) (h j) (hinj.ne hij))

/-- Affine cancellation implies cancellation along every nonconstant real polynomial.
The affine hypothesis is needed for all continuous local tests and all test vectors;
the initial vector `v` stays fixed throughout the induction. -/
theorem Rep.cancel_polynomial {v : H}
    (lin : ∀ (w : H) (ψ : LocalFun), Continuous (ψ : ℝ → ℝ) → ∀ a b : ℝ, a ≠ 0 →
      Λ (T.weightedCoeff ψ v w (fun t => a * t + b)) = 0)
    (P : ℝ[X]) (hdeg : 0 < P.natDegree) (w : H) (ψ : LocalFun)
    (hψ : Continuous (ψ : ℝ → ℝ)) : Λ (T.weightedCoeff ψ v w P.eval) = 0 := by
  induction d : P.natDegree using Nat.strong_induction_on generalizing P w ψ with
  | h d ih =>
    by_cases hone : P.natDegree = 1
    · obtain ⟨a, ha, b, hP⟩ := natDegree_eq_one.mp hone
      have he : P.eval = (fun t => a * t + b) := by funext t; rw [← hP]; simp
      rw [he]
      exact lin w ψ hψ a b ha
    · apply T.cancel_of_shift_differences
      intro a b hab
      let Q := taylor a P - taylor b P
      have hQ : Q.natDegree = P.natDegree - 1 := natDegree_taylor_sub_taylor P hdeg hab
      have he : (fun t => P.eval (t + a) - P.eval (t + b)) = Q.eval := by
        funext t; simp [Q, taylor_eval]
      have hc : Continuous (product (shift a ψ) (shift b ψ) : ℝ → ℝ) :=
        (hψ.comp (continuous_id.add_const a)).mul (hψ.comp (continuous_id.add_const b))
      rw [he]
      apply ih Q.natDegree (by omega) <;> first | exact hc | rfl | omega

end RadialAction
