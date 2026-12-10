import Mathlib
import Submission.HN12.MeasurableRim

/-!
# A polynomial with the modulus of an odd alternating angular word

`HNAltPolynomial.exists_altPolynomial` is the upper-semicircle statement.
`HNAltPolynomial.exists_unit_word_polynomial` works on the full unit circle.
The real polynomial `angularSquare j` evaluates to the inversion-symmetric Laurent
product, is globally nonnegative, and has degree twice the spread of the indices.
`exists_norm_sq_factor` gives a reusable polynomial factorization on the real line.
-/

noncomputable section
namespace HNAltPolynomial
open Polynomial
open scoped ComplexConjugate

/-! ## A spectral factor on the real line -/

/-- The monic real quadratic with roots `z` and `conj z`. -/
private def quad (z : ℂ) : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)

private lemma quad_eval (z : ℂ) (t : ℝ) : (quad z).eval t = ‖(t : ℂ) - z‖ ^ 2 := by
  simp [quad, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma quad_natDegree (z : ℂ) : (quad z).natDegree = 2 := by
  simpa only [quad, C_1, one_mul, C_neg, neg_mul, sub_eq_add_neg] using
    (natDegree_quadratic (R := ℝ) (a := 1) (b := -(2 * z.re)) (c := ‖z‖ ^ 2) one_ne_zero)

/-- At a real zero of a globally nonnegative polynomial the linear factor occurs twice. -/
private lemma sq_dvd_at_min {q : ℝ[X]} {a : ℝ} (hq : ∀ t : ℝ, 0 ≤ q.eval t)
    (ha : q.eval a = 0) : (X - C a) ^ 2 ∣ q := by
  have hm : IsLocalMin (fun t ↦ q.eval t) a := Filter.Eventually.of_forall fun t ↦
    (show q.eval a ≤ q.eval t by simpa only [ha] using hq t)
  have hd : q.derivative.eval a = 0 := (q.hasDerivAt a).deriv.symm.trans hm.deriv_eq_zero
  obtain ⟨r, hr⟩ := (dvd_iff_isRoot.mpr ha : X - C a ∣ q)
  rw [hr] at hd
  have hra : r.eval a = 0 := by simpa [derivative_mul] using hd
  obtain ⟨s, hs⟩ := (dvd_iff_isRoot.mpr hra : X - C a ∣ r)
  exact ⟨s, by rw [hr, hs]; ring⟩

private lemma quad_dvd {q : ℝ[X]} (hq : ∀ t : ℝ, 0 ≤ q.eval t) {z : ℂ}
    (hz : aeval z q = 0) : quad z ∣ q := by
  by_cases hi : z.im = 0
  · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
    have ha : q.eval z.re = 0 := by
      rw [he] at hz
      change aeval (algebraMap ℝ ℂ z.re) q = 0 at hz
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      exact (algebraMap ℝ ℂ).injective (hz.trans (map_zero _).symm)
    convert sq_dvd_at_min hq ha using 1
    simp [quad, Complex.sq_norm, Complex.normSq_apply, hi, map_mul, C_ofNat]
    ring
  · exact q.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi

/-- Every globally nonnegative real polynomial is the squared modulus of a complex
polynomial on the real line (equivalently a sum of two real polynomial squares). -/
theorem exists_norm_sq_factor (q : ℝ[X]) (hq : ∀ t : ℝ, 0 ≤ q.eval t) :
    ∃ P : ℂ[X], ∀ t : ℝ, q.eval t = ‖P.eval (t : ℂ)‖ ^ 2 := by
  classical
  by_cases h0 : q.natDegree = 0
  · have h := eq_C_of_natDegree_eq_zero h0
    refine ⟨C (Real.sqrt (q.coeff 0) : ℂ), fun t ↦ ?_⟩
    have hc : 0 ≤ q.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact hq 0
    rw [congrArg (eval t) h]
    simp [Real.sq_sqrt hc]
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)))
    obtain ⟨r, hr⟩ := quad_dvd hq hz
    have hq0 : q ≠ 0 := fun h ↦ h0 (by simp [h])
    have hr0 : r ≠ 0 := fun h ↦ hq0 (by simp [hr, h])
    have hquad0 : quad z ≠ 0 := fun h ↦ by simpa [h] using quad_natDegree z
    have hdeg : r.natDegree < q.natDegree := by
      rw [hr, natDegree_mul hquad0 hr0, quad_natDegree]; omega
    have hrnonneg : ∀ t : ℝ, 0 ≤ r.eval t := by
      have hs : ({z.re}ᶜ : Set ℝ) ⊆ {t | 0 ≤ r.eval t} := by
        intro t ht
        have hne : (t : ℂ) ≠ z := fun h ↦ ht (congrArg Complex.re h)
        have hprod := hq t
        rw [hr, eval_mul, quad_eval] at hprod
        exact nonneg_of_mul_nonneg_right hprod
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
      intro t
      exact closure_minimal hs (isClosed_le continuous_const r.continuous)
        (dense_compl_singleton z.re t)
    obtain ⟨P, hP⟩ := exists_norm_sq_factor r hrnonneg
    refine ⟨(X - C z) * P, fun t ↦ ?_⟩
    rw [hr, eval_mul, quad_eval, hP, eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
termination_by q.natDegree

/-! ## The Laurent word and its symmetric square -/

/-- The angular word, with zero-based indexing and exponents `2 * j i`. -/
def word {K : Type*} [CommRing K] {n : ℕ} (j : Fin n → ℕ) (z : K) : K :=
  ∑ i : Fin n, (-1 : K) ^ (i : ℕ) * z ^ (2 * j i)

private def diff {n : ℕ} (j : Fin n → ℕ) (i k : Fin n) : ℤ :=
  ((2 * j i : ℕ) : ℤ) - ((2 * j k : ℕ) : ℤ)

/-- The real polynomial obtained by pairing opposite Laurent exponents. -/
def angularSquare {n : ℕ} (j : Fin n → ℕ) : ℝ[X] :=
  ∑ i : Fin n, ∑ k : Fin n,
    C ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (k : ℕ)) * Chebyshev.T ℝ (diff j i k)

private lemma chebyshev_at_inv {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    (Chebyshev.T ℂ m).eval ((z + z⁻¹) / 2) = (z ^ m + (z ^ m)⁻¹) / 2 := by
  simpa only [Complex.cosh, Complex.exp_neg, Complex.exp_int_mul, Complex.exp_log hz] using
    Chebyshev.T_complex_cosh (Complex.log z) m

/-- The symmetric Laurent product is a polynomial in the half-trace. -/
theorem angularSquare_aeval {n : ℕ} (j : Fin n → ℕ) {z : ℂ} (hz : z ≠ 0) :
    aeval ((z + z⁻¹) / 2) (angularSquare j) = word j z * word j z⁻¹ := by
  let a (i : Fin n) := (-1 : ℂ) ^ (i : ℕ) * z ^ (2 * j i)
  let b (i : Fin n) := (-1 : ℂ) ^ (i : ℕ) * z⁻¹ ^ (2 * j i)
  calc
    _ = ∑ i, ∑ k, (a i * b k + a k * b i) / 2 := by
      simp only [angularSquare, map_sum, map_mul, map_pow, map_neg, map_one,
        Chebyshev.aeval_T, chebyshev_at_inv hz]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      simp only [diff, zpow_sub₀ hz, zpow_natCast, inv_div, a, b, inv_pow]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change ((_ * _ + _ * _) / 2 : ℂ) = (∑ i, a i) * ∑ i, b i
      ring

private lemma angularSquare_eval_of_trace {n : ℕ} (j : Fin n → ℕ) {t : ℝ} {z : ℂ}
    (hz : z ≠ 0) (ht : (z + z⁻¹) / 2 = (t : ℂ)) :
    (↑((angularSquare j).eval t) : ℂ) = word j z * word j z⁻¹ := by
  have h := angularSquare_aeval j hz
  rw [ht] at h
  exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) t (angularSquare j)).symm.trans h

/-! ## Global nonnegativity -/

/-- An odd alternating sum of monotone positive terms can be paired starting from
one end or the other. These two bounds keep the unpaired endpoint explicit. -/
private lemma alt_bounds (l : ℕ) (f : Fin (2 * l + 1) → ℝ) :
    (Monotone f → f 0 ≤ ∑ i : Fin (2 * l + 1), (-1 : ℝ) ^ (i : ℕ) * f i) ∧
    (Antitone f → f (Fin.last (2 * l)) ≤ ∑ i : Fin (2 * l + 1), (-1 : ℝ) ^ (i : ℕ) * f i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let g (i : Fin (2 * l + 1)) := f i.castSucc.castSucc
    have hs : (∑ i : Fin (2 * (l + 1) + 1), (-1 : ℝ) ^ (i : ℕ) * f i) =
        (∑ i : Fin (2 * l + 1), (-1 : ℝ) ^ (i : ℕ) * g i) - f (Fin.last (2 * l + 1)).castSucc +
          f (Fin.last (2 * l + 2)) := by
      change (∑ i : Fin ((2 * l + 1) + 1 + 1), (-1 : ℝ) ^ i.val * f i) = _
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := 2 * l + 1)]
      simp [g, pow_add, pow_mul, sub_eq_add_neg]
    rw [hs]
    constructor
    · intro hf
      have hg := (ih g).1 (fun i k h ↦ hf (show i.castSucc.castSucc ≤ k.castSucc.castSucc from h))
      change f 0 ≤ _ at hg
      have hle := hf (Fin.le_last (Fin.last (2 * l + 1)).castSucc)
      linarith
    · intro hf
      have hg := (ih g).2 (fun i k h ↦ hf (show i.castSucc.castSucc ≤ k.castSucc.castSucc from h))
      have hle : f (Fin.last (2 * l + 1)).castSucc ≤ g (Fin.last (2 * l)) :=
        hf (show (Fin.last (2 * l)).castSucc.castSucc ≤ (Fin.last (2 * l + 1)).castSucc from
          (Fin.le_last _ : (Fin.last (2 * l)).castSucc ≤ Fin.last (2 * l + 1)))
      change f (Fin.last (2 * l + 2)) ≤ _
      linarith

/-- The even powers give positive alternating sums on both real branches,
regardless of the sign of the real argument. -/
theorem word_pos_real {l : ℕ} (j : Fin (2 * l + 1) → ℕ) (hj : Monotone j)
    {z : ℝ} (hz : z ≠ 0) : 0 < word j z := by
  let f (i : Fin (2 * l + 1)) := (z ^ 2) ^ j i
  have hpos (i) : 0 < f i := pow_pos (sq_pos_of_ne_zero hz) _
  simp only [word, pow_mul]
  rcases le_total 1 (z ^ 2) with h | h
  · exact (hpos 0).trans_le ((alt_bounds l f).1 (fun _ _ hle ↦ pow_le_pow_right₀ h (hj hle)))
  · exact (hpos _).trans_le ((alt_bounds l f).2 (fun _ _ hle ↦ pow_le_pow_of_le_one (sq_nonneg _) h (hj hle)))

/-- On the unit circle, inversion is conjugation, giving a squared modulus. -/
theorem angularSquare_eval_unit {n : ℕ} (j : Fin n → ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (angularSquare j).eval z.re = ‖word j z‖ ^ 2 := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have ht : (z + z⁻¹) / 2 = (z.re : ℂ) := by
    rw [Complex.inv_eq_conj hz, Complex.add_conj]; push_cast; ring
  have he := angularSquare_eval_of_trace j hne ht
  have hc : conj (word j z) = word j (conj z) := by simp [word]
  rw [Complex.inv_eq_conj hz, ← hc, Complex.mul_conj, ← Complex.sq_norm] at he
  exact Complex.ofReal_injective he

/-- The point of the upper semicircle with real part `t`, when `|t| ≤ 1`. -/
def circlePoint (t : ℝ) : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩

theorem circlePoint_eq (t : ℝ) :
    circlePoint t = (t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) := by
  apply Complex.ext <;> simp [circlePoint]

theorem norm_circlePoint {t : ℝ} (ht : |t| ≤ 1) : ‖circlePoint t‖ = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht))
  have h : ‖circlePoint t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change t * t + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1
    nlinarith
  nlinarith [norm_nonneg (circlePoint t)]

private lemma exists_real_trace {t : ℝ} (ht : 1 ≤ |t|) :
    ∃ y : ℝ, y ≠ 0 ∧ (y + y⁻¹) / 2 = t := by
  let s := Real.sqrt (t ^ 2 - 1)
  have hs : s ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.mpr ((one_le_sq_iff_one_le_abs _).mpr ht))
  have hprod : (t + s) * (t - s) = 1 := by nlinarith
  refine ⟨t + s, left_ne_zero_of_mul_eq_one hprod, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hprod]; ring

/-- Nonnegativity holds on the *whole* real line, not only on `[-1,1]`. -/
theorem angularSquare_nonneg {l : ℕ} (j : Fin (2 * l + 1) → ℕ) (hj : Monotone j)
    (t : ℝ) : 0 ≤ (angularSquare j).eval t := by
  rcases le_total |t| 1 with h | h
  · exact (angularSquare_eval_unit j (norm_circlePoint h)).symm ▸ sq_nonneg _
  · obtain ⟨y, hy, ht⟩ := exists_real_trace h
    have htc : ((y : ℂ) + (y : ℂ)⁻¹) / 2 = (t : ℂ) := by exact_mod_cast ht
    have he := angularSquare_eval_of_trace j (Complex.ofReal_ne_zero.mpr hy) htc
    have hc (r : ℝ) : word j (r : ℂ) = (word j r : ℝ) := by simp [word]
    rw [← Complex.ofReal_inv, hc, hc, ← Complex.ofReal_mul] at he
    rw [Complex.ofReal_injective he]
    exact (mul_pos (word_pos_real j hj hy) (word_pos_real j hj (inv_ne_zero hy))).le

/-! ## The outermost exponent -/

private lemma dist_bounds {a b x y : ℕ} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    ((x : ℤ) - y).natAbs ≤ b - a ∧
      (((x : ℤ) - y).natAbs = b - a → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  rcases Int.natAbs_eq ((x : ℤ) - y) with h | h <;> omega

private lemma dist_ends (a b : ℕ) (h : a ≤ b) : ((a : ℤ) - b).natAbs = b - a := by
  rcases Int.natAbs_eq ((a : ℤ) - b) with h' | h' <;> omega

private lemma leading_T_pos (m : ℤ) : 0 < (Chebyshev.T ℝ m).coeff m.natAbs := by
  rw [← Chebyshev.natDegree_T ℝ m, coeff_natDegree, Chebyshev.leadingCoeff_T]; positivity

/-- The only pairs reaching the extreme exponent are the endpoints in one order
or the other. Their signs are both positive, so there is no top-degree cancellation. -/
theorem angularSquare_natDegree {l : ℕ} (j : Fin (2 * l + 1) → ℕ) (hj : StrictMono j) :
    (angularSquare j).natDegree = 2 * (j (Fin.last (2 * l)) - j 0) := by
  classical
  let e := Fin.last (2 * l)
  let d := 2 * j e - 2 * j 0
  let term (i k : Fin (2 * l + 1)) :=
    C ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ k.val) * Chebyshev.T ℝ (diff j i k)
  have hb (i : Fin (2 * l + 1)) : 2 * j 0 ≤ 2 * j i ∧ 2 * j i ≤ 2 * j e :=
    ⟨Nat.mul_le_mul_left _ (hj.monotone (Fin.zero_le i)),
      Nat.mul_le_mul_left _ (hj.monotone (Fin.le_last i))⟩
  have hle (i k) : (diff j i k).natAbs ≤ d := (dist_bounds (hb i) (hb k)).1
  have hp (i k : Fin (2 * l + 1)) (h : (diff j i k).natAbs = d) : 0 < (term i k).coeff d := by
    have hs : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ k.val = 1 := by
      rcases (dist_bounds (hb i) (hb k)).2 h with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · have h1 : i = 0 := hj.injective (by omega)
        have h2 : k = e := hj.injective (by omega)
        simp [h1, h2, e, pow_mul]
      · have h1 : i = e := hj.injective (by omega)
        have h2 : k = 0 := hj.injective (by omega)
        simp [h1, h2, e, pow_mul]
    simpa only [term, coeff_C_mul, hs, one_mul, ← h] using leading_T_pos (diff j i k)
  have hn (i k) : 0 ≤ (term i k).coeff d := by
    rcases (hle i k).lt_or_eq with h | h
    · have hdeg : (term i k).natDegree < d :=
        (natDegree_C_mul_le _ _).trans_lt ((Chebyshev.natDegree_T ℝ _).trans_lt h)
      rw [coeff_eq_zero_of_natDegree_lt hdeg]
    · exact (hp i k h).le
  rw [Nat.mul_sub]
  change (∑ i, ∑ k, term i k).natDegree = d
  apply le_antisymm
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans ((Chebyshev.natDegree_T ℝ _).trans_le (hle i k))
  · apply le_natDegree_of_ne_zero
    simp only [finsetSum_coeff]
    apply ne_of_gt
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg (fun k _ ↦ hn i k)) ⟨0, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun k _ ↦ hn 0 k)
      ⟨e, Finset.mem_univ _, hp 0 e (dist_ends _ _ (hb e).1)⟩

/-! ## The angular step -/

private lemma factor_natDegree_pos {q : ℝ[X]} (hq : 0 < q.natDegree) {P : ℂ[X]}
    (hf : ∀ t : ℝ, q.eval t = ‖P.eval (t : ℂ)‖ ^ 2) : 0 < P.natDegree := by
  by_contra! h0
  have hc := eq_C_of_natDegree_le_zero h0
  have he : q = C (‖P.coeff 0‖ ^ 2) := Polynomial.funext fun t ↦ by
    rw [hf t, eval_C, congrArg (eval (t : ℂ)) hc, eval_C]
  simp [he] at hq

/-- A single nonconstant complex polynomial works simultaneously for every unit `z`. -/
theorem exists_unit_word_polynomial {l : ℕ} (hl : 1 ≤ l) (j : Fin (2 * l + 1) → ℕ)
    (hj : StrictMono j) : ∃ P : ℂ[X], 0 < P.natDegree ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval (z.re : ℂ)‖ = ‖word j z‖ := by
  obtain ⟨P, hf⟩ := exists_norm_sq_factor (angularSquare j) (angularSquare_nonneg j hj.monotone)
  have hlt : (0 : Fin (2 * l + 1)) < Fin.last (2 * l) := by change 0 < 2 * l; omega
  have hq : 0 < (angularSquare j).natDegree := by
    rw [angularSquare_natDegree j hj]; exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (hj hlt))
  exact ⟨P, factor_natDegree_pos hq hf, fun z hz ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((hf z.re).symm.trans (angularSquare_eval_unit j hz))⟩

/-- For any strictly increasing odd word of length at least three, the upper-semicircle
alternating sum has the same modulus as a nonconstant complex polynomial in `t`.
The endpoints are included. The index function `j` is the finite list in zero-based order. -/
theorem exists_altPolynomial {l : ℕ} (hl : 1 ≤ l) (j : Fin (2 * l + 1) → ℕ)
    (hj : StrictMono j) : ∃ P : ℂ[X], 0 < P.natDegree ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖P.eval (t : ℂ)‖ = ‖∑ k : Fin (2 * l + 1), (-1 : ℂ) ^ k.val *
        ((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)) ^ (2 * j k)‖ := by
  obtain ⟨P, hp, h⟩ := exists_unit_word_polynomial hl j hj
  refine ⟨P, hp, fun t ht ↦ ?_⟩
  have he := h (circlePoint t) (norm_circlePoint ht)
  change ‖P.eval (t : ℂ)‖ = ‖word j (circlePoint t)‖ at he
  simpa only [circlePoint_eq, word] using he

end HNAltPolynomial
