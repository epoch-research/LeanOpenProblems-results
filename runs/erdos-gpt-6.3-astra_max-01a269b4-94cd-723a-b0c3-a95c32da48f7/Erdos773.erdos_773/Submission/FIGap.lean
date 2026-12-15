import Submission.FourierData
import Submission.Weyl

/-! # A large sieve bound for rational gaps

For each frequency in the sampling grid, bound the sum of squares at its rational
translates by a Gram matrix estimate and duality. Integer-equivalent gaps contribute
only a bounded number of exceptional entries to each row. We then average against
the unshifted Fourier mass using orthogonality on the grid.
-/

noncomputable section
open Finset
namespace E773.FI
namespace Gap

variable {n D : ℕ} {S : Finset ℝ}

private def Shift (D : ℕ) (b : ℝ) : Prop :=
  -1 ≤ b ∧ b ≤ 2 ∧ ∃ (q : ℕ) (z : ℤ), 0 < q ∧ q ≤ D ∧ (q:ℝ)*b = z

/-- Count possible least or non-least representatives by their numerator and denominator. -/
private lemma card_le (hd : 0 < D) (hs : ∀ b ∈ S, Shift D b) : S.card ≤ 5 * D^2 := by
  classical
  let P := Icc 1 D ×ˢ bs (2*D)
  have hsub : S ⊆ P.image (fun p : ℕ × ℤ => (p.2:ℝ) / p.1) := by
    intro b hb
    obtain ⟨hl,hu,q,z,hq,hqD,hz⟩ := hs b hb
    refine mem_image.mpr ⟨(q,z), mem_product.mpr ⟨mem_Icc.mpr ⟨hq,hqD⟩, ?_⟩, ?_⟩
    · change z ∈ bs (2*D)
      rw [mem_bs_abs]
      have h : |(z:ℝ)| ≤ 2 * D := by
        rw [← hz, abs_mul, Nat.abs_cast, mul_comm]
        exact mul_le_mul (abs_le.mpr ⟨by linarith,hu⟩) (by exact_mod_cast hqD)
          (by positivity) (by norm_num)
      exact_mod_cast h
    · change (z:ℝ) / q = b
      rw [← hz, mul_div_cancel_left₀ _ (by positivity)]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [P, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_bs]
  nlinarith

/-- A nonintegral difference is at distance at least `1/D²` from every integer. -/
private lemma separation {b c : ℝ} (hb : Shift D b) (hc : Shift D c)
    {k : ℤ} (hne : c - b ≠ (k:ℝ)) : 1 ≤ (D:ℝ)^2 * |c - b - k| := by
  obtain ⟨_,_,q,z,hq,hqD,hz⟩ := hb
  obtain ⟨_,_,r,w,hr,hrD,hw⟩ := hc
  let m : ℤ := q*w - r*z - (q:ℤ)*r*k
  have he : (m:ℝ) = (q:ℝ)*r*(c-b-k) := by
    dsimp [m]; push_cast; rw [← hw, ← hz]; ring
  have hm : m ≠ 0 := by
    have hm' : (m:ℝ) ≠ 0 := by
      rw [he]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
    exact_mod_cast hm'
  calc
    1 ≤ |(m:ℝ)| := by exact_mod_cast (le_of_not_gt (mt Int.abs_lt_one_iff.mp hm))
    _ = (q:ℝ)*r * |c-b-k| := by
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < (q:ℝ)*r)]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hqD hrD) (abs_nonneg _)

private lemma off_diag {b c : ℝ} (hb : Shift D b) (hc : Shift D c)
    (hne : c - b ≠ (round (c-b):ℝ)) :
    ‖∑ x ∈ bs n, e ((c-b)*x)‖ ≤ (D:ℝ)^2 := by
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr hne))
  refine le_trans ?_ (separation hb hc hne)
  simpa only [bs, Ico_add_one_right_eq_Icc, add_zero] using
    Weyl.linear_inverse (c-b) 0 (-(n:ℤ)) ((n:ℤ)+1)

/-- A Gram row has at most seven exceptional entries (integer differences in `[-3,3]`). -/
private lemma row_bound (hn : 0 < n) (hd : 0 < D) (hD : D^5 ≤ n)
    (hs : ∀ b ∈ S, Shift D b) (θ b : ℝ) (hb : b ∈ S) :
    ∑ c ∈ S, ‖∑ x ∈ bs n, e (-((θ+b)*x)) * star (e (-((θ+c)*x)))‖ ≤ 26 * (n:ℝ) := by
  classical
  have he (c : ℝ) (x : ℤ) : e (-((θ+b)*x)) * star (e (-((θ+c)*x))) = e ((c-b)*x) := by
    rw [← e_sub]; congr 1; ring
  simp_rw [he]
  let T := (bs 3).image fun k : ℤ => b + (k:ℝ)
  have hT : ((S.filter fun c => c ∈ T).card:ℝ) ≤ 7 := by
    have hsub : S.filter (fun c => c ∈ T) ⊆ T := fun _ h => (mem_filter.mp h).2
    have hcard : T.card ≤ 7 := card_image_le.trans (by norm_num)
    exact_mod_cast (card_le_card hsub).trans hcard
  have hS : (S.card:ℝ) ≤ 5 * (D:ℝ)^2 := by exact_mod_cast card_le hd hs
  have hpow : (D:ℝ)^4 ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right hd (by decide : 4 ≤ 5)).trans hD
  calc
    _ ≤ ∑ c ∈ S, ((if c ∈ T then (3:ℝ)*n else 0) + (D:ℝ)^2) := by
      refine sum_le_sum fun c hc => ?_
      split_ifs with h
      · refine (norm_sum_le _ _).trans (le_add_of_le_of_nonneg ?_ (sq_nonneg _))
        simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_bs_le hn
      · rw [zero_add]
        apply off_diag (hs b hb) (hs c hc)
        intro hh
        apply h
        refine mem_image.mpr ⟨round (c-b), ?_, by linarith⟩
        rw [mem_bs_abs]
        have ha : |(round (c-b):ℝ)| ≤ 3 := by
          rw [← hh, abs_le]
          constructor <;> linarith [(hs b hb).1, (hs b hb).2.1, (hs c hc).1, (hs c hc).2.1]
        exact_mod_cast ha
    _ = ((S.filter fun c => c ∈ T).card:ℝ) * (3*n) + (S.card:ℝ) * (D:ℝ)^2 := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ 7 * (3*(n:ℝ)) + 5 * (D:ℝ)^2 * (D:ℝ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hT (by positivity))
        (mul_le_mul_of_nonneg_right hS (sq_nonneg _))
    _ ≤ 26 * (n:ℝ) := by linarith

/-! ## The elementary Gram inequality and its dual -/

private lemma cast_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section Gram
variable {ι κ : Type*} (I : Finset ι) (X : Finset κ) (v : ι → κ → ℂ) {M : ℝ}

private def gram (i j : ι) := ∑ x ∈ X, v i x * star (v j x)

/-- Expand the square, then bound each cross-term using the two associated squares. -/
private lemma synthesis (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖gram X v i j‖ ≤ M) (w : ι → ℂ) :
    ∑ x ∈ X, ‖∑ i ∈ I, w i * v i x‖^2 ≤ M * ∑ i ∈ I, ‖w i‖^2 := by
  have hexp : ((∑ x ∈ X, ‖∑ i ∈ I, w i * v i x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, w i * star (w j) * gram X v i j := by
    simp only [Complex.ofReal_sum, cast_sq, star_sum, star_mul, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [gram, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hsym (i j : ι) : ‖gram X v j i‖ = ‖gram X v i j‖ := by
    rw [← norm_star (gram X v j i)]
    simp only [gram, star_sum, star_mul, star_star]
  let p (i j : ι) := ‖w i‖^2 * ‖gram X v i j‖
  have hterm (i j : ι) : ‖w i * star (w j) * gram X v i j‖ ≤ (p i j + p j i) / 2 := by
    simp only [norm_mul, norm_star, p]
    rw [hsym i j]
    linarith only [mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖w i‖ ‖w j‖)
      (norm_nonneg (gram X v i j))]
  calc
    _ = ‖∑ i ∈ I, ∑ j ∈ I, w i * star (w j) * gram X v i j‖ := by
      rw [← hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (p i j + p j i) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hterm i j)
    _ = ∑ i ∈ I, ∑ j ∈ I, p i j := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => p j i)]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      unfold p
      rw [← mul_sum, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)

/-- Apply synthesis to the conjugate of the output, then use Cauchy–Schwarz. -/
private lemma dual (hM : 0 ≤ M) (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖gram X v i j‖ ≤ M)
    (f : κ → ℂ) :
    ∑ i ∈ I, ‖∑ x ∈ X, f x * v i x‖^2 ≤ M * ∑ x ∈ X, ‖f x‖^2 := by
  let a (i : ι) := ∑ x ∈ X, f x * v i x
  let F (x : κ) := ∑ i ∈ I, star (a i) * v i x
  have hF : ∑ x ∈ X, ‖F x‖^2 ≤ M * ∑ i ∈ I, ‖a i‖^2 := by
    simpa only [norm_star] using synthesis I X v hrow (fun i => star (a i))
  have he : ∑ x ∈ X, f x * F x = ((∑ i ∈ I, ‖a i‖^2 : ℝ) : ℂ) := by
    simp only [F, mul_sum, Complex.ofReal_sum, cast_sq]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => lhs; unfold a
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  change (∑ i ∈ I, ‖a i‖^2) ≤ _
  rcases (show 0 ≤ ∑ i ∈ I, ‖a i‖^2 by positivity).eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ‖∑ x ∈ X, f x * F x‖^2 := by
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    _ ≤ (∑ x ∈ X, ‖f x‖ * ‖F x‖)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [norm_mul] using norm_sum_le X (fun x => f x * F x)
    _ ≤ (∑ x ∈ X, ‖f x‖^2) * ∑ x ∈ X, ‖F x‖^2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq (by ring)

end Gram

/-! ## Orthogonality and normalization -/

/-- On the full grid the Gram matrix on the input side is diagonal. -/
private lemma grid_row {p : ℕ} (hp : 2*n < p) (x : ℤ) (hx : x ∈ bs n) :
    ∑ y ∈ bs n, ‖gram (range p) (fun a j => e (-((j:ℝ)/p * a))) x y‖ ≤ (p:ℝ) := by
  rw [sum_eq_single_of_mem x hx]
  · simp only [gram, e_mul_star]
    simp
  intro y hy hyx
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t := ((y-x : ℤ) : ℝ) / p
  have he (j : ℕ) : e (-((j:ℝ)/p * x)) * star (e (-((j:ℝ)/p * y))) = e t ^ j := by
    rw [← e_sub, ← e_nat_mul]
    unfold t; push_cast; congr 1; ring
  have hne : e t ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := (e_eq_one_iff t).mp h
    have hd : (p:ℤ) ∣ y-x := by
      refine ⟨z, ?_⟩
      exact_mod_cast ((div_eq_iff hp'.ne').mp hz).trans (mul_comm _ _)
    apply hyx
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [mem_bs_bounds] at hx hy
    omega
  have hpow : e t ^ p = 1 := by
    rw [← e_nat_mul, mul_div_cancel₀ _ hp'.ne', e_intCast]
  rw [norm_eq_zero, gram]
  simp only [he]
  exact (mul_eq_zero.mp ((geom_sum_mul (e t) p).trans (sub_eq_zero.mpr hpow))).resolve_right
    (sub_ne_zero.mpr hne)

private lemma normalized {ι : Type*} {A M : ℝ} {f : Fn} (hn : 0 < n) (hf : Bounded A f)
    (I : Finset ι) (t : ι → ℝ) (hM : 0 ≤ M)
    (h : ∑ i ∈ I, ‖∑ x ∈ bs n, f x * e (-(t i * x))‖^2 ≤ M * ∑ x ∈ bs n, ‖f x‖^2) :
    ∑ i ∈ I, ‖ft n f (t i)‖^2 ≤ M / n * (3*A^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [ft, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [Minimize.sum_sq_eq _ hn'.ne']
  calc
    _ = M / n * Minimize.normSq (bs n) n f := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.normSq_le n) (by positivity)

end Gap

/-- Total correlation over all distinct real gaps with denominator at most `D`
in `[-1,2]`, allowing gaps equal modulo one. -/
theorem gap_bound {n D : ℕ} {A : ℝ} {f : Fn} (hn : 0 < n) (hd : 0 < D) (hD : D^5 ≤ n)
    (hf : Bounded A f) (S : Finset ℝ)
    (hs : ∀ b ∈ S, -1 ≤ b ∧ b ≤ 2 ∧ ∃ (q : ℕ) (z : ℤ), 0 < q ∧ q ≤ D ∧ (q:ℝ)*b = z) :
    ∑ b ∈ S, corr n f b ≤ 10000 * A^4 := by
  have hS : ∀ b ∈ S, Gap.Shift D b := hs
  have hshift (θ : ℝ) : ∑ b ∈ S, ‖ft n f (θ+b)‖^2 ≤ 78 * A^2 := by
    have hM : 0 ≤ 26 * (n:ℝ) := by positivity
    have h := Gap.dual S (bs n) (fun b x => e (-((θ+b)*x))) hM
      (Gap.row_bound hn hd hD hS θ) f
    refine (Gap.normalized hn hf S (fun b => θ+b) hM h).trans_eq ?_
    rw [mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
    ring
  have hp : 2*n < grid n := by unfold grid; omega
  have hg : ∑ j ∈ range (grid n), ‖ft n f ((j:ℝ)/grid n)‖^2 ≤
      (grid n:ℝ) / n * (3*A^2) := by
    apply Gap.normalized hn hf (range (grid n)) (fun j => (j:ℝ)/grid n) (by positivity)
    exact Gap.synthesis (bs n) (range (grid n)) (fun x j => e (-((j:ℝ)/grid n * x)))
      (Gap.grid_row hp) f
  unfold corr
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ (n:ℝ) / grid n * ∑ j ∈ range (grid n), ‖ft n f ((j:ℝ)/grid n)‖^2 * (78*A^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hshift _) (sq_nonneg _)
    _ ≤ (n:ℝ) / grid n * (((grid n:ℝ) / n * (3*A^2)) * (78*A^2)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by positivity))
        (by positivity)
    _ = 234 * A^4 := by
      have hp' : 0 < grid n := by omega
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end E773.FI
