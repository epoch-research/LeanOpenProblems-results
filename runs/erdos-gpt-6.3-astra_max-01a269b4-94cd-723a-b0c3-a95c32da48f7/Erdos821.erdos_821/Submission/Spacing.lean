import Submission.Basic

/-! The large sieve for real frequencies separated modulo one, with an explicit logarithmic loss. -/

noncomputable section
namespace E821
open Finset Real
open scoped ComplexConjugate

/-- Geometric progression bound in terms of the distance to the nearest integer. -/
lemma geom_bound (x δ : ℝ) (hδ : 0 < δ) (hx : ∀ a : ℤ, δ ≤ |x - a|) (N : ℕ) :
    ‖∑ n ∈ range N, e ((n : ℝ) * x)‖ ≤ 1 / δ := by
  let z : ℝ := x - round x
  have hz : |π * z| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le).trans_eq (by ring)
  have hsin := Real.mul_abs_le_abs_sin hz
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hsin
  have he : e x = e z := by simp [z, e_sub]
  have hden : 2 * δ ≤ ‖e x - 1‖ := by
    rw [he, e, fourierChar_apply, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show 2 * π * z / 2 = π * z by ring]
    have : δ ≤ |z| := hx (round x)
    linarith
  simp_rw [e_nat_mul]
  have hnum : ‖∑ n ∈ range N, e x ^ n‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    norm_num [norm_pow]
  apply (le_div_iff₀ hδ).2
  linarith [mul_le_mul_of_nonneg_left hden (norm_nonneg (∑ n ∈ range N, e x ^ n))]

variable {ι : Type*}

/-- Count by annuli of width `δ / 2`. Only one point can be in the central interval;
all other annuli have at most one point on each side of zero. -/
private lemma sum_separated (s : Finset ι) (z w : ι → ℝ) (δ B : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |z i - z j|)
    (hz : ∀ i, |z i| ≤ 1 / 2) (hw : ∀ i, w i ≤ B)
    (hw' : ∀ i, 0 < |z i| → w i ≤ 1 / |z i|) :
    ∑ i ∈ s, w i ≤ B + 100 * (1 + log δ⁻¹) / δ := by
  let k (i : ι) := ⌊2 * |z i| / δ⌋₊
  let t (m : ℕ) := s.filter fun i => k i = m
  have hmem : ∀ i ∈ s, k i ∈ range (⌊δ⁻¹⌋₊ + 1) := by
    intro i _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (by rw [← one_div]; gcongr; linarith [hz i])
  have bounds (m : ℕ) (i : ι) (hi : i ∈ t m) :
      (m : ℝ) * δ ≤ 2 * |z i| ∧ 2 * |z i| < (m + 1 : ℝ) * δ := by
    rw [← (mem_filter.mp hi).2]
    exact ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)⟩
  have hzero : ∑ i ∈ t 0, w i ≤ B := by
    have hc : (t 0).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      by_contra hij
      have h := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
      have hi' := (bounds 0 i hi).2
      have hj' := (bounds 0 j hj).2
      norm_num at hi' hj'
      linarith [abs_sub (z i) (z j)]
    refine (sum_le_card_nsmul (t 0) w B (fun i _ => hw i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hB (by exact_mod_cast hc)
  have hcard (m : ℕ) : (t m).card ≤ 2 := by
    rw [← Fintype.card_bool, ← card_univ]
    refine card_le_card_of_injOn (fun i => decide (0 ≤ z i)) (fun _ _ => mem_univ _) ?_
    intro i hi j hj hij
    have hs := decide_eq_decide.mp hij
    by_contra hne
    have h := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
    obtain ⟨hi₁, hi₂⟩ := bounds m i hi
    obtain ⟨hj₁, hj₂⟩ := bounds m j hj
    apply h.not_gt
    by_cases hp : 0 ≤ z i
    · rw [abs_of_nonneg hp] at hi₁ hi₂
      rw [abs_of_nonneg (hs.mp hp)] at hj₁ hj₂
      apply abs_sub_lt_iff.mpr; constructor <;> linarith
    · rw [abs_of_neg (lt_of_not_ge hp)] at hi₁ hi₂
      rw [abs_of_neg (lt_of_not_ge (mt hs.mpr hp))] at hj₁ hj₂
      apply abs_sub_lt_iff.mpr; constructor <;> linarith
  have hpos (m : ℕ) : ∑ i ∈ t (m+1), w i ≤ 4 / δ * ((↑(m+1) : ℝ)⁻¹) := by
    let a : ℝ := ↑(m+1)
    have ha : 0 < a := by unfold a; positivity
    have hub : ∀ i ∈ t (m+1), w i ≤ 1 / (a * δ / 2) := by
      intro i hi
      have hl : a * δ / 2 ≤ |z i| := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm |z i|]
        exact (bounds (m+1) i hi).1
      exact (hw' i (lt_of_lt_of_le (by positivity) hl)).trans
        (one_div_le_one_div_of_le (by positivity) hl)
    refine (sum_le_card_nsmul _ _ _ hub).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ 2 * (1 / (a * δ / 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard (m+1)) (by positivity)
      _ = 4 / δ * a⁻¹ := by ring
  rw [← sum_fiberwise_of_maps_to hmem w, sum_range_succ', add_comm]
  refine add_le_add hzero ((sum_le_sum fun m _ => hpos m).trans ?_)
  rw [← mul_sum]
  have hd := (one_le_inv₀ hδ).mpr hδ1
  have hh := harmonic_floor_le_one_add_log _ hd
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    _ ≤ 4 / δ * (1 + log δ⁻¹) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 4 * (1 + log δ⁻¹) / δ := by ring
    _ ≤ _ := by have := log_nonneg hd; gcongr; norm_num

/-- Row bound for the Dirichlet kernel, even when its centre is not one of the frequencies. -/
lemma bilin_bound (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℤ, δ ≤ |x i - x j - a|)
    (N : ℕ) (y : ℝ) :
    ∑ i ∈ s, ‖∑ n ∈ range N, e ((n : ℝ) * (x i - y))‖ ≤
      (N : ℝ) + 100 * (1 + log δ⁻¹) / δ := by
  let z (i : ι) := x i - y - round (x i - y)
  refine sum_separated s z _ δ N hδ hδ1 (by positivity) ?_ (fun i => abs_sub_round _) ?_ ?_
  · intro i hi j hj hij
    convert hsep i hi j hj hij (round (x i - y) - round (x j - y)) using 2
    unfold z
    push_cast
    ring
  · intro i
    refine (norm_sum_le _ _).trans ?_
    simp
  · intro i hi
    exact geom_bound (x i - y) |z i| hi (round_le _) N

/-- Schur's estimate for a kernel with symmetric absolute value. -/
private lemma schur_bound (s : Finset ι) (K : ι → ι → ℂ) (B : ℝ)
    (hsym : ∀ i j, ‖K i j‖ = ‖K j i‖) (hrow : ∀ j, ∑ i ∈ s, ‖K i j‖ ≤ B)
    (g : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s, g i * conj (g j) * K i j‖ ≤ B * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  let q (i j : ι) := ‖g j‖ ^ 2 * ‖K i j‖
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (q i j + q j i) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      dsimp only [q]
      rw [norm_mul, norm_mul, Complex.norm_conj, hsym j i, ← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖g i‖ - ‖g j‖)]) (norm_nonneg _)
    _ = ∑ j ∈ s, ∑ i ∈ s, q i j := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := q), add_self_div_two]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      dsimp only [q]
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)

private lemma cast_energy (s : Finset ι) (a : ι → ℂ) :
    (↑(∑ i ∈ s, ‖a i‖ ^ 2) : ℂ) = ∑ i ∈ s, a i * conj (a i) := by
  simp only [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Dual large sieve: square-sum a superposition of separated exponentials. -/
theorem spacing_dual (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℤ, δ ≤ |x i - x j - a|)
    (N : ℕ) (g : ι → ℂ) :
    ∑ n ∈ range N, ‖∑ i ∈ s, g i * e ((n : ℝ) * x i)‖ ^ 2 ≤
      ((N : ℝ) + 100 * (1 + log δ⁻¹) / δ) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  let K (i j : ι) := ∑ n ∈ range N, e ((n : ℝ) * (x i - x j))
  have hsym (i j : ι) : ‖K i j‖ = ‖K j i‖ := by
    rw [← Complex.norm_conj (K j i)]
    simp only [K, map_sum, ← e_neg, ← mul_neg, neg_sub]
  let a (n : ℕ) := ∑ i ∈ s, g i * e ((n : ℝ) * x i)
  have hexp : (↑(∑ n ∈ range N, ‖a n‖ ^ 2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, g i * conj (g j) * K i j := by
    rw [cast_energy]
    simp only [a, map_sum, map_mul, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [K]
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sub, e_sub]
    ring
  have h := schur_bound s K _ hsym (fun j => bilin_bound s x δ hδ hδ1 hsep N (x j)) g
  rw [← hexp, Complex.norm_of_nonneg (by positivity)] at h
  exact h

/-- Large sieve for sampling a trigonometric polynomial at points separated modulo one. -/
theorem spacing (s : Finset ι) (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℤ, δ ≤ |x i - x j - a|)
    (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ s, ‖∑ n ∈ range N, f n * e ((n : ℝ) * x i)‖ ^ 2 ≤
      ((N : ℝ) + 100 * (1 + log δ⁻¹) / δ) * ∑ n ∈ range N, ‖f n‖ ^ 2 := by
  let a (i : ι) := ∑ n ∈ range N, f n * e ((n : ℝ) * x i)
  let b (n : ℕ) := ∑ i ∈ s, conj (a i) * e ((n : ℝ) * x i)
  have hid : (↑(∑ i ∈ s, ‖a i‖ ^ 2) : ℂ) = ∑ n ∈ range N, f n * b n := by
    rw [cast_energy]
    simp only [b, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [a]
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    ring
  have hdual := spacing_dual s x δ hδ hδ1 hsep N (fun i => conj (a i))
  simp only [Complex.norm_conj] at hdual
  have hcs := ccs (range N) f b
  have hA : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := by positivity
  rw [← hid, Complex.norm_of_nonneg hA] at hcs
  rcases hA.eq_or_lt with h0 | hp
  · rw [← h0]
    have := log_nonneg ((one_le_inv₀ hδ).mpr hδ1)
    positivity
  · apply le_of_mul_le_mul_right _ hp
    rw [← pow_two, mul_assoc, mul_left_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_left hdual (by positivity))

end E821
