import Submission.FourierData

/-! # Exact quadrature and alias symmetry

We factor the expansion into two finite Fourier calculations. Transforming the
shift of a multiplicative difference gives a pair of Fourier coefficients;
orthogonality on any sufficiently long translated grid combines two such pairs.
The two free shifts of the resulting parallelogram can be interchanged with the
outer multiplicative difference in the alias sum.
-/

noncomputable section
open Finset
namespace E773.FI
namespace Corr

variable {n L : ℕ} {f : Fn} {σ : ℝ}

/-- Characters selecting multiples of a positive modulus. -/
lemma char_sum {u : ℕ} (hu : 0 < u) (h : ℤ) :
    ∑ j ∈ range u, e ((j:ℝ) / u * h) = if (u:ℤ) ∣ h then (u:ℂ) else 0 := by
  have hu' : (u:ℝ) ≠ 0 := by positivity
  have root : e ((h:ℝ) / u) = 1 ↔ (u:ℤ) ∣ h := by
    rw [e_eq_one_iff]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z, ?_⟩
      exact_mod_cast ((div_eq_iff hu').mp hz).trans (mul_comm _ _)
    · rintro ⟨z,rfl⟩
      exact ⟨z, by rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hu']⟩
  have term (j : ℕ) : e ((j:ℝ) / u * h) = e ((h:ℝ) / u) ^ j := by
    rw [← e_nat_mul]; congr 1; ring
  simp_rw [term]
  split_ifs with hd
  · simp [root.mpr hd]
  · have hp : e ((h:ℝ) / u) ^ u = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ hu', e_intCast]
    exact (mul_eq_zero.mp ((geom_sum_mul _ u).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr (mt root.mp hd))

/-- Unnormalised Fourier transform. -/
def tr (n : ℕ) (f : Fn) (t : ℝ) : ℂ :=
  ∑ x ∈ bs n, f x * e (-(t * x))

/-- Fourier coefficient of a multiplicative difference, with the positive sign. -/
def dir (n : ℕ) (f : Fn) (ξ : ℝ) : Fn := fun z =>
  ∑ x ∈ bs n, diff f z x * e (ξ * x)

/-- The phase in `z` is retained when pairing coefficients. -/
def mix (n : ℕ) (f : Fn) (ξ b : ℝ) : ℂ :=
  ∑ z ∈ bs (2*n), dir n f ξ z * star (dir n f ξ z) * e (b * z)

/-- Shifting the interval by a point of `bs n` does not truncate the support
when we allow all shifts in `bs (2*n)`. -/
lemma tr_dir (hf : Supported n f) (ξ t : ℝ) :
    tr (2*n) (dir n f ξ) t = tr n f t * star (tr n f (t+ξ)) := by
  have shifts (x : ℤ) (hx : x ∈ bs n) :
      ∑ z ∈ bs (2*n), f (x+z) * e (-(t * ((x+z : ℤ) : ℝ))) = tr n f t := by
    have hsub : bs n ⊆ (bs (2*n)).image (fun z => x+z) := by
      intro y hy
      refine mem_image.mpr ⟨y-x, ?_, by ring⟩
      rw [mem_bs_bounds] at hx hy ⊢
      omega
    unfold tr
    rw [sum_subset (f := fun y => f y * e (-(t * y))) hsub
      (by intro y _ hy; rw [hf y hy, zero_mul]),
      sum_image (by intro z _ w _ he; exact add_left_cancel he)]
  have term (x z : ℤ) : diff f z x * e (ξ*x) * e (-(t*z)) =
      f (x+z) * e (-(t * ((x+z : ℤ) : ℝ))) * star (f x * e (-((t+ξ)*x))) := by
    have he : e (ξ*x) * e (-(t*z)) =
        e (-(t * ((x+z : ℤ) : ℝ))) * star (e (-((t+ξ)*x))) := by
      rw [← e_add, ← e_sub, Int.cast_add]; congr 1; ring
    rw [diff, mul_assoc, he, star_mul]; ring
  calc
    _ = ∑ x ∈ bs n, ∑ z ∈ bs (2*n), diff f z x * e (ξ*x) * e (-(t*z)) := by
      simp only [tr, dir, sum_mul]; rw [sum_comm]
    _ = ∑ x ∈ bs n, tr n f t * star (f x * e (-((t+ξ)*x))) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [term, ← sum_mul, shifts x hx]
    _ = _ := by rw [← mul_sum, ← star_sum]; rfl

lemma orthogonal (hL : 2*n < L) (hσ : σ = 1 ∨ σ = -1) (a : ℝ)
    {x y : ℤ} (hx : x ∈ bs n) (hy : y ∈ bs n) :
    ∑ j ∈ range L, e ((a + σ * ((j:ℝ)/L)) * ((y-x : ℤ) : ℝ)) =
      if y = x then (L:ℂ) else 0 := by
  by_cases he : y = x
  · simp [he]
  rw [if_neg he]
  have hd : ¬ (L:ℤ) ∣ y-x := by
    intro h
    apply he
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [mem_bs_bounds] at hx hy
    omega
  have hp : 0 < L := by omega
  simp only [add_mul, e_add, ← mul_sum]
  rcases hσ with rfl | rfl
  · simp only [one_mul, char_sum hp, if_neg hd, mul_zero]
  · simp only [one_mul, neg_mul, e_neg, ← star_sum, char_sum hp, if_neg hd, star_zero, mul_zero]

/-- Cross Parseval on a translated, possibly reversed grid. -/
lemma tr_pair (hL : 2*n < L) (f : Fn) (hσ : σ = 1 ∨ σ = -1) (a b : ℝ) :
    ∑ j ∈ range L, tr n f (a + σ * ((j:ℝ)/L)) * star (tr n f (a + σ * ((j:ℝ)/L) + b)) =
      (L:ℂ) * ∑ x ∈ bs n, f x * star (f x) * e (b*x) := by
  let v (t : ℝ) (x : ℤ) := f x * e (-(t * x))
  have term (t : ℝ) (x y : ℤ) : v t x * star (v (t+b) y) =
      f x * star (f y) * e (b*y) * e (t * ((y-x : ℤ) : ℝ)) := by
    have he : e (-(t*x)) * star (e (-((t+b)*y))) = e (b*y) * e (t * ((y-x : ℤ) : ℝ)) := by
      rw [← e_sub, ← e_add, Int.cast_sub]; congr 1; ring
    unfold v
    rw [star_mul, mul_comm _ (star (f y)), mul_mul_mul_comm, he, ← mul_assoc]
  change ∑ j ∈ range L, (∑ x ∈ bs n, v (a + σ * ((j:ℝ)/L)) x) *
      star (∑ y ∈ bs n, v (a + σ * ((j:ℝ)/L) + b) y) = _
  simp only [star_sum, sum_mul_sum, term]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · rw [← mul_sum, orthogonal hL hσ a hx hx, if_pos rfl, mul_comm]
  · intro y hy hne
    rw [← mul_sum, orthogonal hL hσ a hx hy, if_neg hne, mul_zero]

/-- The two products in a frequency parallelogram. -/
def block (G : ℝ → ℂ) (ξ b t : ℝ) : ℂ :=
  (G t * star (G (t+ξ))) * star (G (t+b) * star (G (t+b+ξ)))

lemma re_cast_mul (m : ℕ) (z : ℂ) : ((m:ℂ) * z).re = (m:ℝ) * z.re := by
  simp [Complex.mul_re]

lemma sample (hL : 4*n < L) (hf : Supported n f) (hσ : σ = 1 ∨ σ = -1) (a ξ b : ℝ) :
    ∑ j ∈ range L, (block (tr n f) ξ b (a + σ * ((j:ℝ)/L))).re =
      (L:ℝ) * (mix n f ξ b).re := by
  have h := tr_pair (n := 2*n) (L := L) (by omega) (dir n f ξ) hσ a b
  simp only [tr_dir hf] at h
  simpa only [block, mix, Complex.re_sum, re_cast_mul] using congrArg Complex.re h

lemma zero_block (G : ℝ → ℂ) (b t : ℝ) :
    (block G 0 b t).re = ‖G t‖^2 * ‖G (t+b)‖^2 := by
  have sqCast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : block G 0 b t = ((‖G t‖^2 * ‖G (t+b)‖^2 : ℝ) : ℂ) := by
    simp only [block, add_zero, Complex.ofReal_mul, sqCast, star_mul, star_star]
  rw [he, Complex.ofReal_re]

lemma sample_sq (hL : 4*n < L) (hf : Supported n f) (hσ : σ = 1 ∨ σ = -1) (a b : ℝ) :
    ∑ j ∈ range L, ‖tr n f (a + σ * ((j:ℝ)/L))‖^2 * ‖tr n f (a + σ * ((j:ℝ)/L) + b)‖^2 =
      (L:ℝ) * (mix n f 0 b).re := by
  simpa only [zero_block] using sample hL hf hσ a 0 b

/-- The `ft` convention restricts to `bs n`, so no support hypothesis is needed. -/
lemma sample_ft (hL : 4*n < L) (f : Fn) (hσ : σ = 1 ∨ σ = -1) (a b : ℝ) :
    ∑ j ∈ range L, ‖ft n f (a + σ * ((j:ℝ)/L))‖^2 * ‖ft n f (a + σ * ((j:ℝ)/L) + b)‖^2 =
      (L:ℝ) * (((n:ℝ)⁻¹)^4 * (mix n (cut n f) 0 b).re) := by
  have point (t : ℝ) : ft n f t = (n:ℂ)⁻¹ * tr n (cut n f) t := by
    unfold ft tr
    refine congrArg (_ * ·) (sum_congr rfl fun x hx => ?_)
    rw [cut_of_mem hx]
  calc
    _ = ((n:ℝ)⁻¹)^4 * ∑ j ∈ range L, ‖tr n (cut n f) (a + σ * ((j:ℝ)/L))‖^2 *
        ‖tr n (cut n f) (a + σ * ((j:ℝ)/L) + b)‖^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [point, norm_mul, norm_inv, Complex.norm_natCast]
      ring
    _ = _ := by rw [sample_sq hL (supported_cut n f) hσ]; ring

lemma long_grid (n : ℕ) : 4*n < grid n := by unfold grid; omega

lemma corr_eq (n : ℕ) (f : Fn) (b : ℝ) :
    corr n f b = (n:ℝ) * (((n:ℝ)⁻¹)^4 * (mix n (cut n f) 0 b).re) := by
  have h := sample_ft (long_grid n) f (σ := 1) (Or.inl rfl) 0 b
  simp only [zero_add, one_mul] at h
  rw [corr, h, ← mul_assoc, div_mul_cancel₀ _ (show (grid n:ℝ) ≠ 0 by unfold grid; positivity)]

end Corr

/-- Exact fourth-moment quadrature on an arbitrary translate of a grid of either
orientation. The function need not be supported on the sampling interval. -/
theorem corr_grid {n L : ℕ} (hL : 4*n < L) (f : Fn) {s : ℝ} (hs : s = 1 ∨ s = -1) (a b : ℝ) :
    ∑ j ∈ range L, ‖ft n f (a + s * ((j:ℝ)/L))‖^2 * ‖ft n f (a + s * ((j:ℝ)/L) + b)‖^2 =
      (L:ℝ) / n * corr n f b := by
  by_cases hn : n = 0
  · simp [hn, ft]
  rw [Corr.sample_ft hL f hs, Corr.corr_eq, ← mul_assoc ((L:ℝ) / n),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Interchange the two spectral factors by translating the grid by `-b`. -/
theorem corr_neg (n : ℕ) (f : Fn) (b : ℝ) : corr n f (-b) = corr n f b := by
  by_cases hn : n = 0
  · simp [hn, corr]
  apply mul_left_cancel₀ (show (grid n:ℝ) / n ≠ 0 by unfold grid; positivity)
  rw [← corr_grid (Corr.long_grid n) f (s := 1) (Or.inl rfl) 0 (-b),
      ← corr_grid (Corr.long_grid n) f (s := 1) (Or.inl rfl) (-b) b]
  simp only [one_mul, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [add_comm (-b), add_assoc _ (-b) b, neg_add_cancel, add_zero, mul_comm]

theorem corr_even (n : ℕ) (f : Fn) : Function.Even (corr n f) := corr_neg n f

namespace Corr

variable {n u : ℕ} {f : Fn}

/-- Pair the factors on the diagonals of the frequency parallelogram. -/
lemma block_le (G : ℝ → ℂ) (ξ b t : ℝ) :
    2 * (block G ξ b t).re ≤
      ‖G t‖^2 * ‖G (t+b+ξ)‖^2 + ‖G (t+b)‖^2 * ‖G (t+ξ)‖^2 := by
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [block, norm_mul, norm_star]
  calc
    _ = 2 * (‖G t‖ * ‖G (t+b+ξ)‖) * (‖G (t+b)‖ * ‖G (t+ξ)‖) := by ring
    _ ≤ _ := by
      simpa only [mul_pow] using two_mul_le_add_sq (‖G t‖ * ‖G (t+b+ξ)‖) (‖G (t+b)‖ * ‖G (t+ξ)‖)

/-- Sample the second diagonal on the translate by `b`, making the two
separations `ξ+b` and `ξ-b`. -/
lemma mix_le (hf : Supported n f) (ξ b : ℝ) :
    2 * (mix n f ξ b).re ≤ (mix n f 0 (ξ+b)).re + (mix n f 0 (ξ-b)).re := by
  have hs : (1:ℝ) = 1 ∨ (1:ℝ) = -1 := Or.inl rfl
  have hg := long_grid n
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < grid n by unfold grid; positivity)).mp
  rw [mul_left_comm, mul_add, ← sample hg hf hs 0 ξ b,
    ← sample_sq hg hf hs 0 (ξ+b), ← sample_sq hg hf hs b (ξ-b), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [one_mul, zero_add]
  let t := (j:ℝ) / grid n
  rw [show t + (ξ+b) = t+b+ξ by ring, add_comm b t, show t+b+(ξ-b) = t+ξ by ring]
  exact block_le _ _ _ _

lemma n3_corr (hn : 0 < n) (hf : Supported n f) (b : ℝ) :
    (n:ℝ)^3 * corr n f b = (mix n f 0 b).re := by
  rw [corr_eq, hf.cut_eq]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

lemma supp_diff (hf : Supported n f) (z : ℤ) : Supported n (diff f z) := by
  intro x hx
  simp [diff, hf x hx]

/-- Expand the square by the shift `h` between the two copies of `x`.
This is the same shift transform as before, now at frequency `-ξ`. -/
lemma dir_sq (hf : Supported n f) (ξ : ℝ) (z : ℤ) :
    dir n f ξ z * star (dir n f ξ z) =
      ∑ h ∈ bs (2*n), (∑ x ∈ bs n, diff (diff f z) h x) * e (ξ*h) := by
  have h := tr_dir (supp_diff hf z) 0 (-ξ)
  simp only [tr, dir, zero_mul, e_zero, mul_one, add_zero, neg_mul, neg_neg] at h
  exact h.symm

def layer (n : ℕ) (f : Fn) (h : ℤ) (b : ℝ) : ℂ :=
  ∑ z ∈ bs (2*n), (∑ x ∈ bs n, diff (diff f z) h x) * e (b*z)

lemma mix_layer (hf : Supported n f) (ξ b : ℝ) :
    mix n f ξ b = ∑ h ∈ bs (2*n), e (ξ*h) * layer n f h b := by
  simp only [mix, layer, dir_sq hf, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  ring

lemma diff_comm (f : Fn) (a b : ℤ) : diff (diff f a) b = diff (diff f b) a := by
  funext x
  simp only [diff, star_mul, star_star]
  rw [show x+b+a = x+a+b by omega]
  ring

/-- The third differences are symmetric in the outer and inner shifts. -/
lemma layer_swap (n : ℕ) (f : Fn) (h r : ℤ) (b : ℝ) :
    layer n (diff f h) r b = layer n (diff f r) h b := by
  unfold layer
  refine sum_congr rfl fun z _ => ?_
  rw [diff_comm f h z, diff_comm (diff f z) h r, diff_comm f z r]

lemma filter_char (hu : 0 < u) (S : Finset ℤ) (g : Fn) :
    (u:ℂ) * ∑ h ∈ S.filter (fun h => (u:ℤ) ∣ h), g h =
      ∑ j ∈ range u, ∑ h ∈ S, e ((j:ℝ)/u * h) * g h := by
  rw [sum_filter, mul_sum, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul, char_sum hu]
  split_ifs <;> simp

/-- Insert the divisibility characters after moving the filtered shift inside. -/
lemma alias_eq (hf : Supported n f) (hu : 0 < u) (s : ℝ) :
    (u:ℂ) * ∑ h ∈ (bs (2*n)).filter (fun h => (u:ℤ) ∣ h), mix n (diff f h) 0 s =
      ∑ r ∈ bs (2*n), ∑ j ∈ range u, mix n (diff f r) ((j:ℝ)/u) s := by
  have expand (h : ℤ) (ξ : ℝ) := mix_layer (supp_diff hf h) ξ s
  simp_rw [expand, zero_mul, e_zero, one_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [filter_char hu]
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  rw [layer_swap]

end Corr

/-- Finite alias symmetry. Only the support of `f` is needed; there is no
loss depending on a pointwise bound or on the modulus `u`. -/
theorem alias_symmetry {n u : ℕ} {f : Fn} (hn : 0 < n) (hf : Supported n f) (hu : 0 < u) (s : ℝ) :
    (2:ℝ)*u * ∑ h ∈ (bs (2*n)).filter (fun h => (u:ℤ) ∣ h), corr n (diff f h) s ≤
      ∑ r ∈ bs (2*n), ∑ j ∈ range u,
        (corr n (diff f r) ((j:ℝ)/u+s) + corr n (diff f r) ((j:ℝ)/u-s)) := by
  have he : (u:ℝ) * ∑ h ∈ (bs (2*n)).filter (fun h => (u:ℤ) ∣ h), (Corr.mix n (diff f h) 0 s).re =
      ∑ r ∈ bs (2*n), ∑ j ∈ range u, (Corr.mix n (diff f r) ((j:ℝ)/u) s).re := by
    simpa only [Corr.re_cast_mul, Complex.re_sum] using congrArg Complex.re (Corr.alias_eq hf hu s)
  have hc (r : ℤ) (b : ℝ) := Corr.n3_corr hn (Corr.supp_diff hf r) b
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (n:ℝ)^3 by positivity)).mp
  rw [mul_left_comm, mul_sum]
  simp_rw [hc]
  rw [mul_assoc, he]
  simp only [mul_sum]
  refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
  rw [mul_add, hc, hc]
  exact Corr.mix_le (Corr.supp_diff hf r) _ _

end E773.FI
