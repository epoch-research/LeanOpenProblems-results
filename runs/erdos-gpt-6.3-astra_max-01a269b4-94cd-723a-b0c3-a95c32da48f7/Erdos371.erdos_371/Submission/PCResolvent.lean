import Submission.PCFourier

/-!
# From approximate eigenfunction tests to small Fourier mass

The multiplier `r / (1+r-w)` has positive real part on the unit circle,
bounded below by `1/4` when `‖w - 1‖ ≤ r`. With `w = z * conj u`, the
filtered function `Y` satisfies `(1+r) * u * Y n = r * u * X n + Y (n+1)`.
At a maximum this gives `‖Y‖ ≤ 1` for bounded input `X`; then the recurrence
shows that `Y` is a `2*r`-approximate eigenfunction. This supplies the test
in `NoToneOn` without any losses depending on the length of the cycle.
-/

noncomputable section
namespace ET.PC
open Finset
open scoped ComplexConjugate

def multiplier (r : ℝ) (w : ℂ) := (r : ℂ) / (((1+r : ℝ) : ℂ) - w)

lemma den_re (r : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    r ≤ (((1+r : ℝ) : ℂ) - w).re := by
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith only [(Complex.re_le_norm w).trans_eq hw]

lemma den_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = 1) :
    0 < ‖((1+r : ℝ) : ℂ) - w‖ :=
  hr.trans_le ((den_re r hw).trans (Complex.re_le_norm _))

lemma multiplier_re (r : ℝ) (w : ℂ) :
    (multiplier r w).re = r * (((1+r : ℝ) : ℂ) - w).re / ‖((1+r : ℝ) : ℂ) - w‖^2 := by
  simp [multiplier, Complex.div_re, Complex.normSq_eq_norm_sq]

lemma multiplier_nonneg {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ (multiplier r w).re := by
  rw [multiplier_re]
  exact div_nonneg (mul_nonneg hr.le (hr.le.trans (den_re r hw))) (sq_nonneg _)

lemma multiplier_large {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = 1) (h : ‖w - 1‖ ≤ r) :
    1 ≤ 4 * (multiplier r w).re := by
  have hle : ‖((1+r : ℝ) : ℂ) - w‖ ≤ 2*r := by
    calc
      _ = ‖(r : ℂ) - (w - 1)‖ := by push_cast; ring_nf
      _ ≤ r + r := (norm_sub_le _ _).trans (add_le_add (Complex.norm_of_nonneg hr.le).le h)
      _ = _ := (two_mul r).symm
  rw [multiplier_re, ← mul_div_assoc, le_div_iff₀ (pow_pos (den_pos hr hw) 2), one_mul]
  calc
    _ ≤ (2*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hle _
    _ = 4 * (r * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (den_re r hw) hr.le)
      (by norm_num)

lemma unit_conj {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj', hu, Complex.ofReal_one, one_pow]

lemma multiplier_identity {r : ℝ} {z u : ℂ} (hr : 0 < r) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    ((1+r : ℝ) : ℂ) * u * multiplier r (z * conj u) =
      (r : ℂ) * u + z * multiplier r (z * conj u) := by
  have he : (((1+r : ℝ) : ℂ) - z * conj u) * multiplier r (z * conj u) = (r : ℂ) :=
    mul_div_cancel₀ _ (norm_pos_iff.mp (den_pos hr (by simp [hz, hu])))
  calc
    _ = (((1+r : ℝ) : ℂ) - z * conj u) * multiplier r (z * conj u) * u +
        z * multiplier r (z * conj u) * (u * conj u) := by ring
    _ = _ := by rw [he, unit_conj hu, mul_one]

def smoothed (M : ℕ) (a : ℕ → ℂ) (r : ℝ) (u : ℂ) :=
  synth M fun k ↦ a k * multiplier r (node M k * conj u)

lemma smoothed_identity {r : ℝ} {u : ℂ} (hr : 0 < r) (hu : ‖u‖ = 1)
    (M : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    ((1+r : ℝ) : ℂ) * u * smoothed M a r u n =
      (r : ℂ) * u * synth M a n + smoothed M a r u (n+1) := by
  simp only [smoothed, synth, mul_sum, ← sum_add_distrib, pow_succ]
  refine sum_congr rfl fun k _ ↦ ?_
  linear_combination a k * node M k ^ n * multiplier_identity hr (norm_node M k) hu

lemma smoothed_test {M : ℕ} {a : ℕ → ℂ} {r : ℝ} {u : ℂ} (hM : 0 < M)
    (ha : ∀ n, ‖synth M a n‖ ≤ 1) (hr : 0 < r) (hu : ‖u‖ = 1) :
    (∀ n, ‖smoothed M a r u n‖ ≤ 1) ∧
    ∀ n, ‖smoothed M a r u (n+1) - u * smoothed M a r u n‖ ≤ 2*r := by
  have hb : ∀ n, ‖smoothed M a r u n‖ ≤ 1 := by
    obtain ⟨m, _, hmax⟩ := (range M).exists_max_image (fun n ↦ ‖smoothed M a r u n‖)
      (nonempty_range_iff.mpr hM.ne')
    have hm (n : ℕ) : ‖smoothed M a r u n‖ ≤ ‖smoothed M a r u m‖ := by
      have h := hmax (n % M) (mem_range.mpr (Nat.mod_lt n hM))
      unfold smoothed at h
      rw [synth_mod hM] at h
      exact h
    intro n
    apply (hm n).trans
    have h : (1+r) * ‖smoothed M a r u m‖ ≤ r + ‖smoothed M a r u m‖ := by
      calc
        _ = ‖((1+r : ℝ) : ℂ) * u * smoothed M a r u m‖ := by
          rw [norm_mul, norm_mul, hu, mul_one, Complex.norm_of_nonneg (by positivity)]
        _ ≤ _ := by
          rw [smoothed_identity hr hu]
          refine (norm_add_le _ _).trans (add_le_add ?_ (hm _))
          rw [norm_mul, norm_mul, hu, mul_one, Complex.norm_of_nonneg hr.le]
          exact mul_le_of_le_one_right hr.le (ha _)
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [h]
  refine ⟨hb, fun n ↦ ?_⟩
  have he : smoothed M a r u (n+1) - u * smoothed M a r u n =
      (r : ℂ) * u * (smoothed M a r u n - synth M a n) := by
    have h := smoothed_identity hr hu M a n
    rw [Complex.ofReal_add, Complex.ofReal_one] at h
    linear_combination -h
  rw [he, norm_mul, norm_mul, hu, mul_one, Complex.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb n) (ha n)))
    hr.le).trans_eq (by ring)

/-- Test against the filtered version of the zero extension of `f`. -/
lemma noTone_energy {M : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} {X δ r : ℝ} {u : ℂ}
    (hM : 0 < M) (hs : s ⊆ range M) (hf : OneBounded f) (hX : X ≤ M)
    (hδ : 0 ≤ δ) (hr : 0 < r) (hno : NoToneOn s X δ (2*r) f) (hu : ‖u‖ = 1) :
    ∑ k ∈ range M, ‖hat M s f k‖^2 * (multiplier r (node M k * conj u)).re ≤ δ := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)).mp
  rw [← pair_re hM s f (fun k ↦ multiplier r (node M k * conj u))]
  obtain ⟨hb, he⟩ := smoothed_test hM (inversion_bound hM hs hf) hr hu
  exact ((Complex.re_le_norm _).trans (hno u hu _ hb he)).trans
    ((mul_le_mul_of_nonneg_left hX hδ).trans_eq (mul_comm _ _))

/-- Proximity of `w^Q` to one forces proximity to one of the `Q` roots. -/
lemma close_to_node {Q : ℕ} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : ‖w^Q - 1‖ < r^Q) : ∃ j ∈ range Q, ‖w - node Q j‖ ≤ r := by
  have hprod : w^Q - 1 = ∏ j ∈ range Q, (w - node Q j) := by
    have he := congrArg (Polynomial.eval w) (X_pow_sub_C_eq_prod
      (Complex.isPrimitiveRoot_exp Q hQ) (Nat.pos_of_ne_zero hQ) (one_pow Q))
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, node, mul_one] using he
  rw [hprod, norm_prod] at hw
  by_contra! h
  apply hw.not_ge
  calc
    _ = ∏ _j ∈ range Q, r := by simp
    _ ≤ _ := prod_le_prod (fun _ _ ↦ hr.le) fun j hj ↦ (h j hj).le

lemma rotate_gap (z u : ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖z * conj (u * v) - 1‖ = ‖z * conj u - v‖ := by
  calc
    _ = ‖(z * conj u - v) * conj v‖ := by rw [map_mul, sub_mul, mul_assoc, unit_conj hv]
    _ = _ := by rw [norm_mul, Complex.norm_conj, hv, mul_one]

/-- Frequencies whose `Q`th powers lie within `ρ` of `u^Q`, for unit `u`. -/
def cluster (M Q : ℕ) (ρ : ℝ) (u : ℂ) :=
  (range M).filter fun k ↦ ‖(node M k * conj u)^Q - 1‖ < ρ

lemma cluster_energy {M Q : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} {X δ r : ℝ} {u : ℂ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hs : s ⊆ range M) (hf : OneBounded f) (hX : X ≤ M)
    (hδ : 0 ≤ δ) (hr : 0 < r) (hno : NoToneOn s X δ (2*r) f) (hu : ‖u‖ = 1) :
    ∑ k ∈ cluster M Q (r^Q) u, ‖hat M s f k‖^2 ≤ 4 * Q * δ := by
  let μ (k j : ℕ) := ‖hat M s f k‖^2 * (multiplier r (node M k * conj (u * node Q j))).re
  have hm (k j : ℕ) : 0 ≤ μ k j :=
    mul_nonneg (sq_nonneg _) (multiplier_nonneg hr (by simp [hu]))
  have hmaj (k) (hk : k ∈ cluster M Q (r^Q) u) :
      ‖hat M s f k‖^2 ≤ 4 * ∑ j ∈ range Q, μ k j := by
    obtain ⟨j, hj, hnear⟩ := close_to_node hQ hr (mem_filter.mp hk).2
    have huj : ‖node M k * conj (u * node Q j)‖ = 1 := by simp [hu]
    have hl := multiplier_large hr huj (by rw [rotate_gap _ _ (norm_node Q j)]; exact hnear)
    calc
      _ ≤ ‖hat M s f k‖^2 * (4 * (multiplier r (node M k * conj (u * node Q j))).re) :=
        le_mul_of_one_le_right (sq_nonneg _) hl
      _ = 4 * μ k j := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ ↦ hm k i) hj) (by norm_num)
  calc
    _ ≤ ∑ k ∈ cluster M Q (r^Q) u, 4 * ∑ j ∈ range Q, μ k j := sum_le_sum hmaj
    _ ≤ ∑ k ∈ range M, 4 * ∑ j ∈ range Q, μ k j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
        mul_nonneg (by norm_num) (sum_nonneg fun j _ ↦ hm k j)
    _ = 4 * ∑ j ∈ range Q, ∑ k ∈ range M, μ k j := by rw [← mul_sum, sum_comm]
    _ ≤ 4 * ∑ _j ∈ range Q, δ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by norm_num)
      exact noTone_energy hM hs hf hX hδ hr hno (u := u * node Q j) (by simp [hu])
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, mul_assoc]

lemma corrCoeff_cluster {N Q : ℕ} {f g : ℕ → ℝ} {δ r t : ℝ} {u : ℂ}
    (hN : 0 < N) (hQ : Q ≠ 0) (hf : OneBounded f) (hg : OneBounded g)
    (hδ : 0 ≤ δ) (hr : 0 < r) (ht : 0 ≤ t) (hs : 4 * Q * δ ≤ t^2)
    (hno : NoToneOn (Ioc 0 N) N δ (2*r) f) (hu : ‖u‖ = 1) :
    ∑ k ∈ cluster (2*N) Q (r^Q) u, ‖corrCoeff N f g k‖ ≤ t := by
  have hX : (N : ℝ) ≤ ((2*N : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2*N)
  refine corrCoeff_bound hN hg (filter_subset _ _) ht ?_
  exact (cluster_energy (by positivity) hQ (support_subset N) hf hX hδ hr hno hu).trans hs

end ET.PC
