import Submission.E773.Base

/-! Fejér concentration for a finite positive Fourier representation on an affine ray. -/

noncomputable section
namespace E773.Wig
open Finset

private lemma fe_add (p q : ℝ) : e (p + q) = e p * e q := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fe_neg (p : ℝ) : e (-p) = star (e p) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma fe_norm (p : ℝ) : ‖e p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma fe_int (a : ℤ) : e a = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

private lemma fe_nat_mul (j : ℕ) (t : ℝ) : e ((j : ℝ) * t) = e t ^ j := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private abbrev charSum (M : ℕ) (w : ℝ) : ℂ := ∑ j ∈ range M, e ((j : ℝ) * w)

/-- The height-one Fejér kernel, including the normalization by `M²`. -/
def rayFejer (M : ℕ) (w : ℝ) : ℝ :=
  (‖∑ j ∈ range M, e ((j : ℝ) * w)‖ / M) ^ 2

lemma rayFejer_nonneg (M : ℕ) (w : ℝ) : 0 ≤ rayFejer M w := sq_nonneg _

lemma rayFejer_le_one (M : ℕ) (w : ℝ) : rayFejer M w ≤ 1 := by
  have hs : ‖charSum M w‖ ≤ (M : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [fe_norm])
  simpa only [rayFejer, one_pow] using
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Nat.cast_nonneg M))
      (div_le_one_of_le₀ hs (Nat.cast_nonneg M)) 2

private lemma chord_lower (w : ℝ) : 4 * |w - (round w : ℝ)| ≤ ‖e w - 1‖ := by
  let r := w - (round w : ℝ)
  have hr : |r| ≤ 1 / 2 := abs_sub_round w
  have hper : e w = e r := calc
    e w = e (r + (round w : ℝ)) := by simp [r]
    _ = e r := by rw [fe_add, fe_int, mul_one]
  have hπ : |Real.pi * r| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul, abs_of_pos Real.pi_pos, show 2 / Real.pi * (Real.pi * |r|) = 2 * |r| by
    field_simp] at hs
  change 4 * |r| ≤ _
  rw [hper, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * r / 2 = Real.pi * r by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Outside all closed integer `u`-neighborhoods the normalized square kernel
is at most `1 / (2 M u)²`. -/
lemma rayFejer_le_tail (M : ℕ) (w : ℝ) {u : ℝ} (hu : 0 < u)
    (hmiss : ¬ ∃ a : ℤ, |w - (a : ℝ)| ≤ u) : rayFejer M w ≤ 1 / (2 * M * u) ^ 2 := by
  have hgap : u < |w - (round w : ℝ)| := lt_of_not_ge fun h => hmiss ⟨_, h⟩
  have hc : 4 * u ≤ ‖e w - 1‖ := by linarith [chord_lower w]
  have hg : ‖charSum M w‖ * ‖e w - 1‖ ≤ 2 := by
    rw [← norm_mul]
    simp only [charSum, fe_nat_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow, fe_norm])
  have hS : ‖charSum M w‖ ≤ 1 / (2 * u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (charSum M w))]
  calc
    rayFejer M w ≤ (1 / (2 * u) / (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity : 0 ≤ ‖charSum M w‖ / (M : ℝ))
        (div_le_div_of_nonneg_right hS (Nat.cast_nonneg _)) 2
    _ = _ := by rw [div_div, mul_right_comm (2 : ℝ) u, div_pow, one_pow]

/-- After averaging the *two* ray indices, each column costs its weight
times one positive square kernel. No sign condition on `G` is needed here. -/
theorem rayFejer_average_le {ι : Type*} (A : Finset ι) (M : ℕ) (μ c w : ι → ℝ)
    (hμ : ∀ i ∈ A, 0 ≤ μ i) (G : ℤ → ℝ)
    (hRep : ∀ j < M, ∀ l < M, (G ((j : ℤ) - l) : ℂ) =
      ∑ i ∈ A, (μ i : ℂ) * e (c i + ((l : ℝ) - j) * w i)) :
    (∑ l ∈ range M, ∑ j ∈ range M, G ((j : ℤ) - l)) / (M : ℝ) ^ 2 ≤
      ∑ i ∈ A, μ i * rayFejer M (w i) := by
  classical
  let R := ∑ l ∈ range M, ∑ j ∈ range M, G ((j : ℤ) - l)
  let C (i : ι) := (μ i : ℂ) * e (c i)
  let F (l j : ℕ) (i : ι) := C i * (e ((l : ℝ) * w i) * star (e ((j : ℝ) * w i)))
  have he : (R : ℂ) = ∑ i ∈ A, C i * (charSum M (w i) * star (charSum M (w i))) := calc
    _ = ∑ l ∈ range M, ∑ j ∈ range M, ∑ i ∈ A, F l j i := by
      simp only [R, Complex.ofReal_sum]
      refine sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_
      rw [hRep j (mem_range.mp hj) l (mem_range.mp hl)]
      refine sum_congr rfl fun i _ => ?_
      rw [sub_mul, sub_eq_add_neg ((l : ℝ) * w i), fe_add, fe_add ((l : ℝ) * w i), fe_neg]
      dsimp only [F, C]
      ring
    _ = ∑ l ∈ range M, ∑ i ∈ A, ∑ j ∈ range M, F l j i := sum_congr rfl fun l _ => sum_comm
    _ = ∑ i ∈ A, ∑ l ∈ range M, ∑ j ∈ range M, F l j i := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      simp only [F, charSum, star_sum]
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
  have hR : R ≤ ∑ i ∈ A, μ i * ‖charSum M (w i)‖ ^ 2 := calc
    R ≤ ‖(R : ℂ)‖ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using le_abs_self R
    _ = _ := congrArg norm he
    _ ≤ _ := norm_sum_le _ _
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      simp only [C, norm_mul, fe_norm, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hμ i hi), mul_one, pow_two]
  calc
    _ ≤ (∑ i ∈ A, μ i * ‖charSum M (w i)‖ ^ 2) / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hR (sq_nonneg _)
    _ = _ := by simp only [rayFejer, div_pow, Finset.sum_div, mul_div_assoc]

/-- For each `l < Y`, all the `j = l + m` for hit indices `m` lie in the long window. -/
private lemma hit_lower {Y : ℕ} (hY : 0 < Y) (H : Finset ℕ) (hH : ∀ m ∈ H, m ≤ Y)
    (s : ℝ) (G : ℤ → ℝ) (hG : ∀ m, 0 ≤ G m) (hh : ∀ m ∈ H, s ^ 2 ≤ G m) :
    (H.card : ℝ) * s ^ 2 / (4 * Y) ≤
      (∑ l ∈ range (2 * Y), ∑ j ∈ range (2 * Y), G ((j : ℤ) - l)) / ((2 * Y : ℕ) : ℝ) ^ 2 := by
  classical
  let R (l : ℕ) := ∑ j ∈ range (2 * Y), G ((j : ℤ) - l)
  have hr (l : ℕ) (hl : l ∈ range Y) : (H.card : ℝ) * s ^ 2 ≤ R l := calc
    _ = ∑ _m ∈ H, s ^ 2 := by simp
    _ ≤ ∑ m ∈ H, G (m : ℤ) := sum_le_sum hh
    _ = ∑ j ∈ H.image (fun m => m + l), G ((j : ℤ) - l) := by
      rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      simp
    _ ≤ R l := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hG _)
      intro j hj
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
      have := hH m hm
      have := mem_range.mp hl
      apply mem_range.mpr
      omega
  have htot : (Y : ℝ) * ((H.card : ℝ) * s ^ 2) ≤ ∑ l ∈ range (2 * Y), R l := calc
    _ = ∑ _l ∈ range Y, (H.card : ℝ) * s ^ 2 := by simp
    _ ≤ ∑ l ∈ range Y, R l := sum_le_sum hr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun l _ _ => sum_nonneg fun _ _ => hG _)
  calc
    _ = ((Y : ℝ) * ((H.card : ℝ) * s ^ 2)) / ((2 * Y : ℕ) : ℝ) ^ 2 := by
      push_cast
      have h : (Y : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right htot (by positivity)

open scoped Classical in
private lemma weighted_cap {ι : Type*} (A : Finset ι) (M : ℕ) (μ w : ι → ℝ)
    (hμ : ∀ i ∈ A, 0 ≤ μ i) (htot : ∑ i ∈ A, μ i ≤ 1) {u : ℝ} (hu : 0 < u) :
    ∑ i ∈ A, μ i * rayFejer M (w i) ≤
      (∑ i ∈ A with ∃ a : ℤ, |w i - a| ≤ u, μ i) + 1 / (2 * M * u) ^ 2 := by
  classical
  let P (i : ι) := ∃ a : ℤ, |w i - a| ≤ u
  let err := 1 / (2 * (M : ℝ) * u) ^ 2
  have ho : (∑ i ∈ A with ¬P i, μ i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hμ i hi)).trans htot
  calc
    _ = (∑ i ∈ A with P i, μ i * rayFejer M (w i)) +
        ∑ i ∈ A with ¬P i, μ i * rayFejer M (w i) := (sum_filter_add_sum_filter_not A P _).symm
    _ ≤ (∑ i ∈ A with P i, μ i) + ∑ i ∈ A with ¬P i, μ i * err := by
      apply add_le_add <;> apply sum_le_sum <;> intro i hi
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (rayFejer_le_one M (w i))
          (hμ i (mem_filter.mp hi).1)
      · exact mul_le_mul_of_nonneg_left (rayFejer_le_tail M (w i) hu (mem_filter.mp hi).2)
          (hμ i (mem_filter.mp hi).1)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine add_le_add le_rfl ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ho (show 0 ≤ err by dsimp [err]; positivity)

open scoped Classical in
/-- Fejér ray incidence. The column set and the weights are arbitrary. The
representation is only required for differences in the averaging square, the
row intercept `b` is unrestricted, and `H` can be *any* set of actual hits in
`0 ≤ m ≤ Y` (in particular in `1 ≤ m ≤ Y`). -/
theorem fejer_ray {ι : Type*} (A : Finset ι) (μ : ι → ℝ) (d : ι → ℤ) (t : ι → ℝ)
    (hμ : ∀ i ∈ A, 0 ≤ μ i) (hmass : ∑ i ∈ A, μ i ≤ 1)
    {Y : ℕ} (hY : 0 < Y) (x : ℤ) (θ b s u : ℝ) (hu : 0 < u)
    (G : ℤ → ℝ) (hG : ∀ m, 0 ≤ G m)
    (hRep : ∀ j < 2 * Y, ∀ l < 2 * Y, (G ((j : ℤ) - l) : ℂ) =
      ∑ i ∈ A, (μ i : ℂ) * e ((d i : ℝ) * (((j : ℝ) - l) * θ + b) -
        ((j : ℝ) - l) * (x : ℝ) * t i))
    (H : Finset ℕ) (hH : ∀ m ∈ H, m ≤ Y) (hhit : ∀ m ∈ H, s ^ 2 ≤ G m) :
    (H.card : ℝ) * s ^ 2 / (4 * Y) ≤
      (∑ i ∈ A with ∃ a : ℤ, |(x : ℝ) * t i - (d i : ℝ) * θ - a| ≤ u, μ i) +
        1 / (4 * (Y : ℝ) * u) ^ 2 := by
  classical
  let M := 2 * Y
  let w (i : ι) := (x : ℝ) * t i - (d i : ℝ) * θ
  let c (i : ι) := (d i : ℝ) * b
  have hr : ∀ j < M, ∀ l < M, (G ((j : ℤ) - l) : ℂ) =
      ∑ i ∈ A, (μ i : ℂ) * e (c i + ((l : ℝ) - j) * w i) := by
    intro j hj l hl
    rw [hRep j hj l hl]
    refine sum_congr rfl fun i _ => congrArg ((μ i : ℂ) * ·) (congrArg e ?_)
    dsimp only [c, w]
    ring
  have hab := (hit_lower hY H hH s G hG hhit).trans (rayFejer_average_le A M μ c w hμ G hr)
  have h := hab.trans (weighted_cap A M μ w hμ hmass hu)
  have hM : 2 * (M : ℝ) * u = 4 * (Y : ℝ) * u := by dsimp [M]; push_cast; ring
  simpa only [w, hM] using h

end E773.Wig
