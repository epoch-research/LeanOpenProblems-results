import Submission.Plane

/-! Rectangular bilinear bounds by merging each row index into the divisor weight. -/
noncomputable section
namespace E821.Frame
open Finset
open scoped Classical
variable {a : Frame} {N M R H c : ℕ}

private def rectSet (P D : Finset ℕ) := (P ×ˢ D).image fun p => p.1 * p.2

private def rectCoef (P D : Finset ℕ) (α f : ℕ → ℝ) (g : ℕ → ℂ) (d : ℕ) :=
  ∑ p ∈ P ×ˢ D with p.1 * p.2 = d, g p.1 * (α p.1 : ℂ) * f p.2

private lemma rect_adm {α f : ℕ → ℝ} {D : Finset ℕ} {Z : ℕ}
    (ha : a.Small N α) (hf : a.Tail N c D f) (hz : c*N^2 ≤ Z)
    (g : ℕ → ℂ) (hg : ∀ n ∈ a.pool N, ‖g n‖ ≤ 1) :
    a.b.Admissible a.K a.U Z (rectSet (a.pool N) D) (rectCoef (a.pool N) D α f g) := by
  have hr : ∀ d ∈ rectSet (a.pool N) D, 0 < d ∧ a.b.clean d ∧ d*a.U ≤ Z := by
    intro d hd
    obtain ⟨⟨n,b⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hn,hb⟩ := mem_product.mp hp
    have hn' := a.pool_rough hn
    have hb' := hf.good b hb
    refine ⟨Nat.mul_pos hn'.1 hb'.1.1, a.b.clean_mul (a.smooth hn') hb'.2, ?_⟩
    have hle := (mem_Ico.mp (a.pool_dy N hn)).2.le
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b hle)).trans ((hf.size b hb).trans hz)
  refine ⟨hr, fun d hd => ?_⟩
  have hd' := (hr d hd).1
  let F := ((a.pool N) ×ˢ D).filter fun p => p.1 * p.2 = d
  have hF : F ⊆ d.divisorsAntidiagonal := fun p hp =>
    Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, hd'.ne'⟩
  have ht := tau_nonneg d
  have hk : 1 ≤ (a.K : ℝ) := Nat.one_le_cast.mpr a.kpos
  unfold rectCoef
  calc
    _ ≤ ∑ _p ∈ F, 1 * (a.K * tau d) * (a.K:ℝ)^2 := by
      refine norm_sum_le_of_le _ fun p hp => ?_
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      obtain ⟨hn,hb⟩ := mem_product.mp hmem
      have hdiv : p.1 ∣ d := ⟨p.2, he.symm⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul (hg _ hn) ((ha _ hn).trans
        (mul_le_mul_of_nonneg_left (tau_dvd hdiv hd') (Nat.cast_nonneg _)))
        (abs_nonneg _) zero_le_one) (hf.bound _ hb) (abs_nonneg _) (by positivity)
    _ ≤ ∑ _p ∈ d.divisorsAntidiagonal, 1 * (a.K * tau d) * (a.K:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hF (by intros; positivity)
    _ = (a.K:ℝ)^3 * tau d^2 := by
      rw [← Nat.map_div_right_divisors, sum_const, card_map, nsmul_eq_mul, tau]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hk (by decide))
      (pow_le_pow_right₀ (tau_one_le hd') (by decide)) (by positivity) (by positivity)

private lemma fiber_mul (I : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (A : ℕ × ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ d ∈ I.image m, (∑ p ∈ I with m p = d, A p) * F d) = ∑ p ∈ I, A p * F (m p) := by
  have hm (p : ℕ × ℕ) (hp : p ∈ I) : m p ∈ I.image m := mem_image_of_mem m hp
  rw [← sum_fiberwise_of_maps_to hm (fun p => A p * F (m p))]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

/-- Undo the product fibers for either of the divisor kernels. -/
private lemma rect_expand (P D S : Finset ℕ) (α f : ℕ → ℝ) (g F : ℕ → ℂ) :
    (∑ d ∈ rectSet P D, ∑ j ∈ S, rectCoef P D α f g d * F (d*j)) =
      ∑ n ∈ P, ∑ b ∈ D, ∑ j ∈ S, g n * (α n:ℂ) * f b * F (n*b*j) := by
  simp only [← mul_sum, rectSet, rectCoef]
  rw [fiber_mul (P ×ˢ D) (fun p => p.1*p.2) (fun p => g p.1 * (α p.1:ℂ) * f p.2)
    (fun d => ∑ j ∈ S, F (d*j)), sum_product]

private lemma rect_target (a : Frame) (N : ℕ) (D : Finset ℕ) (α f : ℕ → ℝ)
    (g : ℕ → ℂ) (u : ℕ) :
    a.b.Target a.l a.S (rectSet (a.pool N) D) (rectCoef (a.pool N) D α f g) u =
      ∑ n ∈ a.pool N, g n * (α n:ℂ) * rowTerm (a.val D f) n u := by
  have he := rect_expand (a.pool N) D a.S α f g (fun m => if m ∣ u then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [Band.Target, Band.field, jdv, he, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  by_cases hu : n ∣ u
  · have hm : a.b.marks (n*(u/n)) = a.b.marks (u/n) := by
      ext p
      rw [a.b.marks_mem, a.b.marks_mem, (a.b.pr p).dvd_mul,
        or_iff_right (a.smooth (a.pool_rough hn) _ p.property)]
    rw [Nat.mul_div_cancel' hu] at hm
    rw [rowTerm, if_pos hu, val]
    simp only [Band.mark, hm, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
    simp only [mul_assoc n b j, ← Nat.dvd_div_iff_mul_dvd hu]
    split <;> push_cast <;> ring
  · have hno (b j : ℕ) : ¬ n*b*j ∣ u := fun h =>
      hu (((dvd_mul_right n b).trans (dvd_mul_right _ j)).trans h)
    simp [rowTerm, hu, hno]

private lemma rect_center (a : Frame) (N : ℕ) (D : Finset ℕ) (α f : ℕ → ℝ)
    (g : ℕ → ℂ) {q : ℕ} (hq : 1 ≤ q ∧ q ≤ a.Q) :
    a.b.center (rectSet (a.pool N) D) a.S (rectCoef (a.pool N) D α f g) q =
      (∑ n ∈ a.pool N, g n * (α n:ℂ) / n) * a.capped D f q := by
  have he := rect_expand (a.pool N) D a.S α f g
    (fun m => if q ∣ m then (m:ℂ)⁻¹ else 0)
  simp only [mul_ite, ← div_eq_mul_inv, mul_zero] at he
  rw [Band.center, jden, he, mul_sum, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hqj := hq.2.trans_lt a.qj
  have hqy := hqj.le.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans a.jy)
  have hcn : q.Coprime n := Nat.coprime_of_dvd fun p hp hd =>
    (a.pool_rough hn).2 p hp ((Nat.le_of_dvd hq.1 hd).trans hqy)
  simp only [capped, density, harm, Complex.ofReal_mul, Complex.ofReal_sum]
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc]
    lhs; rw [mul_sum]
  rw [sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hcj : q.Coprime j := ((a.prime j hj).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq.1 (hqj.trans_le (mem_Ico.mp (a.block hj)).1))).symm
  simp only [hcj.dvd_mul_right, hcn.dvd_mul_left]
  split <;> push_cast <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

private lemma rect_pole (a : Frame) (N h : ℕ) (D : Finset ℕ) (α f : ℕ → ℝ)
    (g g' : ℕ → ℂ) :
    pole a.Q h (a.b.center (rectSet (a.pool N) D) a.S (rectCoef (a.pool N) D α f g))
      (a.b.center (rectSet (a.pool N) D) a.S (rectCoef (a.pool N) D α f g')) =
      (∑ n ∈ a.pool N, g n * (α n:ℂ) / n) * (∑ k ∈ a.pool N, g' k * (α k:ℂ) / k) *
        pole a.Q h (a.capped D f) (a.capped D f) := by
  unfold pole
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [rect_center a N D α f g (freq_pos hz), rect_center a N D α f g' (freq_pos hz)]
  ring

private lemma rect_bil (P : Finset ℕ) (g g' : ℕ → ℂ) (α V : ℕ → ℝ) (p : ℂ) (h x y : ℕ) :
    (∑ n ∈ P, ∑ k ∈ P, g n * g' k * diff α V p h x y n k) =
      (∑ u ∈ Ico x y, (∑ n ∈ P, g n * (α n:ℂ) * rowTerm V n u) *
        (∑ k ∈ P, g' k * (α k:ℂ) * rowTerm V k (u+h))) -
      ((y-x:ℕ):ℂ) * ((∑ n ∈ P, g n * (α n:ℂ) / n) * (∑ k ∈ P, g' k * (α k:ℂ) / k) * p) := by
  rw [← nsmul_eq_mul, ← Nat.card_Ico x y, ← sum_const, ← sum_sub_distrib]
  conv_lhs =>
    simp only [diff, mul_sum]
    enter [2, n]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul_sum, sum_mul_sum]
  simp only [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  simp only [raw, model, Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Correlation against two independent bounded sequences on the rough row indices. -/
theorem corr_rect (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) (h : ℕ) (hh : h ∈ Icc 1 H)
    (Z x y : ℕ) (hz : c*N^2 ≤ Z) (hz' : Z ≤ 8*(c*N^2)) (hx : Z ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2*Z) :
    Bil (a.pool N) (a.pool N)
      (diff α (a.val D f) (pole a.Q h (a.capped D f) (a.capped D f)) h x y)
      ((Z:ℝ)/a.K^100000) := by
  intro g g' hg hg'
  have hlo := s.loZ.trans (Nat.pow_le_pow_left hz 2)
  have hhi := hz'.trans ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)).trans s.hiZ)
  obtain ⟨hh1, hh2⟩ := mem_Icc.mp hh
  have hmax {i j : ℕ} (hi : H ≤ a.K^i) (hij : i ≤ j) : h ≤ a.K^j :=
    (hh2.trans hi).trans (Nat.pow_le_pow_right a.kpos hij)
  have bound := a.corr Z h x y hlo hhi hh1 (hmax s.hhi (by decide)) hx hxy hy _ _ _ _
    (rect_adm ha hf hz g hg) (rect_adm ha hf hz g' hg')
  refine Eq.trans_le (congrArg (‖·‖) ?_) bound
  rw [rect_pole]
  simp only [rect_target]
  exact rect_bil _ _ _ _ _ _ _ _ _

end E821.Frame
