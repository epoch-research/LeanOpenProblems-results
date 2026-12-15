import Submission.Fourier

/-! Orthogonality on the full frequency grid, and Parseval with the mean removed. -/
noncomputable section
namespace Moat.Fourier
open Finset
open scoped BigOperators ComplexConjugate Real
variable {n : ℕ} [NeZero n]

/-- Expand the squared norms and use orthogonality of the columns of `V`. -/
private theorem energy {α β : Type*} [DecidableEq α] [Fintype β]
    (S : Finset α) (V : β → α → ℂ) (B : ℝ)
    (orth : ∀ x ∈ S, ∀ y ∈ S,
      (∑ t, V t x * conj (V t y)) = if x = y then (B : ℂ) else 0)
    (f : α → ℂ) :
    (∑ t, ‖∑ x ∈ S, f x * V t x‖ ^ 2) = B * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro x hx
  have row (y : α) (hy : y ∈ S) :
      (∑ t, f x * V t x * (conj (f y) * conj (V t y))) =
        if x = y then f x * conj (f y) * B else 0 := by
    simp_rw [mul_mul_mul_comm (f x) _ (conj (f y))]
    rw [← mul_sum, orth x hx y hy, mul_ite, mul_zero]
  rw [sum_comm, sum_congr rfl row, sum_ite_eq, if_pos hx, mul_comm]

private theorem char_orth (x y : ZMod n) :
    (∑ t, ZMod.stdAddChar (t*x) * conj (ZMod.stdAddChar (t*y))) =
      if x = y then (n : ℂ) else 0 := by
  have hc (z : ZMod n) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  simp_rw [hc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, mul_comm _ (x-y)]
  split_ifs with he
  · simp [he, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr he))

-- The difference has absolute value at most n/2, so is a minimal representative.
omit [NeZero n] in
private theorem coord_eq {a b : ℤ} (ha : a.natAbs ≤ n/4) (hb : b.natAbs ≤ n/4) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := ZMod.natAbs_min_of_le_div_two n (a-b) 0 (by simp [h]) (by omega)
  omega

/-- Orthogonality factors into the two coordinate sums. -/
private theorem grid_orth {x y : GaussianInt} (hx : Box x (n/4)) (hy : Box y (n/4)) :
    (∑ t : ZMod n × ZMod n, wave (t.1.val / (n:ℝ)) (t.2.val / (n:ℝ)) x *
      conj (wave (t.1.val / (n:ℝ)) (t.2.val / (n:ℝ)) y)) =
      if x = y then (((n:ℝ)^2 : ℝ) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wave, ph_zmod_val, map_mul]
  simp_rw [mul_mul_mul_comm (ZMod.stdAddChar _) _ (conj _)]
  rw [← sum_mul_sum, char_orth, char_orth]
  simp only [coord_eq hx.1 hy.1, coord_eq hx.2 hy.2, ite_zero_mul_ite_zero, Zsqrtd.ext_iff,
    sq, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Restrict the full square grid to an injectively indexed set of frequencies. -/
theorem grid {ι : Type*} (S : Finset GaussianInt) (T : Finset ι)
    (hs : ∀ z ∈ S, Box z (n/4)) (k l : ι → ZMod n)
    (hi : Set.InjOn (fun t ↦ (k t, l t)) (T : Set ι)) :
    Bessel S T (fun t ↦ wave ((k t).val / (n:ℝ)) ((l t).val / (n:ℝ))) ((n:ℝ)^2) := by
  intro f
  let V (t : ZMod n × ZMod n) := wave (t.1.val / (n:ℝ)) (t.2.val / (n:ℝ))
  let g (t : ZMod n × ZMod n) := ‖∑ z ∈ S, f z * V t z‖ ^ 2
  change ∑ t ∈ T, g (k t, l t) ≤ _
  rw [← sum_image (f := g) hi]
  exact (sum_le_univ_sum_of_nonneg (f := g) (fun _ ↦ sq_nonneg _)).trans_eq
    (energy S V _ (fun x hx y hy ↦ grid_orth (hs x hx) (hs y hy)) f)

/-- A variance identity. -/
theorem parseval (f : ZMod n → ℝ) (h : ∑ x, f x = 1) :
    (n:ℝ) * (∑ x, (f x - 1/(n:ℝ)) ^ 2) =
      ∑ a ∈ (univ : Finset (ZMod n)).erase 0,
        ‖∑ x, (f x:ℂ) * ZMod.stdAddChar (a*x)‖ ^ 2 := by
  -- Centering kills the zero frequency and leaves every other coefficient unchanged.
  let g (x : ZMod n) := f x - 1/(n:ℝ)
  let A (a : ZMod n) := ∑ x, (g x : ℂ) * ZMod.stdAddChar (a*x)
  have hzero : A 0 = 0 := by
    have hg : ∑ x, g x = 0 := by
      simp [g, sum_sub_distrib, h, ZMod.card, nsmul_eq_mul, NeZero.ne n]
    simp only [A, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, hg,
      Complex.ofReal_zero]
  calc
    _ = ∑ a, ‖A a‖ ^ 2 := by
      have e := energy univ (fun (a x : ZMod n) ↦ ZMod.stdAddChar (a*x)) (n:ℝ)
        (fun x _ y _ ↦ by simpa only [Complex.ofReal_natCast] using char_orth x y)
        (fun x ↦ (g x : ℂ))
      simpa only [A, g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using e.symm
    _ = ∑ a ∈ univ.erase 0, ‖A a‖ ^ 2 := by
      rw [← sum_erase_add _ _ (mem_univ 0), hzero, norm_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero]
    _ = _ := by
      refine sum_congr rfl ?_
      intro a ha
      have hchar : (∑ x, ZMod.stdAddChar (a*x)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (mem_erase.mp ha).1)
      simp only [A, g, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hchar,
        mul_zero, sub_zero]

end Moat.Fourier
