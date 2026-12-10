import Submission.OrderedReduction

/-!
# Converse to the ordered-certificate reduction

Positive ordered rational certificates give integer certificates after one common
positive dilation. Together with finite Ramsey and inversion, this makes the
all-cardinalities ordered formulation equivalent to the original formulation.
No fixed-size obstruction or unbounded construction is asserted.
-/

namespace Support.Inversive

theorem ordered_orient_ne_zero {m : ℕ} (x y : Fin m → ℚ)
    (h : ∀ i j k, i < j → j < k → 0 < orient x y i j k)
    (i j k : Fin m) (h01 : i ≠ j)
    (h02 : i ≠ k)
    (h12 : j ≠ k) :
    orient x y i j k ≠ 0 := by
  intro hz
  all_goals by_cases c01 : i < j
  all_goals by_cases c02 : i < k
  all_goals by_cases c12 : j < k
  all_goals first
    | omega
    | have hp := h i j k (by omega) (by omega)
      have hzero : orient x y i j k = 0 := by
        simp only [orient] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i k j (by omega) (by omega)
      have hzero : orient x y i k j = 0 := by
        simp only [orient] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j i k (by omega) (by omega)
      have hzero : orient x y j i k = 0 := by
        simp only [orient] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j k i (by omega) (by omega)
      have hzero : orient x y j k i = 0 := by
        simp only [orient] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k i j (by omega) (by omega)
      have hzero : orient x y k i j = 0 := by
        simp only [orient] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k j i (by omega) (by omega)
      have hzero : orient x y k j i = 0 := by
        simp only [orient] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp

theorem ordered_circle_ne_zero {m : ℕ} (D : ℚ) (x y : Fin m → ℚ)
    (h : ∀ i j k l, i < j → j < k → k < l → 0 < weightedCircle D x y i j k l)
    (i j k l : Fin m) (h01 : i ≠ j)
    (h02 : i ≠ k)
    (h03 : i ≠ l)
    (h12 : j ≠ k)
    (h13 : j ≠ l)
    (h23 : k ≠ l) :
    weightedCircle D x y i j k l ≠ 0 := by
  intro hz
  all_goals by_cases c01 : i < j
  all_goals by_cases c02 : i < k
  all_goals by_cases c03 : i < l
  all_goals by_cases c12 : j < k
  all_goals by_cases c13 : j < l
  all_goals by_cases c23 : k < l
  all_goals first
    | omega
    | have hp := h i j k l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i j k l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i j l k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i j l k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i k j l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i k j l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i k l j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i k l j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i l j k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i l j k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h i l k j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y i l k j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j i k l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j i k l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j i l k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j i l k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j k i l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j k i l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j k l i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j k l i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j l i k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j l i k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h j l k i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y j l k i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k i j l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k i j l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k i l j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k i l j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k j i l (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k j i l = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k j l i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k j l i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k l i j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k l i j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h k l j i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y k l j i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l i j k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l i j k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l i k j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l i k j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l j i k (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l j i k = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l j k i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l j k i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l k i j (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l k i j = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination -hz
      rw [hzero] at hp
      exact lt_irrefl _ hp
    | have hp := h l k j i (by omega) (by omega) (by omega)
      have hzero : weightedCircle D x y l k j i = 0 := by
        simp only [weightedCircle] at hz ⊢
        linear_combination hz
      rw [hzero] at hp
      exact lt_irrefl _ hp

/-- One common positive dilation clears coordinates and all pair lengths. -/
theorem PositiveOrderedCertificate.integerCertificate {m : ℕ}
    (h : PositiveOrderedCertificate m) : IntegerCertificate m := by
  classical
  obtain ⟨P, hA, hB⟩ := h
  let w : Fin m ⊕ (Fin m ⊕ (Fin m × Fin m)) → ℚ :=
    Sum.elim P.x (Sum.elim P.y (fun ij => P.r ij.1 ij.2))
  obtain ⟨L, hL, hw⟩ := Scaling.exists_pos_nat_clearing_denominators w
  choose Z hZ using hw
  let X : Fin m → ℤ := fun i => Z (Sum.inl i)
  let Y : Fin m → ℤ := fun i => Z (Sum.inr (Sum.inl i))
  let R : Fin m → Fin m → ℤ := fun i j => Z (Sum.inr (Sum.inr (i,j)))
  have hX : ∀ i, (X i : ℚ) = (L : ℚ) * P.x i := by
    intro i
    have := hZ (Sum.inl i)
    change (X i : ℝ) = (L : ℝ) * (P.x i : ℝ) at this
    exact_mod_cast this
  have hY : ∀ i, (Y i : ℚ) = (L : ℚ) * P.y i := by
    intro i
    have := hZ (Sum.inr (Sum.inl i))
    change (Y i : ℝ) = (L : ℝ) * (P.y i : ℝ) at this
    exact_mod_cast this
  have hR : ∀ i j, (R i j : ℚ) = (L : ℚ) * P.r i j := by
    intro i j
    have := hZ (Sum.inr (Sum.inr (i,j)))
    change (R i j : ℝ) = (L : ℝ) * (P.r i j : ℝ) at this
    exact_mod_cast this
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  refine ⟨P.D, X, Y, R, P.D_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hs : ((X i : ℚ) - X j)^2 + (P.D : ℚ) * ((Y i : ℚ) - Y j)^2 =
        (R i j : ℚ)^2 := by
      rw [hX, hX, hY, hY, hR]
      calc
        _ = (L : ℚ)^2 * norm (P.D : ℚ) (P.x i - P.x j) (P.y i - P.y j) := by
          unfold norm
          ring
        _ = _ := by rw [P.squares]; ring
    exact_mod_cast hs
  · intro i j
    have hr : (0 : ℚ) ≤ (R i j : ℚ) := by
      rw [hR]
      exact mul_nonneg hLq.le (P.nonneg i j)
    exact_mod_cast hr
  · intro i j hij
    apply P.injective
    have hh := Prod.mk.inj hij
    apply Prod.ext
    · apply mul_left_cancel₀ hLq.ne'
      rw [← hX, ← hX, hh.1]
    · apply mul_left_cancel₀ hLq.ne'
      rw [← hY, ← hY, hh.2]
  · intro i j k hij hjk hik hz
    have ha := ordered_orient_ne_zero P.x P.y hA i j k hij hik hjk
    have hc : ((orient X Y i j k : ℤ) : ℚ) =
        (L : ℚ)^2 * orient P.x P.y i j k := by
      simp only [orient, Int.cast_sub, Int.cast_mul]
      rw [hX, hX, hX, hY, hY, hY]
      ring
    rw [hz, Int.cast_zero] at hc
    exact ha ((mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero 2 hLq.ne'))
  · intro i j k l hij hik hil hjk hjl hkl hz
    have hb := ordered_circle_ne_zero (P.D : ℚ) P.x P.y hB i j k l
      hij hik hil hjk hjl hkl
    have hc : ((weightedCircle (P.D : ℤ) X Y i j k l : ℤ) : ℚ) =
        (L : ℚ)^4 * weightedCircle (P.D : ℚ) P.x P.y i j k l := by
      simp only [weightedCircle, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast]
      rw [hX, hX, hX, hX, hY, hY, hY, hY]
      ring
    rw [hz, Int.cast_zero] at hc
    exact hb ((mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero 4 hLq.ne'))

/-- The universal ordered and unrestricted arithmetic formulations are equivalent. -/
theorem all_integerCertificates_iff_all_positiveOrderedCertificates :
    (∀ n, IntegerCertificate n) ↔ (∀ n, PositiveOrderedCertificate n) :=
  ⟨positiveOrderedCertificates_of_integerCertificates,
    fun h n => (h n).integerCertificate⟩

end Support.Inversive
