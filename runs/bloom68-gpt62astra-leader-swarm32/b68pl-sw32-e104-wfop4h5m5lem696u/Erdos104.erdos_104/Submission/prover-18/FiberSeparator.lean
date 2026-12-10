import FormalConjecturesUtil

/-! # Coordinatewise degree-controlled separators of regular polynomial fibers

For a polynomial `p` and a point `y`, expand `p - C (eval y p)` in the generators
`X j - C (y j)` without increasing any coordinate degree. The matrix of such divided
differences for a square system gives, by its determinant, a single polynomial which
vanishes at the other points of the fiber through `y` and detects regularity at `y`.
-/

namespace Erdos104.FiberSeparator
open MvPolynomial Finset

variable {s K : Type*} [Fintype s] [CommRing K]

private def HasRow (y : s → K) (p : MvPolynomial s K) : Prop :=
  ∃ D : s → MvPolynomial s K,
    p - C (eval y p) = ∑ j, D j * (X j - C (y j)) ∧
    ∀ j l, degreeOf l (D j) ≤ degreeOf l p

private theorem const_hasRow (y : s → K) (a : K) : HasRow y (C a) := by
  refine ⟨fun _ ↦ 0, by simp, by simp⟩

private theorem hasRow_mul_X (y : s → K) {p : MvPolynomial s K} (k : s) (hp : HasRow y p) :
    HasRow y (p * X k) := by
  classical
  by_cases hz : p = 0
  · subst p
    simpa only [zero_mul, map_zero] using const_hasRow y (0 : K)
  obtain ⟨D, hD, hb⟩ := hp
  refine ⟨fun j ↦ D j * X k + if j = k then C (eval y p) else 0, ?_, ?_⟩
  · have aux : (∑ j, (if j = k then C (eval y p) else 0) * (X j - C (y j))) =
        C (eval y p) * (X k - C (y k)) := by simp [ite_mul]
    simp only [add_mul, sum_add_distrib, aux, map_mul, eval_X]
    calc
      p * X k - C (eval y p) * C (y k) =
          (p - C (eval y p)) * X k + C (eval y p) * (X k - C (y k)) := by ring
      _ = _ := by rw [hD, sum_mul]; congr 1; apply Finset.sum_congr rfl; intros; ring
  · intro j l
    apply (degreeOf_add_le ..).trans
    apply max_le
    · by_cases e : l = k
      · subst l
        rw [(degreeOf_mul_X_eq_degreeOf_add_one_iff k _).mpr hz]
        exact (degreeOf_mul_X_self ..).trans (Nat.succ_le_succ (hb j k))
      · simpa only [degreeOf_mul_X_of_ne _ e] using hb j l
    · split <;> simp

private theorem monomial_hasRow (y : s → K) (u : s →₀ ℕ) (a : K) :
    HasRow y (monomial u a) :=
  induction_on_monomial (const_hasRow y) (fun _ k ↦ hasRow_mul_X y k) u a

private theorem hasRow (y : s → K) (p : MvPolynomial s K) : HasRow y p := by
  classical
  let m : (s →₀ ℕ) → MvPolynomial s K := fun u ↦ monomial u (coeff u p)
  have hm (u) : HasRow y (m u) := monomial_hasRow ..
  choose D hD hb using hm
  refine ⟨fun j ↦ ∑ u ∈ p.support, D u j, ?_, ?_⟩
  · have hp : p = ∑ u ∈ p.support, m u := as_sum p
    calc
      p - C (eval y p) = ∑ u ∈ p.support, (m u - C (eval y (m u))) := by
        rw [sum_sub_distrib, ← map_sum, ← map_sum, ← hp]
      _ = ∑ u ∈ p.support, ∑ j, D u j * (X j - C (y j)) := by simp_rw [hD]
      _ = _ := by simp_rw [sum_mul]; exact sum_comm
  · intro j l
    apply (degreeOf_sum_le ..).trans
    apply Finset.sup_le
    intro u hu
    apply (hb u j l).trans
    rw [show degreeOf l (m u) = u l from degreeOf_monomial_eq _ _ (mem_support_iff.mp hu)]
    exact monomial_le_degreeOf l hu

/-- A divided-difference row. All entries have coordinate degrees bounded by those of the
polynomial, and evaluating this row on the diagonal gives the row of partial derivatives. -/
theorem exists_divided_row (p : MvPolynomial s K) (y : s → K) :
    ∃ D : s → MvPolynomial s K,
      p - C (eval y p) = ∑ j, D j * (X j - C (y j)) ∧
      (∀ j l, degreeOf l (D j) ≤ degreeOf l p) ∧
      ∀ j, eval y (D j) = eval y (pderiv j p) := by
  classical
  obtain ⟨D,hD,hb⟩ := hasRow y p
  refine ⟨D,hD,hb,fun j ↦ ?_⟩
  have h := congrArg (fun q ↦ eval y (pderiv j q)) hD
  simp only [map_sub, pderiv_C, sub_zero, map_sum, pderiv_mul, map_add, map_mul,
    eval_X, eval_C, sub_self, mul_zero, zero_add] at h
  rw [h, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [pderiv_X_of_ne hi, map_zero, mul_zero]
  · simp

/-- Along a coefficient map the same construction uses the degree box of the original `p`. -/
theorem exists_divided_row_map {R : Type*} [CommSemiring R] (h : R →+* K)
    (p : MvPolynomial s R) (y : s → K) :
    ∃ D : s → MvPolynomial s K,
      MvPolynomial.map h p - C (eval₂ h y p) = ∑ j, D j * (X j - C (y j)) ∧
      (∀ j l, degreeOf l (D j) ≤ degreeOf l p) ∧
      ∀ j, eval y (D j) = eval₂ h y (pderiv j p) := by
  obtain ⟨D,hD,hb,hJ⟩ := exists_divided_row (MvPolynomial.map h p) y
  refine ⟨D, by simpa only [eval₂_eq_eval_map] using hD, fun j l ↦ (hb j l).trans ?_, ?_⟩
  · simp_rw [degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset h p)
  · simpa only [pderiv_map, eval₂_eq_eval_map] using hJ

variable [DecidableEq s]

/-- Coordinate degree of a determinant, using a common bound for each row in that coordinate. -/
theorem det_degreeOf_le (H : Matrix s s (MvPolynomial s K)) (l : s) (b : s → ℕ)
    (hb : ∀ i j, degreeOf l (H i j) ≤ b i) : degreeOf l H.det ≤ ∑ i, b i := by
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro σ _
  have hp : degreeOf l (∏ i, H (σ i) i) ≤ ∑ i, b i := by
    calc
      _ ≤ ∑ i, degreeOf l (H (σ i) i) := degreeOf_prod_le ..
      _ ≤ ∑ i, b (σ i) := Finset.sum_le_sum (fun i _ ↦ hb ..)
      _ = _ := Equiv.sum_comp σ b
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp

/-- The Jacobian matrix evaluated at a point. -/
noncomputable def jacobian (F : s → MvPolynomial s K) (y : s → K) : Matrix s s K :=
  fun i j ↦ eval y (pderiv j (F i))

/-- An unscaled separator of `y` in the fiber of `F` through `y`. Its `l`-degree is
at most the sum of the row bounds in coordinate `l`, independently of the fiber size. -/
theorem determinant_separator [IsDomain K] (F : s → MvPolynomial s K) (y : s → K) :
    ∃ g : MvPolynomial s K,
      (∀ l, degreeOf l g ≤ ∑ i, degreeOf l (F i)) ∧
      eval y g = (jacobian F y).det ∧
      ∀ x : s → K, x ≠ y → (∀ i, eval x (F i) = eval y (F i)) → eval x g = 0 := by
  choose D hD hb hJ using fun i ↦ exists_divided_row (F i) y
  let H : Matrix s s (MvPolynomial s K) := D
  refine ⟨H.det, fun l ↦ det_degreeOf_le H l _ (fun i j ↦ hb i j l), ?_, ?_⟩
  · rw [RingHom.map_det]
    congr 1
    ext i j
    exact hJ i j
  · intro x hxy he
    rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x-y, sub_ne_zero.mpr hxy, ?_⟩
    funext i
    have h := congrArg (eval x) (hD i)
    simp only [map_sub, eval_C, map_sum, map_mul, eval_X, he, sub_self] at h
    exact h.symm

section Field
variable {L : Type*} [Field L]

/-- Arbitrarily prescribe the values on a finite collection of regular points of one fiber
while staying inside the same coordinatewise degree box. -/
theorem interpolate_regular_fiber (F : s → MvPolynomial s L) (t : s → L)
    (Z : Finset (s → L)) (hz : ∀ y ∈ Z, ∀ i, eval y (F i) = t i)
    (hreg : ∀ y ∈ Z, (jacobian F y).det ≠ 0) (v : (s → L) → L) :
    ∃ p : MvPolynomial s L,
      (∀ l, degreeOf l p ≤ ∑ i, degreeOf l (F i)) ∧ ∀ y ∈ Z, eval y p = v y := by
  classical
  choose g hb hval hzero using determinant_separator F
  refine ⟨∑ y ∈ Z, C (v y / (jacobian F y).det) * g y, ?_, ?_⟩
  · intro l
    apply (degreeOf_sum_le ..).trans
    exact Finset.sup_le fun y _ ↦ (degreeOf_C_mul_le ..).trans (hb y l)
  · intro y hy
    rw [map_sum, Finset.sum_eq_single y]
    · simp [hval, hreg y hy]
    · intro x hx hxy
      simp [hzero x y (Ne.symm hxy) (fun i ↦ (hz y hy i).trans (hz x hx i).symm)]
    · exact fun h ↦ (h hy).elim

end Field
end Erdos104.FiberSeparator
