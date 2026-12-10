import Mathlib

/-! # Real-weighted expansion of a complex four-cycle

All sums are unnormalized. A row may have weight zero and the entire support may be empty.
The two conjugated edges occupy slots `1,2`, so for lag-supported kernels the compatible
rectangle test has signs `0+3=1+2`. No independence inside a row, division by total mass,
or positivity of a mixed fixed-row cycle is required.
-/

namespace Erdos773.FlatCycleMix
noncomputable section
open Finset
open scoped ComplexConjugate

variable {α : Type*}

/-- The real-weighted sum of the row kernels. -/
def kernel (S : Finset α) (p : α → ℝ) (k : α → ℤ → ℤ → ℂ) (x y : ℤ) : ℂ :=
  ∑ i ∈ S, (p i : ℂ) * k i x y

/-- The four-edge sum, with independent row kernels in the four slots. -/
def cycle (I : Finset ℤ) (k : Fin 4 → ℤ → ℤ → ℂ) : ℂ :=
  ∑ x ∈ I, ∑ y ∈ I, ∑ u ∈ I, ∑ v ∈ I,
    k 0 x y * conj (k 1 u y) * conj (k 2 x v) * k 3 u v

/-- Forget the membership proofs on all four supported rows. -/
abbrev rows {S : Finset α} (F : Fin 4 → ↥S) : Fin 4 → α := fun j ↦ F j

/-- The rectangle event in the slot convention of `cycle`. -/
def rectangle (h : α → ℤ) (t : Fin 4 → α) : Prop := h (t 0) + h (t 3) = h (t 1) + h (t 2)

/-- Original four-row mass of an event, without renormalization. -/
def mass4 (S : Finset α) (p : α → ℝ) (P : (Fin 4 → α) → Prop) : ℝ := by
  classical exact ∑ F : Fin 4 → ↥S, if P (rows F) then ∏ j, p (F j) else 0

/-- Integral of a real row-quadruple cost over a restricted event in that same mass. -/
def moment4 (S : Finset α) (p : α → ℝ) (P : (Fin 4 → α) → Prop)
    (G : (Fin 4 → α) → ℝ) : ℝ := by
  classical exact ∑ F : Fin 4 → ↥S, if P (rows F) then (∏ j, p (F j)) * G (rows F) else 0

private theorem corners {β : Type*} [Fintype β] (p : β → ℝ) (a b c d : β → ℂ) :
    (∑ i, (p i : ℂ) * a i) * conj (∑ i, (p i : ℂ) * b i) *
      conj (∑ i, (p i : ℂ) * c i) * (∑ i, (p i : ℂ) * d i) =
      ∑ F : Fin 4 → β, ((∏ j, p (F j) : ℝ) : ℂ) *
        (a (F 0) * conj (b (F 1)) * conj (c (F 2)) * d (F 3)) := by
  let t : Fin 4 → β → ℂ := ![a, (fun i ↦ conj (b i)), (fun i ↦ conj (c i)), d]
  calc
    _ = ∏ j, ∑ i, (p i : ℂ) * t j i := by
      rw [Fin.prod_univ_four]; simp only [map_sum, map_mul, Complex.conj_ofReal]; rfl
    _ = ∑ F : Fin 4 → β, ∏ j, (p (F j) : ℂ) * t j (F j) := Fintype.prod_sum _
    _ = _ := by
      apply sum_congr rfl; intro F _
      rw [prod_mul_distrib, Complex.ofReal_prod, Fin.prod_univ_four (fun j ↦ t j (F j))]
      rfl

/-- Expand a mixed kernel on the four corners. The real weights pass through both
conjugations unchanged. There is no nonemptiness or positivity assumption. -/
theorem cycle_kernel_eq_sum (I : Finset ℤ) (S : Finset α) (p : α → ℝ)
    (k : α → ℤ → ℤ → ℂ) :
    cycle I (fun _ ↦ kernel S p k) =
      ∑ F : Fin 4 → ↥S, ((∏ j, p (F j) : ℝ) : ℂ) * cycle I (fun j ↦ k (F j)) := by
  classical
  have point (x y u v : ℤ) := corners (fun i : ↥S ↦ p i) (fun i ↦ k i x y)
    (fun i ↦ k i u y) (fun i ↦ k i x v) (fun i ↦ k i u v)
  have hk (x y : ℤ) : kernel S p k x y = ∑ i : ↥S, (p i : ℂ) * k i x y :=
    (sum_coe_sort S (fun i ↦ (p i : ℂ) * k i x y)).symm
  simp only [cycle, hk]
  simp_rw [point, sum_comm (s := I) (t := (univ : Finset (Fin 4 → ↥S)))]
  simp only [mul_sum]

/-- Aggregate fixed-row bounds on compatible good and bad tuples. Only `p` on `S`
needs to be nonnegative; no bound on total mass is used. -/
theorem norm_cycle_kernel_le (I : Finset ℤ) (S : Finset α) (p : α → ℝ)
    (k : α → ℤ → ℤ → ℂ) (E good : (Fin 4 → α) → Prop) (G : (Fin 4 → α) → ℝ)
    {A B : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i)
    (hoff : ∀ F : Fin 4 → ↥S, ¬ E (rows F) → cycle I (fun j ↦ k (F j)) = 0)
    (hgood : ∀ F : Fin 4 → ↥S, E (rows F) → good (rows F) →
      ‖cycle I (fun j ↦ k (F j))‖ ≤ A * G (rows F))
    (hbad : ∀ F : Fin 4 → ↥S, E (rows F) → ¬ good (rows F) →
      ‖cycle I (fun j ↦ k (F j))‖ ≤ B) :
    ‖cycle I (fun _ ↦ kernel S p k)‖ ≤ A * moment4 S p (fun t ↦ E t ∧ good t) G +
      B * mass4 S p (fun t ↦ E t ∧ ¬ good t) := by
  classical
  rw [cycle_kernel_eq_sum]
  apply (norm_sum_le ..).trans
  unfold moment4 mass4
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro F _
  have hw : 0 ≤ ∏ j, p (F j) := prod_nonneg fun j _ ↦ hp _ (F j).2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  by_cases he : E (rows F)
  · by_cases hg : good (rows F)
    · simpa [he, hg, mul_left_comm] using mul_le_mul_of_nonneg_left (hgood F he hg) hw
    · simpa [he, hg, mul_comm] using mul_le_mul_of_nonneg_left (hbad F he hg) hw
  · simp [he, hoff F he]

/-- Substitute bounds from an external mass chart without changing either event. -/
theorem norm_cycle_kernel_le_of_mass_bounds (I : Finset ℤ) (S : Finset α) (p : α → ℝ)
    (k : α → ℤ → ℤ → ℂ) (E good : (Fin 4 → α) → Prop) (G : (Fin 4 → α) → ℝ)
    {A B Jgood Jbad : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hoff : ∀ F : Fin 4 → ↥S, ¬ E (rows F) → cycle I (fun j ↦ k (F j)) = 0)
    (hgood : ∀ F : Fin 4 → ↥S, E (rows F) → good (rows F) →
      ‖cycle I (fun j ↦ k (F j))‖ ≤ A * G (rows F))
    (hbad : ∀ F : Fin 4 → ↥S, E (rows F) → ¬ good (rows F) →
      ‖cycle I (fun j ↦ k (F j))‖ ≤ B)
    (hJgood : moment4 S p (fun t ↦ E t ∧ good t) G ≤ Jgood)
    (hJbad : mass4 S p (fun t ↦ E t ∧ ¬ good t) ≤ Jbad) :
    ‖cycle I (fun _ ↦ kernel S p k)‖ ≤ A * Jgood + B * Jbad :=
  (norm_cycle_kernel_le I S p k E good G hp hoff hgood hbad).trans
    (add_le_add (mul_le_mul_of_nonneg_left hJgood hA) (mul_le_mul_of_nonneg_left hJbad hB))

private def fourEquiv (β : Type*) : (Fin 4 → β) ≃ β × β × β × β where
  toFun F := (F 0, F 1, F 2, F 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv F := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

/-- Unpack a supported tuple sum into four ordinary sums over the very same support. -/
theorem sum_rows_eq_nested {M : Type*} [AddCommMonoid M] (S : Finset α)
    (f : (Fin 4 → α) → M) :
    ∑ F : Fin 4 → ↥S, f (rows F) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f ![a,b,c,d] := by
  classical
  calc
    _ = ∑ t : ↥S × ↥S × ↥S × ↥S, f ![(t.1 : α),t.2.1,t.2.2.1,t.2.2.2] := by
      apply Fintype.sum_equiv (fourEquiv ↥S); intro F
      congr 1; funext j; fin_cases j <;> rfl
    _ = _ := by simp only [Fintype.sum_prod_type, ← sum_coe_sort S]

/-- The bad-event mass, with explicit nested summation and real weights. -/
theorem mass4_eq_nested (S : Finset α) (p : α → ℝ) (P : (Fin 4 → α) → Prop)
    [DecidablePred P] : mass4 S p P = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      if P ![a,b,c,d] then p a * p b * p c * p d else 0 := by
  classical
  simpa [mass4, rows, Fin.prod_univ_four] using
    sum_rows_eq_nested S (fun t ↦ if P t then ∏ j, p (t j) else 0)

/-- The good-event weighted cost, in the same nested chart. -/
theorem moment4_eq_nested (S : Finset α) (p : α → ℝ) (P : (Fin 4 → α) → Prop)
    [DecidablePred P] (G : (Fin 4 → α) → ℝ) :
    moment4 S p P G = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      if P ![a,b,c,d] then (p a * p b * p c * p d) * G ![a,b,c,d] else 0 := by
  classical
  simpa [moment4, rows, Fin.prod_univ_four] using
    sum_rows_eq_nested S (fun t ↦ if P t then (∏ j, p (t j)) * G t else 0)

/-- Expand the scalar correlation of the mixed kernel in the original row weights. -/
theorem pairing_kernel_eq_sum (I : Finset ℤ) (S : Finset α) (p : α → ℝ)
    (k : α → ℤ → ℤ → ℂ) (f g : ℤ → ℂ) :
    (∑ x ∈ I, ∑ y ∈ I, conj (f x) * kernel S p k x y * g y) =
      ∑ i ∈ S, (p i : ℂ) * ∑ x ∈ I, ∑ y ∈ I, conj (f x) * k i x y * g y := by
  simp only [kernel, mul_sum, sum_mul]
  simp_rw [sum_comm (s := I) (t := S)]
  simp only [mul_assoc, mul_left_comm]

private theorem norm_sq_sum_expand {β : Type*} (T : Finset β) (a : β → ℂ) :
    ((‖∑ i ∈ T, a i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ T, ∑ j ∈ T, a i * conj (a j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]; simp only [mul_sum]

/-- For a *single* kernel this is a real nonnegative trace, namely the squared norm
of its row Gram matrix. This identity is not claimed for mixed row tuples. -/
theorem cycle_self_eq_sum_norm_sq (I : Finset ℤ) (k : ℤ → ℤ → ℂ) :
    cycle I (fun _ ↦ k) =
      ((∑ x ∈ I, ∑ u ∈ I, ‖∑ y ∈ I, k x y * conj (k u y)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [cycle, Complex.ofReal_sum, norm_sq_sum_expand, map_mul, starRingEnd_self_apply]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  simp only [mul_assoc]

private theorem norm_sum_mul_sq_le {β : Type*} (T : Finset β) (a b : β → ℂ) :
    ‖∑ i ∈ T, a i * b i‖ ^ 2 ≤ (∑ i ∈ T, ‖a i‖ ^ 2) * ∑ i ∈ T, ‖b i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ T, ‖a i‖ * ‖b i‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le T (fun i ↦ a i * b i)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq ..

private theorem gram_form (I : Finset ℤ) (f : ℤ → ℂ) (k : ℤ → ℤ → ℂ) :
    ((∑ y ∈ I, ‖∑ x ∈ I, conj (f x) * k x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ I ×ˢ I, (conj (f q.1) * f q.2) * ∑ y ∈ I, k q.1 y * conj (k q.2 y) := by
  rw [sum_product]
  simp only [Complex.ofReal_sum, norm_sq_sum_expand, map_mul, starRingEnd_self_apply, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]; apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro y _; ring

/-- Two applications of Cauchy--Schwarz: first in `y`, then on pairs of rows `(x,u)`.
This more general two-word version also displays which factors are squared masses. -/
theorem norm_pairing_pow_four_le (I : Finset ℤ) (k : ℤ → ℤ → ℂ) (f g : ℤ → ℂ) :
    ‖∑ x ∈ I, ∑ y ∈ I, conj (f x) * k x y * g y‖ ^ 4 ≤
      (∑ x ∈ I, ‖f x‖ ^ 2) ^ 2 * (∑ y ∈ I, ‖g y‖ ^ 2) ^ 2 * ‖cycle I (fun _ ↦ k)‖ := by
  let D (y : ℤ) := ∑ x ∈ I, conj (f x) * k x y
  let P (q : ℤ × ℤ) := conj (f q.1) * f q.2
  let Q (q : ℤ × ℤ) := ∑ y ∈ I, k q.1 y * conj (k q.2 y)
  let F := ∑ x ∈ I, ‖f x‖ ^ 2
  let G := ∑ y ∈ I, ‖g y‖ ^ 2
  let V := ∑ y ∈ I, ‖D y‖ ^ 2
  have hform : (∑ x ∈ I, ∑ y ∈ I, conj (f x) * k x y * g y) = ∑ y ∈ I, D y * g y := by
    rw [sum_comm]; simp only [D, sum_mul]
  have h₁ : ‖∑ y ∈ I, D y * g y‖ ^ 2 ≤ V * G := norm_sum_mul_sq_le I D g
  have hV : ‖∑ q ∈ I ×ˢ I, P q * Q q‖ = V := by
    rw [show (∑ q ∈ I ×ˢ I, P q * Q q) = (V : ℂ) from (gram_form I f k).symm]
    exact Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hP : (∑ q ∈ I ×ˢ I, ‖P q‖ ^ 2) = F ^ 2 := by
    simp only [sum_product, P, norm_mul, Complex.norm_conj, mul_pow]
    simp only [F, pow_two (∑ x ∈ I, ‖f x‖ ^ 2), sum_mul, mul_sum]
    rw [sum_comm]
  have hQ : (∑ q ∈ I ×ˢ I, ‖Q q‖ ^ 2) = ‖cycle I (fun _ ↦ k)‖ := by
    rw [cycle_self_eq_sum_norm_sq, sum_product]
    exact (Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have h₂ := norm_sum_mul_sq_le (I ×ˢ I) P Q
  rw [hV, hP, hQ] at h₂
  rw [hform]
  calc
    _ = (‖∑ y ∈ I, D y * g y‖ ^ 2) ^ 2 := by ring
    _ ≤ (V * G) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = V ^ 2 * G ^ 2 := mul_pow ..
    _ ≤ (F ^ 2 * ‖cycle I (fun _ ↦ k)‖) * G ^ 2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by change _ = F ^ 2 * G ^ 2 * _; ring

/-- The unnormalized Schatten-four bound on one fixed scalar word. -/
theorem norm_quadratic_pow_four_le (I : Finset ℤ) (k : ℤ → ℤ → ℂ) (f : ℤ → ℂ) :
    ‖∑ x ∈ I, ∑ y ∈ I, conj (f x) * k x y * f y‖ ^ 4 ≤
      (∑ x ∈ I, ‖f x‖ ^ 2) ^ 4 * ‖cycle I (fun _ ↦ k)‖ := by
  simpa only [← pow_add] using norm_pairing_pow_four_le I k f f

/-- The row-average form of the estimate, with both the correlation and the word mass
divided by the same external length `N` (never by the row mass). -/
theorem norm_weighted_pairings_div_pow_four_le (I : Finset ℤ) (S : Finset α) (p : α → ℝ)
    (k : α → ℤ → ℤ → ℂ) (f : ℤ → ℂ) {N J : ℝ} (hN : 0 ≤ N)
    (hcycle : ‖cycle I (fun _ ↦ kernel S p k)‖ ≤ J) :
    ‖∑ i ∈ S, (p i : ℂ) * ((∑ x ∈ I, ∑ y ∈ I, conj (f x) * k i x y * f y) / (N : ℂ))‖ ^ 4 ≤
      ((∑ x ∈ I, ‖f x‖ ^ 2) / N) ^ 4 * J := by
  have repr : (∑ i ∈ S, (p i : ℂ) * ((∑ x ∈ I, ∑ y ∈ I, conj (f x) * k i x y * f y) / (N : ℂ))) =
      (∑ x ∈ I, ∑ y ∈ I, conj (f x) * kernel S p k x y * f y) / (N : ℂ) := by
    rw [pairing_kernel_eq_sum, sum_div]; simp only [mul_div_assoc]
  simp only [repr, norm_div, Complex.norm_of_nonneg hN, div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((norm_quadratic_pow_four_le I (kernel S p k) f).trans
    (mul_le_mul_of_nonneg_left hcycle (by positivity))) (pow_nonneg hN 4)

end
end Erdos773.FlatCycleMix
