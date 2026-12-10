import Submission.Radial.Poly

/-! The real-polynomial application of §II, with all the side conditions discharged. -/
noncomputable section
namespace Radial
namespace Poly

open Polynomial

abbrev realCoe : ℝ →+* ℝ* := Hyperreal.coeRingHom.toRingHom

private lemma tiny_product {x y : ℝ*} (hx : Tiny x) (hy : Tiny y) : Tiny (x*y) := by
  intro r hr
  rw [abs_mul]
  have hb : |y| ≤ 1 := (hy 1 one_pos).le
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans_lt (hx _ hr)

private lemma tiny_times_real {x : ℝ*} (hx : Tiny x) (c : ℝ) : Tiny ((c : ℝ*) * x) := by
  by_cases hc : c = 0
  · simpa [hc] using tiny_zero
  · simpa only [Hyperreal.coe_inv, div_inv_eq_mul, mul_comm] using tiny_div_real hx c⁻¹ (inv_ne_zero hc)

private lemma tiny_power {x : ℝ*} (hx : Tiny x) (n : ℕ) : Tiny (x^(n+1)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact tiny_product ih hx

/-- A real polynomial at an infinitesimal differs infinitesimally from its value at zero. -/
lemma tiny_eval_delta (q : Polynomial ℝ) {x : ℝ*} (hx : Tiny x) :
    Tiny ((q.map realCoe).eval x - ((q.eval 0 : ℝ) : ℝ*)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, Hyperreal.coe_add]
    convert! tiny_add hp hq using 1; ring
  | monomial n c =>
    simp only [map_monomial, eval_monomial]
    cases n with
    | zero => simpa using tiny_zero
    | succ n =>
      simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, Hyperreal.coe_zero, sub_zero]
      exact tiny_times_real (tiny_power hx n) c

lemma admissible_real (q : Polynomial ℝ) (h0 : q.eval 0 = 0) : Admissible (q.map realCoe) := by
  constructor
  · intro t; simpa only [h0, Hyperreal.coe_zero, sub_zero] using tiny_eval_delta q t.property
  · intro k; exact ⟨|q.coeff k|, by rw [coeff_map, Hyperreal.coe_abs]; exact le_rfl⟩

lemma leading_image_real (q : Polynomial ℝ) (hq : q ≠ 0) (z : I) :
    ∃ w : I, (q.map realCoe).leadingCoeff * (w : ℝ*) = (z : ℝ*) := by
  have hc := leadingCoeff_ne_zero.mpr hq
  refine ⟨⟨(z : ℝ*) / (q.leadingCoeff : ℝ*), tiny_div_real z.property _ hc⟩, ?_⟩
  rw [leadingCoeff_map]
  change (q.leadingCoeff : ℝ*) * ((z : ℝ*) / (q.leadingCoeff : ℝ*)) = _
  field_simp [Hyperreal.coe_ne_zero.mpr hc]

/-- An ordinary real polynomial vanishing at zero, acting on infinitesimals. -/
def realArg (q : Polynomial ℝ) (h0 : q.eval 0 = 0) (t : I) : I :=
  arg _ (admissible_real q h0).1 t

@[simp] lemma realArg_val (q : Polynomial ℝ) (h0 : q.eval 0 = 0) (t : I) :
    (realArg q h0 t : ℝ*) = q.eval₂ realCoe (t : ℝ*) := (eval₂_eq_eval_map _).symm

/-- Squaring on the infinitesimal parameter set. -/
def square (t : I) : I := ⟨(t : ℝ*)^2, tiny_power t.property 1⟩

@[simp] lemma square_val (t : I) : (square t : ℝ*) = (t : ℝ*)^2 := rfl

private lemma positive_degree {q : Polynomial ℝ} (hq : q ≠ 0) (h0 : q.eval 0 = 0) :
    0 < q.natDegree := by
  by_contra! h
  apply hq
  calc q = C (q.coeff 0) := eq_C_of_natDegree_le_zero h
       _ = 0 := by rw [coeff_zero_eq_eval_zero, h0, C_0]

end Poly

open Polynomial Radial.Poly
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A nonzero real polynomial with zero constant term gives the linear orbit mean. -/
theorem polynomial_killing_real (R : Rep I E) (m : IM I) (a b : E)
    (q : Polynomial ℝ) (hq : q ≠ 0) (h0 : q.eval 0 = 0) :
    m.avg (fun t : I => inner ℝ (R.U (realArg q h0 t) a) b) =
    m.avg (fun t : I => inner ℝ (R.U t a) b) := by
  apply polynomial_killing_eq_linear R m a b (q.map realCoe) (admissible_real q h0) _ (leading_image_real q hq)
  rw [natDegree_map]; exact positive_degree hq h0

/-- In particular, averaging at `q(t²)` has the same scalar value for every nonzero
ordinary polynomial vanishing at zero, as required for the Laurent-mask test. -/
theorem polynomial_killing_real_sq (R : Rep I E) (m : IM I) (a b : E)
    (q : Polynomial ℝ) (hq : q ≠ 0) (h0 : q.eval 0 = 0) :
    m.avg (fun t : I => inner ℝ (R.U (realArg q h0 (square t)) a) b) =
    m.avg (fun t : I => inner ℝ (R.U t a) b) := by
  let p := q.comp (X^2)
  have hz : p.eval 0 = 0 := by simp [p, eval_comp, h0]
  have hd : 0 < p.natDegree := by
    rw [show p.natDegree = q.natDegree * 2 by simp [p, natDegree_comp]]
    exact Nat.mul_pos (positive_degree hq h0) (by decide)
  have he (t : I) : realArg p hz t = realArg q h0 (square t) := by
    apply Subtype.ext
    change ((q.comp (X^2)).map realCoe).eval (t : ℝ*) = (q.map realCoe).eval ((t : ℝ*)^2)
    simp [map_comp, eval_comp]
  simpa only [he] using polynomial_killing_real R m a b p (fun h => by simp [h] at hd) hz

end Radial
