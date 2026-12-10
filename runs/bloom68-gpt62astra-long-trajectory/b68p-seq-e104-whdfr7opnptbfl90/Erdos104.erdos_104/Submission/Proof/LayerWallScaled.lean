import Submission.Proof.SpanWall

/-!
# Scalar hits for first jets at arbitrary paying places

The velocity chart is local to the subtraction, **not** to interpolation or to
its evaluated section. At a ramified place the unscaled velocities need not
be integers. A spare scalar digit suffices for the scaled plane coordinates.
-/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Finset
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Coefficients
/-- Substitute `V ↦ s V`, without changing the monomial indices. -/
def dilate (s : F) (p : PlanePoly F) : PlanePoly F :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m * s ^ m 1)

theorem coeff_dilate (s : F) (p : PlanePoly F) (m : Fin 2 →₀ ℕ) :
    (dilate s p).coeff m = p.coeff m * s ^ m 1 := by
  by_cases h : m ∈ p.support
  · simp [dilate, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, h]
  · have hz := MvPolynomial.notMem_support_iff.mp h
    simp [dilate, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, h, hz]

theorem eval_dilate (s : F) (p : PlanePoly F) (x y : F) :
    atPoint (dilate s p) x y = atPoint p x (s*y) := by
  rw [atPoint_sum p]
  simp only [atPoint, dilate, map_sum, MvPolynomial.eval_monomial]
  apply sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_pow]; ring
end Coefficients

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] {t : F}

/-- Only the positive-order part of the local clock denominator is needed. -/
def scale (P : Place k F) (t : F) : F :=
  if 0 < P.ord (localDeriv k P t) then localDeriv k P t else 1

omit [IsAlgClosed k] in
theorem scale_ne (P : Place k F) (ht : Transcendental k t) : scale P t ≠ 0 := by
  unfold scale; split
  · exact (compare_paramDeriv k (uniformizer_transcendental P) ht).1
  · exact one_ne_zero

omit [IsAlgClosed k] in
theorem ord_scale (P : Place k F) (t : F) : P.ord (scale P t) = (jetLoss P t 1 1 : ℤ) := by
  simp only [scale, jetLoss, P.ord_one, add_zero, Nat.cast_one]
  split
  · omega
  · rw [P.ord_one]; omega

omit [IsAlgClosed k] in
private theorem le_ord_scale (P : Place k F) (t : F) : P.ord (localDeriv k P t) ≤ P.ord (scale P t) := by
  unfold scale; split <;> simp_all

/-- A regular input has regular *scaled* velocity, even if the clock ramifies. -/
theorem scaled_mem (P : Place k F) (ht : Transcendental k t) {f : F} (hf : f ∈ P.integers) :
    scale P t * paramDeriv k ht f ∈ P.integers := by
  obtain ⟨b,hb,_⟩ := existsUnique_above P ht
  have hd := paramDeriv_integral_order P ht hb hf
  rcases eq_or_ne (paramDeriv k ht f) 0 with he | he
  · simp [he]
  apply P.mem_integers_iff_ord_nonneg.mpr
  rw [P.ord_mul (scale_ne P ht) he]
  have := hd.resolve_left he
  have := le_ord_scale P t
  have := ord_localDeriv_parameter P hb
  omega

/-- Uniform one-digit differentiation estimate in the place's scaled plane.
In particular no disequality of velocities is required. -/
theorem scaled_prec (P : Place k F) (ht : Transcendental k t) {x u : F} {m : ℤ}
    (h : AtLeast P m (x-u)) : AtLeast P (m-1)
      (scale P t * paramDeriv k ht x - scale P t * paramDeriv k ht u) := by
  rw [← mul_sub, ← map_sub]
  obtain ⟨b,hb,_⟩ := existsUnique_above P ht
  rcases eq_or_ne (paramDeriv k ht (x-u)) 0 with he | he
  · exact Or.inl (by rw [he,mul_zero])
  apply Or.inr
  rw [P.ord_mul (scale_ne P ht) he]
  have := (atLeast_paramDeriv P ht hb h).resolve_left he
  have := le_ord_scale P t
  have := ord_localDeriv_parameter P hb
  omega

/-- Simultaneous coefficient bound for the substitution at a *fixed* place.
At that place `pole(s⁻¹)` will be exactly the one-spare-digit jet loss. -/
theorem dilate_coeff_mem {B : Div k F} {D : ℕ} {p : PlanePoly F} (hp : IsWall B D p)
    (s : F) (m : Fin 2 →₀ ℕ) : (dilate s p).coeff m ∈ L (B + D • poleDiv k s) := by
  rw [coeff_dilate]
  by_cases hm : m ∈ p.support
  · have hd : m.degree ≤ D := (MvPolynomial.le_totalDegree hm).trans hp.degree_le
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    intro P
    apply (pole_mul_le P _ _).trans
    apply add_le_add (hp.coeff_mem m P)
    rw [pole_pow]; exact Nat.mul_le_mul_right _ (show m 1 ≤ D by omega)
  · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]; exact (L _).zero_mem

/-- Local subtraction is performed after the substitution `p(U,V/c_v)`;
the order on the conclusion is that of the ORIGINAL section difference. -/
theorem scaled_subtraction {B : Div k F} {D : ℕ} {p : PlanePoly F} (hp : IsWall B D p)
    (P : Place k F) (ht : Transcendental k t) {x u : F} (hx : x ∈ P.integers) (hu : u ∈ P.integers)
    {n : ℤ} (h : AtLeast P (n+1) (x-u)) :
    AtLeast P (n - (B P + D * jetLoss P t 1 1 : ℕ))
      (atPoint p x (paramDeriv k ht x) - atPoint p u (paramDeriv k ht u)) := by
  let s := scale P t
  have he : s ≠ 0 := scale_ne P ht
  have hs : P.pole s⁻¹ = jetLoss P t 1 1 := by
    rw [P.pole_inv, Place.zeroOrder, ord_scale]; simp
  have hv := scaled_prec P ht h
  rw [add_sub_cancel_right] at hv
  have hh := atPoint_sub_order (dilate_coeff_mem hp s⁻¹) hx (scaled_mem P ht hx) hu (scaled_mem P ht hu)
    (h.imp_right fun h ↦ (show n ≤ n+1 by omega).trans h) hv
  change AtLeast P (n - ((B P + D * P.pole s⁻¹ : ℕ) : ℤ))
    (atPoint (dilate s⁻¹ p) x (s * _) - atPoint (dilate s⁻¹ p) u (s * _)) at hh
  simpa only [hs, eval_dilate, inv_mul_cancel_left₀ he] using hh

/-- A half-tick already belongs to a union: only **one** witness is needed
there. Apply the product formula to `p(x,δx)`, never to polynomials obtained
by assembling the unrelated local velocity scales. -/
theorem force_scaled_ticks {I : Type*} {B : Div k F} {D : ℕ} {p : PlanePoly F} (hp : IsWall B D p)
    (ht : Transcendental k t) {X : I → F} (hz : ∀ i, atPoint p (X i) (paramDeriv k ht (X i)) = 0)
    (x : F) (S : Finset (Place k F)) (ticks : S → Finset ℕ)
    (hit : ∀ v j, j ∈ ticks v → ∃ i, x ∈ v.1.integers ∧ X i ∈ v.1.integers ∧
      AtLeast v.1 ((↑(j/2+1) : ℤ)+1) (x-X i))
    (bill : 2*(B.degree + D*(pointDiv k x (paramDeriv k ht x)).degree + D*(jetLossDiv ht 1).degree) <
      ∑ v, (ticks v).card) : atPoint p x (paramDeriv k ht x) = 0 := by
  let z := atPoint p x (paramDeriv k ht x)
  let E := B + D • pointDiv k x (paramDeriv k ht x)
  have hE : z ∈ L E := atPoint_mem_L hp.degree_le hp.coeff_mem x (paramDeriv k ht x)
  let Z := sectionDiv E z + D • jetLossDiv ht 1
  by_contra hn
  have hc (v : S) : (ticks v).card ≤ 2*Z v.1 := by
    rw [← card_range (2*_)]
    apply card_le_card
    intro j hj
    obtain ⟨i,hx,hu,h⟩ := hit v j hj
    have hh := scaled_subtraction hp v.1 ht hx hu h
    rw [hz i, sub_zero] at hh
    have hh' := hh.resolve_left hn
    change _ ≤ v.1.ord z at hh'
    have he := cast_sectionDiv hE v.1
    have hb : B v.1 ≤ E v.1 := Nat.le_add_right ..
    apply mem_range.mpr
    change j < 2*(sectionDiv E z v.1 + D*jetLoss v.1 t 1 1)
    omega
  have hh := sum_le_sum (s := univ) (fun v _ ↦ hc v)
  rw [← mul_sum, sum_coe_sort S (fun P ↦ Z P)] at hh
  have hsum := sum_le_degree Z S
  have hdeg : Z.degree = B.degree + D*(pointDiv k x (paramDeriv k ht x)).degree + D*(jetLossDiv ht 1).degree := by
    simp [Z, degree_sectionDiv hE, E]
  omega

end
end Audit104.LayerWall
