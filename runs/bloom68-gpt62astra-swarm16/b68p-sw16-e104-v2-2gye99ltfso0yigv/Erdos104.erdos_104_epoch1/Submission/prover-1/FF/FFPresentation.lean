import Submission.FF.FFHeight

/-! Uniform bounded-dimensional numerator/denominator codes on a fixed algebraic
function field. Only the elementary finite-codimension bound for pole conditions
is needed; we do not invoke Riemann--Roch proper. -/

namespace Erdos104.FFPresentation

open TauCeti FFHeight AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F)
include hF

/-- Over algebraically closed constants, the unweighted height agrees with the
usual degree of the pole divisor of a nonzero function. -/
theorem degree_poles_eq_height [IsAlgClosed k] (x : Fˣ) :
    Divisor.degree (Divisor.poles hF x) = (height k (x:F) : ℤ) := by
  classical
  rw [Divisor.degree_apply_of_isAlgClosed hF,
    int_height_eq_sum_neg (S := (Divisor.poles hF x).support) _ (fun _ => (Divisor.mem_support_poles_iff hF).2)]
  exact Finset.sum_congr rfl fun p _ => (Divisor.coeff_poles hF x p).trans (max_comm _ _)

/-- `L(D)` has arbitrary large dimension for a suitable effective divisor `D`,
as it can contain the first `H+1` powers of a transcendental function. -/
theorem exists_high_dim (H : ℕ) : ∃ A : Divisor k F, 0 ≤ A ∧ H < Divisor.dim A := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have hx0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  let p := Divisor.poles hF (Units.mk0 x hx0)
  let A := H • p
  have hp : 0 ≤ p := WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles _ _)
  refine ⟨A, nsmul_nonneg hp _, ?_⟩
  have hm (i : Fin (H+1)) : x^i.val ∈ riemannRochSpace A := by
    apply (mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero _ hx0)).2
    intro P
    change -(H • p).coeff P ≤ _
    rw [WeilDivisor.coeff_nsmul, P.ord_pow]
    have hp0 : 0 ≤ p.coeff P := (Divisor.isEffective_poles hF _) P
    have hp1 : -P.ord x ≤ p.coeff P := by simp [p]
    have hi : (i.val : ℤ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    nlinarith only [mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg i.val : 0 ≤ (i.val : ℤ)),
      mul_le_mul_of_nonneg_right hi hp0]
  have hi : LinearIndependent k (fun i : Fin (H+1) => (⟨x^i.val,hm i⟩ : riemannRochSpace A)) := by
    apply LinearIndependent.of_comp (riemannRochSpace A).subtype
    exact hx.linearIndependent_pow.comp Fin.val Fin.val_injective
  let := finiteDimensional_riemannRochSpace hF A
  exact Nat.lt_of_succ_le (by simpa [Divisor.dim_def] using hi.fintype_card_le_finrank)

/-- A bounded-height element is the ratio of two sections in a common fixed `L(A)`,
independent of its pole support. -/
theorem exists_divisor_for_height [IsAlgClosed k] (H : ℕ) :
    ∃ A : Divisor k F, 0 ≤ A ∧ ∀ x : F, height k x ≤ H → ∃ p ∈ riemannRochSpace A,
      ∃ q ∈ riemannRochSpace A, q ≠ 0 ∧ x = p/q := by
  classical
  obtain ⟨A, ha, hd⟩ := exists_high_dim hF H
  refine ⟨A, ha, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl|h0
  · refine ⟨0, (riemannRochSpace _).zero_mem, 1, ?_, one_ne_zero, by simp⟩
    apply (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).2
    intro P
    have h := WeilDivisor.isEffective_iff_zero_le.mpr ha P
    simp only [Place.ord_one]; omega
  let u := Units.mk0 x h0
  let B := Divisor.poles hF u
  have hb : 0 ≤ B := WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles _ _)
  have hdeg := Divisor.dim_le_dim_add_degree_sub hF (D := A-B) (E := A) (sub_le_self A hb)
  rw [Divisor.degree_sub, show Divisor.degree B = (height k x : ℤ) from degree_poles_eq_height hF u] at hdeg
  have hbot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF (A-B)).mp (by omega)
  obtain ⟨q,hq,hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨x*q, ?_, q, riemannRochSpace_mono (sub_le_self A hb) hq, hq0, (mul_div_cancel_right₀ _ hq0).symm⟩
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero h0 hq0)]
  intro P
  have h := (mem_riemannRochSpace_iff_neg_le_ord hq0).mp hq P
  have hb' : B.coeff P = -P.ord x ⊔ 0 := Divisor.coeff_poles hF u P
  rw [WeilDivisor.coeff_sub, hb'] at h
  rw [P.ord_mul h0 hq0]; omega

omit hF in
/-- Multiplication of sections adds their pole allowances. -/
theorem mul_rr {A B : Divisor k F} {x y : F} (hx : x ∈ riemannRochSpace A) (hy : y ∈ riemannRochSpace B) :
    x*y ∈ riemannRochSpace (A+B) := by
  rcases eq_or_ne x 0 with rfl|h0
  · simp
  rcases eq_or_ne y 0 with rfl|h1
  · simp
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero h0 h1)]
  intro P
  have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp hx P
  have h' := (mem_riemannRochSpace_iff_neg_le_ord h1).mp hy P
  rw [WeilDivisor.coeff_add, P.ord_mul h0 h1]; omega

omit hF in
theorem sqrt_rr {A : Divisor k F} {x : F} (h : x^2 ∈ riemannRochSpace (A+A)) : x ∈ riemannRochSpace A := by
  rcases eq_or_ne x 0 with rfl|h0
  · exact (riemannRochSpace _).zero_mem
  apply (mem_riemannRochSpace_iff_neg_le_ord h0).2
  intro P
  have hh := (mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero _ h0)).mp h P
  rw [WeilDivisor.coeff_add, P.ord_pow] at hh; norm_num at hh; omega

/-- Two bounded-height coordinates admit ONE common denominator with all three
sections in a uniform finite-dimensional subspace `L(A)`. -/
theorem exists_coord_frame [IsAlgClosed k] (H : ℕ) :
    ∃ A : Divisor k F, ∀ z w : F, height k z ≤ H → height k w ≤ H →
      ∃ x y q : riemannRochSpace A, (q:F) ≠ 0 ∧ z = (x:F)/q ∧ w = (y:F)/q := by
  obtain ⟨A,_,h⟩ := exists_divisor_for_height hF H
  refine ⟨A+A, fun z w hz hw => ?_⟩
  obtain ⟨x,hx,q,hq,nq,rfl⟩ := h z hz
  obtain ⟨y,hy,r,hr,nr,rfl⟩ := h w hw
  refine ⟨⟨x*r,mul_rr hx hr⟩, ⟨q*y,mul_rr hq hy⟩, ⟨q*r,mul_rr hq hr⟩, mul_ne_zero nq nr, ?_, ?_⟩
  · change x/q=(x*r)/(q*r); field_simp
  · change y/r=(q*y)/(q*r); field_simp

end Erdos104.FFPresentation
