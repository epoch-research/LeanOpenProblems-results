import Submission.FormalTaylor

/-! # Linear disjointness of the constant and Taylor copies

Differentiate a shortest dependence after dividing it by a nonzero Taylor
coefficient. Minimality forces every normalized coefficient into the constant
field and now independence in the value field at `T=0` suffices.
-/

open Finset PowerSeries Function
open scoped PowerSeries TensorProduct

namespace Erdos104.FormalTaylor

variable {k B L : Type*} [Field k] [Field B] [Field L] [Algebra k B] [Algebra k L] [CharZero L]

variable (D : Derivation k B B) (σ : B →ₐ[k] L)

/-- Exact constants for one differential field. -/
def ExactConstants : Prop := ∀ b, D b = 0 → ∃ c : k, algebraMap k B c = b

/-- The Taylor copies of the coefficients cannot create a dependence among
constant-series lifts of a `k`-independent family in `L`. -/
theorem coeffs_zero (hD : ExactConstants D) {ι : Type*} {v : ι → L} (hv : LinearIndependent k v)
    (s : Finset ι) (c : ι → B) (hrel : (∑ i∈s, C (v i) * hom D σ (c i)) = 0) :
    ∀ i∈s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert j s hjs ih =>
    by_cases hj : c j = 0
    · rw [sum_insert hjs,hj,map_zero,mul_zero,zero_add] at hrel
      exact fun i hi ↦ (mem_insert.mp hi).elim (fun h ↦ h ▸ hj) (ih c hrel i)
    exfalso
    let u (i : ι) := c i * (c j)⁻¹
    have hu : u j = 1 := mul_inv_cancel₀ hj
    have hr : (∑ i∈insert j s, C (v i) * hom D σ (u i)) = 0 := by
      simp only [u,map_mul,← mul_assoc,← sum_mul,hrel,zero_mul]
    have hd : (∑ i∈insert j s, C (v i) * hom D σ (D (u i))) = 0 := by
      simpa only [map_sum,(derivative L).leibniz,derivative_C,smul_zero,add_zero,
        hom_apply,deriv_series,smul_eq_mul,mul_zero,map_zero] using congrArg (derivative L) hr
    rw [sum_insert hjs,hu,D.map_one_eq_zero,map_zero,mul_zero,zero_add] at hd
    have hh (i) (hi : i∈insert j s) : ∃ t : k, algebraMap k B t = u i := by
      apply hD
      rcases mem_insert.mp hi with rfl | h
      · simp [hu]
      · exact ih _ hd i h
    let t (i : ι) : k := if hi : i∈insert j s then (hh i hi).choose else 0
    have ht (i) (hi : i∈insert j s) : algebraMap k B (t i) = u i := by
      dsimp only [t]; rw [dif_pos hi]; exact (hh i hi).choose_spec
    have h0 := congrArg (constantCoeff : L⟦X⟧ →+* L) hr
    simp only [map_sum,map_mul,constantCoeff_C,hom_apply,constantCoeff_series,map_zero] at h0
    have hl : ∑ i∈insert j s, t i • v i = 0 := by
      calc _ = ∑ i∈insert j s, v i * σ (u i) := sum_congr rfl (by
             intro i hi; rw [← ht i hi,σ.commutes,Algebra.smul_def,mul_comm])
           _ = 0 := h0
    have hjt := linearIndependent_iff'.mp hv (insert j s) t hl j (mem_insert_self ..)
    have h := ht j (mem_insert_self ..)
    rw [hjt,map_zero,hu] at h
    exact zero_ne_one h

variable {A : Type*} [Field A] [Algebra k A] (τ : A →ₐ[k] L)

/-- The mixed specialization: constant on the left and Taylor on the right. -/
noncomputable def mixed : A ⊗[k] B →ₐ[k] L⟦X⟧ :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k L L⟦X⟧).comp τ) (hom D σ) (fun _ _ ↦ Commute.all ..)

@[simp] lemma mixed_tmul (a : A) (b : B) : mixed D σ τ (a ⊗ₜ[k] b) = C (τ a) * hom D σ b := by
  rw [mixed,Algebra.TensorProduct.lift_tmul]
  rfl

/-- No algebraic independence is required of the two specializations into `L`. -/
theorem mixed_injective (hD : ExactConstants D) : Injective (mixed D σ τ) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let e := Module.Free.chooseBasis k A
  obtain ⟨c,hc⟩ := TensorProduct.eq_repr_basis_left e x
  have hr : (∑ i∈c.support, C (τ (e i)) * hom D σ (c i)) = 0 := by
    simpa only [← hc,Finsupp.sum,map_sum,mixed_tmul] using hx
  have hv := e.linearIndependent.map' τ.toLinearMap (LinearMap.ker_eq_bot.mpr τ.injective)
  have hz := coeffs_zero D σ hD hv c.support c hr
  have hc0 : c = 0 := by
    ext i
    by_cases hi : i∈c.support
    · exact hz i hi
    · exact Finsupp.notMem_support_iff.mp hi
  simpa [hc0] using hc.symm

end Erdos104.FormalTaylor
