import Submission.Proof.VelocityReflectClear
import Submission.Proof.VelocityReflectVieta

/-! # Finite poles and the test at infinity -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

/-- Polynomial equality valid even at a pole: all divisions used to derive it
were in the function field, *before* evaluation. -/
theorem MeanLaw.cleared {F : K} {s a : ℂ} (h : MeanLaw F s a) {D : ℕ}
    (hn : F.num.natDegree ≤ D) (hd : F.denom.natDegree ≤ D) :
    clearBase D s F.num * F.denom * T s^2 = clearBase D s F.denom *
      (C (conj a)*F.denom*T s^2 - F.num + C a * F.denom) := by
  have hq := RatFunc.algebraMap_ne_zero F.denom_ne_zero
  have hr : reflectedBase s F.denom ≠ 0 := fun e ↦ F.denom_ne_zero
    (reflectedBase_injective s (e.trans (map_zero _).symm))
  unfold MeanLaw at h
  rw [← F.num_div_denom, map_div₀, reflectRat_inc, reflectRat_inc] at h
  apply RatFunc.algebraMap_injective ℂ
  simp only [map_mul, map_add, map_sub, map_pow, RatFunc.algebraMap_C,
    inc_clearBase hn, inc_clearBase hd, inc_T]
  field_simp [hr, hq, gap_ne s] at h
  linear_combination gap s ^ D * h

/-- A pole off the center must go to an actual finite pole of the coefficient
conjugate, not merely a zero of an unreduced leading coefficient. -/
theorem MeanLaw.pole {F : K} {s a b : ℂ} (h : MeanLaw F s a) (hb : F.denom.eval b = 0) :
    s = b ∨ ∃ b' ∈ (F.denom.map cj).roots.toFinset, (b-s)*(b'-conj s) = 1 := by
  classical
  by_cases hs : s = b
  · exact Or.inl hs
  have ht := sub_ne_zero.mpr (Ne.symm hs)
  have hn : F.num.eval b ≠ 0 := by
    intro e
    obtain ⟨u,v,hc⟩ := F.isCoprime_num_denom
    have := congrArg (eval b) hc
    simp [hb, e] at this
  let D := max F.num.natDegree F.denom.natDegree
  have hN : F.num.natDegree ≤ D := le_max_left ..
  have hQ : F.denom.natDegree ≤ D := le_max_right ..
  have he := congrArg (eval b) (h.cleared hN hQ)
  simp only [eval_mul, eval_add, eval_sub, hb, mul_zero, zero_mul, zero_sub, add_zero] at he
  have hzero := (mul_eq_zero.mp he.symm).resolve_right (neg_ne_zero.mpr hn)
  change (clearBase D s F.denom).eval₂ (RingHom.id _) b = 0 at hzero
  rw [eval_clearBase _ _ ht hQ] at hzero
  have ho := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ ht)
  refine Or.inr ⟨conj s + (b-s)⁻¹, Multiset.mem_toFinset.mpr ((mem_roots ?_).mpr ?_), ?_⟩
  · exact fun e ↦ F.denom_ne_zero (Polynomial.map_injective _ cj.injective (e.trans (Polynomial.map_zero _).symm))
  · change (F.denom.map cj).eval _ = 0; rw [eval_map]; exact ho
  · field_simp; ring

/-- If the reduced mean is a polynomial, the reflected identity limits its
actual degree to two (including the zero polynomial). -/
theorem MeanLaw.polynomial_degree {p : ℂ[X]} {s a : ℂ} (h : MeanLaw (inc p) s a) :
    p.natDegree ≤ 2 := by
  by_contra! hp
  let n := p.natDegree
  have hsmall : (C (conj a)*T s^2 + C a).natDegree ≤ 2 := by
    rw [natDegree_add_C]; exact (natDegree_C_mul_le ..).trans (natDegree_pow_le.trans (by simp))
  have hbig := natDegree_sub_eq_right_of_natDegree_lt (hsmall.trans_lt hp)
  let U := C (conj a)*T s^2 + C a - p
  have hU : U.natDegree = n := hbig
  have he : clearBase n s p * T s^2 = U * T s^n := by
    apply RatFunc.algebraMap_injective ℂ
    simp only [U, map_mul, map_add, map_sub, map_pow, RatFunc.algebraMap_C,
      inc_clearBase (show p.natDegree ≤ n from le_rfl), inc_T]
    rw [MeanLaw, reflectRat_inc] at h
    field_simp [gap_ne s] at h
    linear_combination gap s ^ n * h
  have dl : (clearBase n s p * T s^2).natDegree ≤ n+2 := natDegree_mul_le.trans
    (Nat.add_le_add (deg_clearBase ..) (natDegree_pow_le.trans (by simp)))
  have hU0 : U ≠ 0 := ne_zero_of_natDegree_gt (by rw [hU]; exact Nat.zero_lt_of_lt hp)
  rw [he, natDegree_mul hU0 (pow_ne_zero n (show T s ≠ 0 from X_sub_C_ne_zero s)), hU, natDegree_pow, degT] at dl
  dsimp [n] at dl; omega

end
end Audit104.VelocityReflect
