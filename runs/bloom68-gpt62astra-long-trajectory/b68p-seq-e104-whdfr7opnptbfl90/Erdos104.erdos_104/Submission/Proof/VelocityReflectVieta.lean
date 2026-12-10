import Submission.Proof.VelocityReflectBase

/-! # Full containment forces the Vieta identity

Only the leading and subleading coefficients are used; this works without
selecting, ordering, or specializing the branches of the wall.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

private def avg {L : Type*} [Field L] (p : L[X]) := -p.nextCoeff / (p.natDegree * p.leadingCoeff)

private theorem avg_same {L : Type*} [Field L] {p q : L[X]} (hp : 0 < p.natDegree)
    (hd : q.natDegree = p.natDegree) (h : p ∣ q) : avg q = avg p := by
  obtain ⟨r, rfl⟩ := h
  have hne := ne_zero_of_natDegree_gt (hd ▸ hp)
  have hr := right_ne_zero_of_mul hne
  have he := natDegree_mul (left_ne_zero_of_mul hne) hr
  have h0 : r.natDegree = 0 := by omega
  obtain ⟨u, rfl⟩ := natDegree_eq_zero.mp h0
  have hu := C_ne_zero.mp hr
  simp only [avg, hd, nextCoeff_mul_C, leadingCoeff_mul, leadingCoeff_C]
  field_simp [hu]

private lemma coeff_affine {L : Type*} [Field L] (p : L[X]) (t u : L) {k : ℕ}
    (hd : p.natDegree = k+1) :
    (p.comp (C t * (X + C u))).coeff k =
      p.coeff k * t^k + p.leadingCoeff * t^(k+1) * u * (k+1 : ℕ) := by
  have he := eval₂_eq_sum_range' C (show p.natDegree < k+1+1 by omega) (C t * (X + C u))
  change p.comp (C t * (X + C u)) = _ at he
  rw [he, finsetSum_coeff, sum_range_succ, sum_range_succ]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_add_C_pow,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
  have hz : ∑ i ∈ range k, p.coeff i * t ^ i * u ^ (i-k) * (i.choose k : L) = 0 := by
    apply sum_eq_zero; intro i hi; simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hz, zero_add, leadingCoeff, hd]

private theorem avg_affine {L : Type*} [Field L] [CharZero L] (p : L[X])
    (hp : 0 < p.natDegree) {t : L} (ht : t ≠ 0) (b : L) :
    t * avg (p.comp (C t * X + C b)) + b = avg p := by
  obtain ⟨k, hd⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hn : (C t * X + C b).natDegree = 1 := by rw [natDegree_add_C, natDegree_C_mul_X _ ht]
  have hl : (C t * X + C b).leadingCoeff = t := by
    rw [add_comm, leadingCoeff_add_of_degree_lt (degree_C_lt_degree_C_mul_X ht), leadingCoeff_C_mul_X]
  have fac : C t * X + C b = C t * (X + C (b/t)) := by
    rw [mul_add, ← C_mul, mul_comm t, div_mul_cancel₀ _ ht]
  have hcomp : (p.comp (C t * X + C b)).natDegree = p.natDegree := by simp [natDegree_comp, hn]
  have hN : ((k+1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  simp only [avg, nextCoeff_of_natDegree_pos (hcomp ▸ hp), nextCoeff_of_natDegree_pos hp,
    hcomp, leadingCoeff_comp (show (C t * X + C b).natDegree ≠ 0 by omega), hl, hd, Nat.add_one_sub_one]
  rw [fac, coeff_affine _ _ _ hd, pow_succ]
  field_simp [hN, hL, ht]; ring

/-- Equation (3) as an equality in `ℂ(z)`. Full means generic divisibility by
`G`, not the prior existence of an invariant mean. -/
theorem Full.meanLaw {G : Plane} {s a : ℂ} (hf : Full G s a) (hpos : 0 < G.natDegree) :
    MeanLaw (mean G) s a := by
  let P := G.map inc
  let Q := G.map (reflectedBase s)
  have hi := RatFunc.algebraMap_injective ℂ
  have dp : P.natDegree = G.natDegree := natDegree_map_eq_of_injective hi G
  have dq : Q.natDegree = G.natDegree := natDegree_map_eq_of_injective (reflectedBase_injective s) G
  have da : (affineV s a).natDegree = 1 := by rw [affineV, natDegree_add_C, natDegree_C_mul_X _ (slope_ne s)]
  have hmean : avg P = mean G := by
    simp [avg, P, mean, natDegree_map_eq_of_injective hi, nextCoeff_map hi, leadingCoeff_map_of_injective hi, inc]
  have hbar : avg Q = reflectRat s (mean G) := by
    simp only [avg, Q, mean, map_div₀, reflectRat_inc, map_mul, map_neg,
      map_natCast, natDegree_map_eq_of_injective (reflectedBase_injective s),
      nextCoeff_map (reflectedBase_injective s), leadingCoeff_map_of_injective (reflectedBase_injective s)]
  have he := avg_same (p := P) (q := Q.comp (affineV s a)) (dp ▸ hpos)
    (by rw [natDegree_comp, da, mul_one, dp, dq]) hf
  have hh := avg_affine Q (dq ▸ hpos) (slope_ne s) (offset s a)
  change slope s * avg (Q.comp (affineV s a)) + offset s a = avg Q at hh
  rw [he, hmean, hbar] at hh
  unfold MeanLaw; rw [← hh, offset, slope]; ring

/-- Degrees of the *reduced* numerator and denominator, including a zero mean. -/
theorem mean_degrees {G : Plane} {D : ℕ} (hp : 0 < G.natDegree) (hG : Bounded D G) :
    (mean G).num.natDegree ≤ D ∧ (mean G).denom.natDegree ≤ D := by
  let q := C (G.natDegree : ℂ) * G.leadingCoeff
  have hq : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne'))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have hden := (RatFunc.denom_dvd (x := mean G) hq).mpr ⟨_, rfl⟩
  have hdeg := (natDegree_le_of_dvd hden hq).trans ((natDegree_C_mul_le ..).trans (hG.2 G.natDegree))
  refine ⟨?_, hdeg⟩
  by_cases hn : -G.nextCoeff = 0
  · simp [mean, hn]
  · have hv := (RatFunc.num_dvd (x := mean G) hn).mpr ⟨q, hq, rfl⟩
    exact (natDegree_le_of_dvd hv hn).trans (by simpa [nextCoeff_of_natDegree_pos hp] using hG.2 (G.natDegree-1))

end
end Audit104.VelocityReflect
