import Submission.Detector

/-! # Reduction of bounded digits modulo a prime

Pack a vector in base `B` in the integral basis, then reduce by the given ring map.
For large enough `p`, the determinant bound for multiplication keeps every nonzero
packed element from the prescribed box out of the kernel.
-/

namespace Erdos66

open NumberField
open scoped NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- A nonzero element of the kernel generates an ideal whose norm is divisible by `p`. -/
private theorem prime_le_norm {p : ℕ} (φ : 𝓞 K →+* ZMod p) {z : 𝓞 K}
    (hz : z ≠ 0) (hφ : φ z = 0) : p ≤ (Algebra.norm ℤ z).natAbs := by
  have hI : Ideal.span {z} ≤ RingHom.ker φ :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hφ)
  have hd := RingHom.mem_ker.mp (hI (Ideal.absNorm_mem _))
  rw [map_natCast, Ideal.absNorm_span_singleton, ZMod.natCast_eq_zero_iff] at hd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hz)) hd

/-- Bound the determinant of multiplication using the coordinate bound on each column. -/
private theorem norm_natAbs_le {R : ℕ} {z : 𝓞 K} (hz : Small R z) :
    (Algebra.norm ℤ z).natAbs ≤
      (Fintype.card (Idx K)).factorial * (mulC K * R) ^ Fintype.card (Idx K) := by
  classical
  have hb (j : Idx K) : Small 1 (RingOfIntegers.basis K j) := by
    intro i
    rw [zcoord, Module.Basis.repr_self_apply]
    split <;> simp
  have hentry (i j : Idx K) :
      AbsoluteValue.abs (Algebra.leftMulMatrix (RingOfIntegers.basis K) z i j) ≤
        (↑(mulC K * R) : ℤ) := by
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Algebra.leftMulMatrix_eq_repr_mul]
    norm_cast
    simpa only [mul_one] using hz.mul (hb j) i
  have hd := Matrix.det_le hentry
  rw [AbsoluteValue.abs_apply, ← Algebra.norm_eq_matrix_det, ← Int.natCast_natAbs,
    nsmul_eq_mul] at hd
  exact_mod_cast hd

variable {m B : ℕ} {R : Type} [CommSemiring R]

/-- The linear combination with coefficients `1, B, …, B^(m-1)`. -/
private def packDigits (B : ℕ) : (Fin m → R) →ₗ[R] R :=
  ∑ i : Fin m, (B : R) ^ i.val • LinearMap.proj i

private theorem packDigits_succ (B : ℕ) (v : Fin (m + 1) → R) :
    packDigits B v = v 0 + B • packDigits B (fun i => v i.succ) := by
  simp [packDigits, LinearMap.sum_apply, Fin.sum_univ_succ, nsmul_eq_mul, pow_succ',
    Finset.mul_sum, mul_assoc]

private theorem packDigits_bound (hB : 0 < B) (v : Fin m → 𝓞 K)
    (hv : ∀ i, Small (B - 1) (v i)) (k : Idx K) :
    (zcoord (packDigits B v) k).natAbs < B ^ m := by
  induction m with
  | zero => simp [packDigits, zcoord]
  | succ m ih =>
    have ht := ih (fun i => v i.succ) (fun i => hv _)
    rw [packDigits_succ, zcoord, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply,
      nsmul_eq_mul, pow_succ']
    refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine (Nat.add_lt_add_right (Nat.lt_of_le_sub_one hB (hv 0 k)) _).trans_le ?_
    rw [add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ht

/-- Each coordinate of the first digit is divisible by `B` and smaller than `B`
in absolute value. Remove that zero digit and repeat. -/
private theorem packDigits_eq_zero (hB : 0 < B) (v : Fin m → 𝓞 K)
    (hv : ∀ i, Small (B - 1) (v i)) (h : packDigits B v = 0) : v = 0 := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih =>
    rw [packDigits_succ] at h
    have hzero : v 0 = 0 := by
      refine (RingOfIntegers.basis K).ext_elem fun k => ?_
      rw [map_zero, Finsupp.zero_apply]
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := B)
      · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_nsmul, Finsupp.neg_apply,
          Finsupp.smul_apply, nsmul_eq_mul]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      · rw [Int.natAbs_natCast]
        exact Nat.lt_of_le_sub_one hB (hv 0 k)
    rw [hzero, zero_add, nsmul_eq_mul] at h
    have ht := (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hB.ne')
    have he := ih (fun i => v i.succ) (fun i => hv _) ht
    exact funext (Fin.cases hzero (fun i => congrFun he i))

/-- Encode bounded digits in base `B` and reduce them using `φ`. -/
theorem digit_reduce (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 0 < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p B : ℕ} [Fact p.Prime] (φ : 𝓞 K →+* ZMod p),
      2 ≤ B → C * B ^ (m * Fintype.card (Idx K)) < p →
      ∃ f : (Fin m → 𝓞 K) →+ ZMod p,
        (∀ (r : 𝓞 K) (v : Fin m → 𝓞 K), f (fun i => r * v i) = φ r * f v) ∧
        ∀ v, (∀ i, Small (B - 1) (v i)) → f v = 0 → v = 0 := by
  let d := Fintype.card (Idx K)
  refine ⟨d.factorial * mulC K ^ d + m, Nat.add_pos_right _ hm, ?_⟩
  intro p B _ φ hB hp
  have hpos : 0 < B := by omega
  refine ⟨φ.toAddMonoidHom.comp (packDigits B).toAddMonoidHom, ?_, ?_⟩
  · intro r v
    change φ (packDigits B (r • v)) = φ r * φ (packDigits B v)
    rw [map_smul, smul_eq_mul, map_mul]
  · intro v hv hf
    apply packDigits_eq_zero hpos v hv
    by_contra hz
    apply hp.not_ge
    calc
      p ≤ (Algebra.norm ℤ (packDigits B v)).natAbs := prime_le_norm φ hz hf
      _ ≤ d.factorial * (mulC K * B ^ m) ^ d :=
        norm_natAbs_le (fun k => (packDigits_bound hpos v hv k).le)
      _ = d.factorial * mulC K ^ d * B ^ (m * d) := by rw [mul_pow, mul_assoc, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end

end Erdos66
