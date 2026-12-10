import Submission.Framework

/-! # Saturated perturbations of an integer frame

Use the observation matrix of the distinguished coordinate. If its determinant divides
`t`, every relation on row `p` of `adj (1 + t W)` has an *integral* preimage. -/

namespace Guarded.Transfer

open Matrix

variable {n : ℕ}

/-- The rows `row p (W^k)` for `0 ≤ k < n`, ordered so the observation matrix of a
cyclic shift is the identity. -/
def observe {R : Type*} [CommRing R] (W : Matrix (Fin n) (Fin n) R) (p : Fin n) :
    Matrix (Fin n) (Fin n) R := of fun i j => (W ^ (i - p).val) p j

theorem map_observe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Matrix (Fin n) (Fin n) R) (p : Fin n) :
    f.mapMatrix (observe W p) = observe (f.mapMatrix W) p := by
  ext i j
  change (f.mapMatrix (W ^ (i-p).val)) p j = ((f.mapMatrix W) ^ (i-p).val) p j
  rw [map_pow]

theorem map_scalar_matrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (W : Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (t • W) = f t • f.mapMatrix W := by
  ext i j
  simp [RingHom.mapMatrix_apply, smul_eq_mul]

/-- Kernel test valid even over a ring with zero divisors. -/
private theorem observe_kernel {R : Type*} [CommRing R] (W : Matrix (Fin n) (Fin n) R)
    (p : Fin n) (t : R) (ht : (observe W p).det ∣ t) (v : Fin n → R) (hp : v p = 0)
    (hv : (1 + t • W) *ᵥ v = 0) : v = 0 := by
  rw [add_mulVec, one_mulVec, smul_mulVec] at hv
  have hfix : ((-t) • W) *ᵥ v = v := by
    rw [smul_mulVec, neg_smul, ← eq_neg_of_add_eq_zero_left hv]
  have hpow (k : ℕ) : (((-t) • W) ^ k) *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hfix, ih]
  have hpow' (k : ℕ) : (-t)^k • ((W ^ k) *ᵥ v) = v := by
    simpa only [smul_pow, smul_mulVec] using hpow k
  have hobs : observe W p *ᵥ ((-t)^n • v) = 0 := by
    funext i
    let k := (i-p).val
    have hk : k ≤ n := (i-p).isLt.le
    have h := congrFun (hpow' k) p
    change (-t)^k * ((W^k) *ᵥ v) p = v p at h
    rw [mulVec_smul]
    change (-t)^n * ((W^k) *ᵥ v) p = 0
    have hs : (-t)^(n-k) * (-t)^k = (-t)^n := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [← hs, mul_assoc, h, hp, mul_zero]
  have hdet : (observe W p).det • ((-t)^n • v) = 0 := by
    have h := congrArg ((observe W p).adjugate *ᵥ ·) hobs
    simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] using h
  have hkill : (-t)^(n+1) • v = 0 := by
    obtain ⟨u, hu⟩ := ht
    rw [pow_succ', mul_smul]
    calc (-t) • ((-t)^n • v) = (-u) • ((observe W p).det • ((-t)^n • v)) := by
          rw [← mul_smul (-u), neg_mul, mul_comm u, ← hu]
      _ = 0 := by rw [hdet, smul_zero]
  rw [← hpow' (n+1), ← mulVec_smul, hkill, mulVec_zero]

/-- Lifting a normal relation to the integer frame, not just its rational column space. -/
theorem integer_preimage (W : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (t : ℤ)
    (ht : (observe W p).det ∣ t) (hd : (1 + t • W).det ≠ 0) (w : Fin n → ℤ)
    (hw : ((1 + t • W).adjugate *ᵥ w) p = 0) :
    ∃ y : Fin n → ℤ, (1 + t • W) *ᵥ y = w := by
  let V := 1 + t • W
  let v := V.adjugate *ᵥ w
  have hVv : V *ᵥ v = V.det • w := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  let I : Ideal ℤ := Ideal.span {V.det}
  let f := Ideal.Quotient.mk I
  have hd0 : f V.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have ht' : (observe (f.mapMatrix W) p).det ∣ f t := by
    rw [← map_observe, ← RingHom.map_det]
    exact map_dvd f ht
  have hmod : f ∘ v = 0 := by
    apply observe_kernel (f.mapMatrix W) p (f t) ht'
    · change f (v p) = 0
      rw [show v p = 0 from hw, map_zero]
    · rw [← map_scalar_matrix, ← map_one f.mapMatrix, ← map_add]
      funext i
      change ((V.map f) *ᵥ (f ∘ v)) i = 0
      rw [← f.map_mulVec, hVv, Pi.smul_apply, smul_eq_mul, map_mul, hd0, zero_mul]
  have hdiv (i : Fin n) : V.det ∣ v i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hmod i))
  choose y hy using hdiv
  refine ⟨y, ?_⟩
  have heq : v = V.det • y := funext hy
  rw [heq, mulVec_smul] at hVv
  funext i
  exact mul_left_cancel₀ hd (congrFun hVv i)

variable [NeZero n]

/-- Cyclic left shift. Adding an even matrix preserves its observation determinant modulo 2. -/
def shift (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => if i + 1 = j then 1 else 0

open Fin.NatCast

private theorem shift_pow (R : Type*) [CommRing R] (k : ℕ) (i j : Fin n) :
    ((shift R)^k) i j = if i + (k : Fin n) = j then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hs (a b : Fin n) : shift R a b = if a+1=b then 1 else 0 := rfl
    simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : Fin n)]

private theorem observe_shift (R : Type*) [CommRing R] (p : Fin n) :
    observe (shift R) p = 1 := by
  ext i j
  simp [observe, shift_pow, Matrix.one_apply]

theorem observe_shift_add_ne_zero (p : Fin n) (B : Matrix (Fin n) (Fin n) ℤ) :
    (observe (shift ℤ + (2 : ℤ) • B) p).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have hs : f.mapMatrix (shift ℤ : Matrix (Fin n) (Fin n) ℤ) = shift (ZMod 2) := by
    ext i j
    simp [RingHom.mapMatrix_apply, shift, apply_ite, f]
  have h2 : f 2 = 0 := by decide
  intro h
  have hh := congrArg f h
  rw [RingHom.map_det, map_observe, map_add, hs, map_scalar_matrix, h2, zero_smul, add_zero,
    observe_shift, det_one, map_zero] at hh
  exact one_ne_zero hh

end Guarded.Transfer
