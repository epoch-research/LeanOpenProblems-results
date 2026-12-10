import Submission.SectionPoly15

/-! # Exact coordinate degree of a tilted section

Write `p = ∑ aⱼ(z) V^j`, with `n = deg_V p` and `r = deg_z p`. Swapping the
coordinates makes `z` the outer variable. In the tilted polynomial, the
coefficient of `z^(n+r)` is `∑ C (aⱼ.coeff r) * V^j`, the original leading
`z`-coefficient. Thus the terms in this coefficient cannot cancel for `p ≠ 0`.
-/

namespace Erdos104.Section

open Polynomial Polynomial.Bivariate Finset
open scoped Polynomial.Bivariate

section Coordinates

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Swapping coordinates transposes the two coefficient indices. -/
theorem coeff_coeff_swap (p : R[X][Y]) (i j : ℕ) :
    ((swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [swap_monomial, coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial]
    by_cases h : n = j <;> simp [coeff_monomial, h]

/-- Reassemble one `z`-coefficient as a polynomial in the other variable. -/
theorem coeff_swap_eq_sum (p : R[X][Y]) (i : ℕ) :
    (swap p).coeff i = ∑ j ∈ range (p.natDegree + 1), C ((p.coeff j).coeff i) * X ^ j := by
  simpa only [map_sum, swap_monomial, finsetSum_coeff, coeff_mul_C, coeff_map] using
    congrArg (fun q : R[X][Y] => (swap q).coeff i) p.as_sum_range

theorem natDegree_coeff_le_natDegree_swap (p : R[X][Y]) (j : ℕ) :
    (p.coeff j).natDegree ≤ (swap p).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← coeff_coeff_swap p i j, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

/-- Base change on both coordinates commutes with swapping them. -/
theorem swap_map_mapRingHom (p : R[X][Y]) (f : R →+* S) :
    swap (p.map (mapRingHom f)) = (swap p).map (mapRingHom f) := by
  ext i j
  simp only [coeff_coeff_swap, coeff_map, coe_mapRingHom]

/-- Coordinate degree is preserved by injective base change (in particular by
any field extension). -/
theorem natDegree_swap_map (p : R[X][Y]) (f : R →+* S) (hf : Function.Injective f) :
    (swap (p.map (mapRingHom f))).natDegree = (swap p).natDegree := by
  rw [swap_map_mapRingHom, natDegree_map_eq_of_injective (map_injective f hf)]

end Coordinates

/- Keep the coefficient at a degree bound, even when that coefficient is zero.
This lets the same calculation handle every summand of `tilt`. -/
private structure TopAt {R : Type*} [Semiring R] (p : R[X]) (d : ℕ) (a : R) : Prop where
  degree_le : p.natDegree ≤ d
  coeff_eq : p.coeff d = a

private theorem TopAt.mul {R : Type*} [Semiring R] {p q : R[X]} {d e : ℕ} {a b : R}
    (hp : TopAt p d a) (hq : TopAt q e b) : TopAt (p * q) (d + e) (a * b) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1,
    (coeff_mul_add_eq_of_natDegree_le hp.1 hq.1).trans (congrArg₂ (· * ·) hp.2 hq.2)⟩

private theorem TopAt.linear_pow {R : Type*} [Semiring R] {p : R[X]} {a : R}
    (hp : TopAt p 1 a) (j : ℕ) : TopAt (p ^ j) j (a ^ j) := by
  exact ⟨by simpa only [Nat.mul_one] using natDegree_pow_le_of_le j hp.1,
    by simpa only [Nat.mul_one, hp.2] using (coeff_pow_of_natDegree_le (m := j) hp.1)⟩

variable {K : Type*} [Field K]

private theorem swap_tilt_top (p : K[X][Y]) (u : K) :
    TopAt (swap (tilt p (X - C u))) (p.natDegree + (swap p).natDegree) (swap p).leadingCoeff := by
  let n := p.natDegree
  let r := (swap p).natDegree
  let T : K[X][Y] := Y - C (C u)
  let B : K[X][Y] := C X * T + 1
  let term (j : ℕ) := (p.coeff j).map (C : K →+* K[X]) * B ^ j * T ^ (n - j)
  have hsum : swap (tilt p (X - C u)) = ∑ j ∈ range (n + 1), term j := by
    simp only [tilt, map_sum, map_mul, map_pow, map_add, map_one, swap_Y, swap_C,
      Polynomial.map_sub, map_X, map_C, term, B, T, n]
  have hT : TopAt T 1 1 := ⟨natDegree_X_sub_C_le _, by simp [T]⟩
  have hB : TopAt B 1 X := by
    refine ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ T).trans hT.1) (by simp), ?_⟩
    simp [B, coeff_C_mul, coeff_one, hT.2]
  have hterm (j : ℕ) (hj : j ∈ range (n + 1)) :
      TopAt (term j) (n + r) (C ((p.coeff j).coeff r) * X ^ j) := by
    have hA : TopAt ((p.coeff j).map (C : K →+* K[X])) r (C ((p.coeff j).coeff r)) :=
      ⟨natDegree_map_le.trans (natDegree_coeff_le_natDegree_swap p j), coeff_map ..⟩
    have hd : r + j + (n - j) = n + r := by have := mem_range.mp hj; omega
    simpa only [hd, one_pow, mul_one, term] using
      ((hA.mul (hB.linear_pow j)).mul (hT.linear_pow (n - j)))
  rw [hsum]
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun j hj => (hterm j hj).1), ?_⟩
  change (∑ j ∈ range (n + 1), term j).coeff (n + r) = (swap p).coeff r
  rw [finsetSum_coeff, coeff_swap_eq_sum]
  exact sum_congr rfl fun j hj => (hterm j hj).2

/-- The coefficient at the predicted degree is exactly the original leading
`z`-coefficient, as a polynomial in `V`. -/
theorem coeff_swap_tilt (p : K[X][Y]) (u : K) :
    (swap (tilt p (X - C u))).coeff (p.natDegree + (swap p).natDegree) = (swap p).leadingCoeff :=
  (swap_tilt_top p u).2

/-- The exact `z`-degree after tilting by `z - u`, over an arbitrary field. -/
theorem natDegree_swap_tilt (p : K[X][Y]) (u : K) (hp : p ≠ 0) :
    (swap (tilt p (X - C u))).natDegree = p.natDegree + (swap p).natDegree := by
  have h := swap_tilt_top p u
  apply natDegree_eq_of_le_of_coeff_ne_zero h.1
  rw [h.2, leadingCoeff_ne_zero]
  exact fun he => hp (swap.injective (he.trans (map_zero swap).symm))

end Erdos104.Section
