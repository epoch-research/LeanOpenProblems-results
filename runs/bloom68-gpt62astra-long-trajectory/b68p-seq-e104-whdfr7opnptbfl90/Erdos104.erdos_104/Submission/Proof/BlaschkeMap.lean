import Submission.Proof.BlaschkeBase
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Disjoint unit pairs and cubic circle maps

For two different unit endpoints, equality under the cubic Blaschke product
`b_t(z) = z² (z-t)/(1-conj(t)*z)` is exactly the unit-circle test at the
pair sum. This is an equality of actual readings, not an approximate limit.
-/
namespace Audit104.PhaseMatching

open Finset
open scoped ComplexConjugate Classical
noncomputable section

def cubicMap (t z : ℂ) : ℂ := z^2 * (z-t) / (1-conj t*z)

private theorem unit_mul {x : ℂ} (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx,one_pow,Complex.ofReal_one]

private theorem norm_of_mul {d : ℂ} (hd : d * conj d = 1) : ‖d‖ = 1 := by
  have h := congrArg norm hd
  simp only [norm_mul,Complex.norm_conj,norm_one] at h
  nlinarith [norm_nonneg d]

private theorem denom_ne {x t : ℂ} (hx : ‖x‖ = 1) (ht : ‖t‖ < 1) : 1-conj t*x ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_one,norm_mul,Complex.norm_conj,hx,mul_one] at hn
  linarith

/-- Agreement on a nondegenerate pair is equivalent to actual unit incidence. -/
theorem cubicMap_eq_iff {t x y : ℂ} (ht : ‖t‖ < 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) : cubicMap t x = cubicMap t y ↔ dist (x+y) t = 1 := by
  let d := t - (x+y)
  let L := x^2*(x-t)*(1-conj t*y) - y^2*(y-t)*(1-conj t*x)
  have hfactor : L = (x-y)*x*y*(d*conj d-1) := by
    dsimp [L,d]
    rw [map_sub,map_add]
    linear_combination (x-y)*(t-(x+y))*(y*unit_mul hx+x*unit_mul hy)
  have hn : (x-y)*x*y ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))) (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))
  rw [cubicMap,cubicMap,div_eq_div_iff (denom_ne hx ht) (denom_ne hy ht),← sub_eq_zero]
  change L = 0 ↔ _
  rw [hfactor,mul_eq_zero,or_iff_right hn,sub_eq_zero,dist_eq_norm,norm_sub_rev]
  exact ⟨norm_of_mul,unit_mul⟩

/-- All `2n` entries are distinct, including entries across different pairs.
Zero sums are forbidden, since different antipodal pairs could have one sum. -/
structure Matching (n : ℕ) where
  ends : (Fin n × Fin 2) ↪ ℂ
  unit : ∀ j, ‖ends j‖ = 1
  nozero : ∀ i, ends (i,0) + ends (i,1) ≠ 0

def Matching.pin {n : ℕ} (M : Matching n) (i : Fin n) : ℂ := M.ends (i,0) + M.ends (i,1)

theorem Matching.pin_injective {n : ℕ} (M : Matching n) : Function.Injective M.pin := by
  intro i j he
  let S := M.pin i
  have hs : S ≠ 0 := M.nozero i
  have hi : M.ends (i,0) ≠ M.ends (i,1) := M.ends.injective.ne (by simp)
  have hau (k : Fin 2) : dist (M.ends (i,k)) 0 = 1 := (dist_zero_right _).trans (M.unit _)
  have hbu (k : Fin 2) : dist (M.ends (j,k)) 0 = 1 := (dist_zero_right _).trans (M.unit _)
  have hbar (l : Fin n) (k : Fin 2) : dist (M.ends (l,k)) (M.pin l) = 1 := by
    fin_cases k <;> simp [Matching.pin,dist_eq_norm,M.unit]
  obtain h | h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hs hi (hbar i 0) (hbar i 1) (show dist (M.ends (j,0)) S = 1 by dsimp only [S]; rw [he]; exact hbar j 0) (hau 0) (hau 1) (hbu 0)
  · exact (congrArg Prod.fst (M.ends.injective h)).symm
  · exact (congrArg Prod.fst (M.ends.injective h)).symm

/-- The collisions are counted by pair indices, not by individual endpoints. -/
def Matching.hits {n : ℕ} (M : Matching n) (t : ℂ) : Finset (Fin n) :=
  univ.filter fun i ↦ cubicMap t (M.ends (i,0)) = cubicMap t (M.ends (i,1))

@[simp] theorem Matching.mem_hits {n : ℕ} (M : Matching n) {i : Fin n} {t : ℂ} (ht : ‖t‖ < 1) :
    i ∈ M.hits t ↔ dist (M.pin i) t = 1 := by
  rw [Matching.hits,mem_filter,and_iff_right (mem_univ i)]
  exact cubicMap_eq_iff ht (M.unit _) (M.unit _) (M.ends.injective.ne (by simp))

end
end Audit104.PhaseMatching
