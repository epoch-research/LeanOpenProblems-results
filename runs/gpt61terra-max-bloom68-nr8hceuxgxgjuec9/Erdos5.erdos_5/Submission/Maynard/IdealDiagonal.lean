import Submission.Maynard.SeparatedForms

/-!
# Exact diagonalization of the independent-coordinate mass form

For positive divisor vectors in a finite coordinate box, the quadratic form
with kernel `∏ᵢ 1/[dᵢ,eᵢ]` has an exact finite Selberg diagonal.  The proof
uses `∑_{u|gcd(d,e)} φ(u) = gcd(d,e)` in each coordinate, followed by finite
sum rearrangement.  No squarefreeness or asymptotics are needed.

This is the *unrestricted* independent-coordinate form.  The true fixed-
tuple local form additionally contains the cross-coordinate coprimality
restriction formalized in `SeparatedForms`; this file does not remove or
estimate that restriction.
-/

open Finset
open scoped BigOperators

namespace Maynard.IdealDiagonal

open Maynard.MultiSieve Maynard.MultiMass Maynard.CoefficientSupport
open GPY.DivisorHarmonic

/-- Reciprocal of an lcm as a gcd-totient divisor sum over any sufficiently
large positive interval. -/
theorem reciprocal_lcm_eq_sum {d e R : ℕ}
    (hd : 0 < d) (he : 0 < e) (hdR : d ≤ R) :
    (1 : ℝ) / (Nat.lcm d e : ℝ) =
      ∑ u ∈ Finset.Icc 1 R,
        if u ∣ d ∧ u ∣ e then (u.totient : ℝ) / ((d : ℝ) * (e : ℝ)) else 0 := by
  classical
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgR : g ≤ R := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)).trans hdR
  have hfilter : (Finset.Icc 1 R).filter (fun u => u ∣ d ∧ u ∣ e) = g.divisors := by
    ext u
    constructor
    · intro hu
      have hu' := (Finset.mem_filter.mp hu).2
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr hu', hg.ne'⟩
    · intro hu
      have hu' := (Nat.mem_divisors.mp hu).1
      have hboth : u ∣ d ∧ u ∣ e := Nat.dvd_gcd_iff.mp hu'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hu' hg, (Nat.le_of_dvd hg hu').trans hgR⟩, hboth⟩
  have hsum : (∑ u ∈ Finset.Icc 1 R,
      if u ∣ d ∧ u ∣ e then (u.totient : ℝ) else 0) = (g : ℝ) := by
    rw [← Finset.sum_filter, hfilter, ← Nat.cast_sum, Nat.sum_totient]
  have hlcm : (0 : ℝ) < Nat.lcm d e := by exact_mod_cast Nat.lcm_pos hd he
  have hde : (0 : ℝ) < (d : ℝ) * (e : ℝ) := by positivity
  have hmul : (g : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  calc
    _ = (g : ℝ) / ((d : ℝ) * (e : ℝ)) := by
      apply (div_eq_div_iff hlcm.ne' hde.ne').2
      nlinarith
    _ = (∑ u ∈ Finset.Icc 1 R,
        if u ∣ d ∧ u ∣ e then (u.totient : ℝ) else 0) /
          ((d : ℝ) * (e : ℝ)) := by rw [hsum]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> simp

/-- The product of vector coordinates, viewed as a real denominator. -/
noncomputable def vectorDen {k : ℕ} (d : Fin k → ℕ) : ℝ := ∏ i, (d i : ℝ)

/-- Product of coordinate totients. -/
noncomputable def vectorPhi {k : ℕ} (d : Fin k → ℕ) : ℝ := ∏ i, ((d i).totient : ℝ)

/-- The divisor-incidence kernel normalized by the vector product. -/
noncomputable def incidence {k : ℕ} (u d : Fin k → ℕ) : ℝ :=
  if VectorDvd u d then 1 / vectorDen d else 0

/-- Multidimensional lcm kernel as a finite sum of rank-one divisor kernels. -/
theorem reciprocal_lcm_product_eq_kernel {k R : ℕ} {d e : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hdR : ∀ i, d i ≤ R) :
    (1 : ℝ) / ∏ i, (coordLcm d e i : ℝ) =
      ∑ u ∈ boxTuples k R, vectorPhi u * incidence u d * incidence u e := by
  classical
  calc
    _ = ∏ i : Fin k, (1 : ℝ) / (coordLcm d e i : ℝ) := by
      rw [Finset.prod_div_distrib]
      simp
    _ = ∏ i : Fin k, ∑ u ∈ Finset.Icc 1 R,
        if u ∣ d i ∧ u ∣ e i then (u.totient : ℝ) / ((d i : ℝ) * (e i : ℝ)) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact reciprocal_lcm_eq_sum (hd i) (he i) (hdR i)
    _ = ∑ u ∈ boxTuples k R, ∏ i : Fin k,
        if u i ∣ d i ∧ u i ∣ e i then (u i).totient / ((d i : ℝ) * (e i : ℝ)) else 0 := by
      unfold boxTuples
      symm
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun i u => if u ∣ d i ∧ u ∣ e i then
          (u.totient : ℝ) / ((d i : ℝ) * (e i : ℝ)) else 0)
    _ = ∑ u ∈ boxTuples k R, vectorPhi u * incidence u d * incidence u e := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i) ↔
          VectorDvd u d ∧ VectorDvd u e := by simp [VectorDvd, forall_and]
      by_cases hdv : VectorDvd u d <;> by_cases hev : VectorDvd u e
      · have hall := hiff.mpr ⟨hdv, hev⟩
        rw [if_pos hall]
        simp only [incidence, if_pos hdv, if_pos hev]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        unfold vectorPhi vectorDen
        ring
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hev (hiff.mp h).2
        rw [if_neg hn]
        simp [hdv, hev, incidence]
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hdv (hiff.mp h).1
        rw [if_neg hn]
        simp [hdv, hev, incidence]
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hdv (hiff.mp h).1
        rw [if_neg hn]
        simp [hdv, hev, incidence]

/-- Abstract finite Gram-matrix expansion. -/
theorem gram_rearrange {α β : Type*} (D : Finset α) (U : Finset β)
    (c : α → ℝ) (a : β → ℝ) (v : β → α → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ U, c d * c e * (a u * v u d * v u e)) =
      ∑ u ∈ U, a u * (∑ d ∈ D, c d * v u d) ^ 2 := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ u ∈ U, ∑ e ∈ D, c d * c e * (a u * v u d * v u e) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = ∑ u ∈ U, ∑ d ∈ D, ∑ e ∈ D, c d * c e * (a u * v u d * v u e) := by
      rw [Finset.sum_comm]
    _ = ∑ u ∈ U, a u * (∑ d ∈ D, c d * v u d) ^ 2 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [pow_two, Finset.sum_mul_sum D D]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      ring

/-- The independent-coordinate lcm quadratic form. -/
noncomputable def idealMassForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e / ∏ i, (coordLcm d e i : ℝ)

/-- Exact finite multidimensional Selberg diagonal for the independent
coordinate form. -/
theorem idealMassForm_eq_diagonal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R) :
    idealMassForm D coeff =
      ∑ u ∈ boxTuples k R, vectorPhi u *
        (∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0) ^ 2 := by
  classical
  have hk : ∀ d ∈ D, ∀ e ∈ D,
      (1 : ℝ) / ∏ i, (coordLcm d e i : ℝ) =
        ∑ u ∈ boxTuples k R, vectorPhi u * incidence u d * incidence u e := by
    intro d hd e he
    exact reciprocal_lcm_product_eq_kernel (hpos d hd) (hpos e he) (hbound d hd)
  calc
    idealMassForm D coeff =
        ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ boxTuples k R,
          coeff d * coeff e * (vectorPhi u * incidence u d * incidence u e) := by
      unfold idealMassForm
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.mul_sum, ← hk d hd e he]
      ring
    _ = ∑ u ∈ boxTuples k R, vectorPhi u *
        (∑ d ∈ D, coeff d * incidence u d) ^ 2 :=
      gram_rearrange D (boxTuples k R) coeff vectorPhi incidence
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 2
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : VectorDvd u d <;> simp [incidence, h, div_eq_mul_inv]

/-- The independent-coordinate form is nonnegative for all real weights. -/
theorem idealMassForm_nonneg {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R) :
    0 ≤ idealMassForm D coeff := by
  rw [idealMassForm_eq_diagonal D coeff hpos hbound]
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (Finset.prod_nonneg (fun i hi => Nat.cast_nonneg _)) (sq_nonneg _)

#print axioms reciprocal_lcm_eq_sum
#print axioms reciprocal_lcm_product_eq_kernel
#print axioms gram_rearrange
#print axioms idealMassForm_eq_diagonal
#print axioms idealMassForm_nonneg

end Maynard.IdealDiagonal
