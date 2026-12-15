import Submission.Maynard.SampledDiagonal

/-!
# The exact prime-coordinate Selberg kernel

The multiplicative function `g`, with `g(p)=p-2`, has squarefree divisor
sum `φ`.  This gives a finite rank-one expansion for the kernel
`1/φ([d,e])`, and its coordinatewise analogue.  The formulas permit the
prime `2`, where `g(2)=0`; no division by `g` is used here.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeKernel

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.IdealDiagonal
open GPY.DivisorHarmonic

/-- Real-valued Euler totient as an arithmetic function. -/
noncomputable def phiAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ), by simp⟩

theorem phiAF_apply (n : ℕ) : phiAF n = (n.totient : ℝ) := rfl

theorem phiAF_multiplicative : phiAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [phiAF]
  · intro m n hm hn hcop
    simp [phiAF, Nat.totient_mul hcop]

/-- The multiplicative prime-coordinate function, with local value `p-2`. -/
noncomputable def primeG : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (p : ℝ) - 2)

theorem primeG_multiplicative : primeG.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem primeG_prime {p : ℕ} (hp : p.Prime) : primeG p = (p : ℝ) - 2 := by
  simp [primeG, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

theorem primeG_nonneg (n : ℕ) : 0 ≤ primeG n := by
  by_cases hn : n = 0
  · simp [hn, primeG]
  · rw [primeG, ArithmeticFunction.prodPrimeFactors_apply hn]
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

/-- On squarefree integers `φ(n) = ∑_{d|n} g(d)`. -/
theorem sum_primeG_divisors {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, primeG d) = (n.totient : ℝ) := by
  rw [← primeG_multiplicative.prodPrimeFactors_one_add_of_squarefree hn]
  have hprod : (∏ p ∈ n.primeFactors, (1 + primeG p)) =
      ∏ p ∈ n.primeFactors, phiAF p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [primeG_prime hp', phiAF_apply, Nat.totient_prime hp', Nat.cast_sub hp'.one_le]
    push_cast
    ring
  rw [hprod, phiAF_multiplicative.prod_primeFactors hn, phiAF_apply]

/-- Totients satisfy the gcd--lcm multiplicative identity for positive
arguments. -/
theorem phi_gcd_mul_phi_lcm {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ((Nat.gcd d e).totient : ℝ) * ((Nat.lcm d e).totient : ℝ) =
      (d.totient : ℝ) * (e.totient : ℝ) := by
  have hg : 0 < (Nat.gcd d e).totient := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left e hd)
  have hg0 : (phiAF (Nat.gcd d e)) ≠ 0 := by
    change ((Nat.gcd d e).totient : ℝ) ≠ 0
    exact_mod_cast hg.ne'
  have h := phiAF_multiplicative.map_lcm (x := d) (y := e) hg0
  simp only [phiAF_apply] at h
  have hg' : ((Nat.gcd d e).totient : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp at h
  nlinarith

/-- The exact scalar prime kernel, over any sufficiently large box. -/
theorem reciprocal_totient_lcm_eq_sum {d e R : ℕ}
    (hd : 0 < d) (he : 0 < e) (hdR : d ≤ R) (hsq : Squarefree d) :
    (1 : ℝ) / ((Nat.lcm d e).totient : ℝ) =
      ∑ u ∈ Finset.Icc 1 R,
        if u ∣ d ∧ u ∣ e then primeG u /
          ((d.totient : ℝ) * (e.totient : ℝ)) else 0 := by
  classical
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgR : g ≤ R := (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)).trans hdR
  have hgsq : Squarefree g := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left d e) hsq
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
      if u ∣ d ∧ u ∣ e then primeG u else 0) = (g.totient : ℝ) := by
    rw [← Finset.sum_filter, hfilter, sum_primeG_divisors hgsq]
  have hlcm : (0 : ℝ) < (Nat.lcm d e).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos hd he)
  have hde : (0 : ℝ) < (d.totient : ℝ) * (e.totient : ℝ) := by
    have hd' : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
    have he' : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he
    positivity
  have hmul : (g.totient : ℝ) * ((Nat.lcm d e).totient : ℝ) =
      (d.totient : ℝ) * (e.totient : ℝ) := phi_gcd_mul_phi_lcm hd he
  calc
    _ = (g.totient : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)) := by
      apply (div_eq_div_iff hlcm.ne' hde.ne').2
      nlinarith
    _ = (∑ u ∈ Finset.Icc 1 R,
        if u ∣ d ∧ u ∣ e then primeG u else 0) /
          ((d.totient : ℝ) * (e.totient : ℝ)) := by rw [hsum]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> simp

/-- Product of the local `g` factors over the coordinates. -/
noncomputable def vectorG {k : ℕ} (u : Fin k → ℕ) : ℝ := ∏ i, primeG (u i)

theorem vectorG_nonneg {k : ℕ} (u : Fin k → ℕ) : 0 ≤ vectorG u :=
  Finset.prod_nonneg (fun i hi => primeG_nonneg (u i))

/-- Divisor-incidence kernel normalized by coordinate totients. -/
noncomputable def primeIncidence {k : ℕ} (u d : Fin k → ℕ) : ℝ :=
  if VectorDvd u d then 1 / vectorPhi d else 0

/-- Multidimensional reciprocal-totient lcm kernel as a finite sum of
rank-one divisor kernels. -/
theorem reciprocal_totient_lcm_product_eq_kernel {k R : ℕ} {d e : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hdR : ∀ i, d i ≤ R)
    (hsq : Squarefree (∏ i, d i)) :
    (1 : ℝ) / ∏ i, ((coordLcm d e i).totient : ℝ) =
      ∑ u ∈ boxTuples k R, vectorG u * primeIncidence u d * primeIncidence u e := by
  classical
  have hsq' : ∀ i, Squarefree (d i) := fun i =>
    Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) hsq
  calc
    _ = ∏ i : Fin k, (1 : ℝ) / ((coordLcm d e i).totient : ℝ) := by
      rw [Finset.prod_div_distrib]
      simp
    _ = ∏ i : Fin k, ∑ u ∈ Finset.Icc 1 R,
        if u ∣ d i ∧ u ∣ e i then primeG u /
          (((d i).totient : ℝ) * ((e i).totient : ℝ)) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact reciprocal_totient_lcm_eq_sum (hd i) (he i) (hdR i) (hsq' i)
    _ = ∑ u ∈ boxTuples k R, ∏ i : Fin k,
        if u i ∣ d i ∧ u i ∣ e i then primeG (u i) /
          (((d i).totient : ℝ) * ((e i).totient : ℝ)) else 0 := by
      unfold boxTuples
      symm
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun i u => if u ∣ d i ∧ u ∣ e i then primeG u /
          (((d i).totient : ℝ) * ((e i).totient : ℝ)) else 0)
    _ = ∑ u ∈ boxTuples k R, vectorG u * primeIncidence u d * primeIncidence u e := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i) ↔
          VectorDvd u d ∧ VectorDvd u e := by simp [VectorDvd, forall_and]
      by_cases hdv : VectorDvd u d <;> by_cases hev : VectorDvd u e
      · have hall := hiff.mpr ⟨hdv, hev⟩
        rw [if_pos hall]
        simp only [primeIncidence, if_pos hdv, if_pos hev]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        unfold vectorG vectorPhi
        ring
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hev (hiff.mp h).2
        rw [if_neg hn]
        simp [hdv, hev, primeIncidence]
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hdv (hiff.mp h).1
        rw [if_neg hn]
        simp [hdv, hev, primeIncidence]
      · have hn : ¬ ∀ i : Fin k, u i ∣ d i ∧ u i ∣ e i := fun h => hdv (hiff.mp h).1
        rw [if_neg hn]
        simp [hdv, hev, primeIncidence]

#print axioms phiAF_multiplicative
#print axioms primeG_nonneg
#print axioms sum_primeG_divisors
#print axioms phi_gcd_mul_phi_lcm
#print axioms reciprocal_totient_lcm_eq_sum
#print axioms reciprocal_totient_lcm_product_eq_kernel

end Maynard.PrimeKernel
