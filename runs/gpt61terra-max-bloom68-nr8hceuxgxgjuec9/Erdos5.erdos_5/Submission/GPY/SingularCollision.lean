import Submission.GPY.SingularSecondCRT

/-!
# Pointwise large-prime collision majorant

A prime `p ≥ max(2, |S|)` gives a local factor at most one unless it
identifies two distinct shifts.  In the latter case the factor is at most
`1 + C_|S|/p`.  Thus the entire large-prime tail is bounded by a finite
product over the prime divisors of the pairwise differences.  This gives an
explicit pointwise route to Gallagher's upper tail; averaging the majorant
is a separate step.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.SingularCollision

open GPY.SingularLocal GPY.SingularBoxes GPY.SingularDistinct GPY.SubsetCounting
open GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower
open GPY.SingularSecondMoment

/-- Two naturals are congruent modulo `q` exactly when `q` divides their
(nonnegative) distance. -/
theorem modEq_iff_dvd_dist (q a b : ℕ) :
    a ≡ b [MOD q] ↔ q ∣ Nat.dist a b := by
  by_cases hab : a ≤ b
  · rw [Nat.dist_eq_sub_of_le hab]
    exact Nat.modEq_iff_dvd' hab
  · have hba : b ≤ a := by omega
    rw [Nat.dist_comm a b, Nat.dist_eq_sub_of_le hba]
    constructor
    · intro h
      exact (Nat.modEq_iff_dvd' hba).mp h.symm
    · intro h
      exact ((Nat.modEq_iff_dvd' hba).mpr h).symm

/-- A large modulus has a collision on `S` if it identifies two distinct
shifts. -/
def hasCollision (q : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ q ∣ Nat.dist a b

/-- If there is no collision, the local factor is at most one, provided the
modulus is at least the number of shifts. -/
theorem setLocalFactor_le_one_of_no_collision (q : ℕ) (S : Finset ℕ)
    (hq : 2 ≤ q) (hk : S.card ≤ q) (hnc : ¬ hasCollision q S) :
    setLocalFactor q S ≤ 1 := by
  classical
  have hinj : Set.InjOn (fun a : ℕ => a % q) S := by
    intro a ha b hb heq
    by_contra hab
    apply hnc
    refine ⟨a, ha, b, hb, hab, ?_⟩
    exact (modEq_iff_dvd_dist q a b).mp heq
  have hc : (setResidues q S).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have heq : setLocalFactor q S = distinctFactor S.card q := by
    rw [setLocalFactor, hc, distinctFactor]
    congr 1
    field_simp
  rw [heq]
  exact (distinctFactor_bounds S.card q hq hk).2.1

/-- The large-prime factor associated with one positive distance.  At zero
(the diagonal of a tuple) the prime-factor set is empty and the weight is 1. -/
noncomputable def gapWeight (k Y d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => Y ≤ p),
    (1 + localConstant k / (p : ℝ))

theorem gapWeight_ge_one (k Y d : ℕ) : 1 ≤ gapWeight k Y d := by
  unfold gapWeight
  apply Finset.one_le_prod
  intro p hp
  have h := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg p)
  linarith

theorem gapWeight_zero (k Y : ℕ) : gapWeight k Y 0 = 1 := by
  simp [gapWeight, Nat.primeFactors_zero]

/-- Product of distance weights over ordered pairs of shifts. -/
noncomputable def collisionMajorant (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∏ a ∈ S, ∏ b ∈ S, gapWeight S.card Y (Nat.dist a b)

theorem collisionMajorant_ge_one (S : Finset ℕ) (Y : ℕ) :
    1 ≤ collisionMajorant S Y := by
  unfold collisionMajorant
  apply Finset.one_le_prod
  intro a ha
  exact Finset.one_le_prod (fun b hb => gapWeight_ge_one _ _ _)

/-- A single modulus contribution for one ordered pair of shifts. -/
noncomputable def pairPrimeFactor (k q a b : ℕ) : ℝ :=
  if q.Prime ∧ a ≠ b ∧ q ∣ Nat.dist a b then
    1 + localConstant k / (q : ℝ) else 1

theorem pairPrimeFactor_ge_one (k q a b : ℕ) : 1 ≤ pairPrimeFactor k q a b := by
  classical
  unfold pairPrimeFactor
  split_ifs
  · have h := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg q)
    linarith
  · rfl

/-- A prime-masked local factor is bounded by the product of the pairwise
collision factors at the same modulus. -/
theorem primeFactor_le_pair_product (S : Finset ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hk : S.card ≤ q) :
    primeFactor S q ≤ ∏ a ∈ S, ∏ b ∈ S, pairPrimeFactor S.card q a b := by
  classical
  let P := S.product S
  let f : ℕ × ℕ → ℝ := fun ab => pairPrimeFactor S.card q ab.1 ab.2
  have hpairs : 1 ≤ ∏ ab ∈ P, f ab :=
    Finset.one_le_prod (fun ab hab => pairPrimeFactor_ge_one _ _ _ _)
  have hreorder : (∏ ab ∈ P, f ab) = ∏ a ∈ S, ∏ b ∈ S, pairPrimeFactor S.card q a b := by
    exact Finset.prod_product _ _ _
  rw [← hreorder]
  by_cases hprime : q.Prime
  · by_cases hcoll : hasCollision q S
    · obtain ⟨a, ha, b, hb, hab, hd⟩ := hcoll
      have hpair : (a, b) ∈ P := Finset.mem_product.mpr ⟨ha, hb⟩
      have hsingle : f (a, b) ≤ ∏ ab ∈ P, f ab := by
        have hb := Finset.prod_le_prod_of_subset_of_one_le
          (Finset.singleton_subset_iff.mpr hpair)
          (fun x hx => (pairPrimeFactor_ge_one S.card q x.1 x.2).trans' (by norm_num))
          (fun x hx hnot => pairPrimeFactor_ge_one S.card q x.1 x.2)
        simpa only [Finset.prod_singleton] using hb
      have hupper := (abs_le.mp (setLocalFactor_abs_le q hq S)).2
      have hfac : primeFactor S q ≤ f (a, b) := by
        have hf : f (a, b) = 1 + localConstant S.card / (q : ℝ) := by
          simp [f, pairPrimeFactor, hprime, hab, hd]
        rw [primeFactor, if_pos hprime, hf]
        linarith
      exact hfac.trans hsingle
    · have hlocal := setLocalFactor_le_one_of_no_collision q S hq hk hcoll
      simpa only [primeFactor, if_pos hprime] using hlocal.trans hpairs
  · simpa [primeFactor, hprime] using hpairs

/-- The product of all pair factors in a finite tail is bounded by the
weight of the corresponding distance. -/
theorem pair_prime_tail_le_gapWeight (k Y N a b : ℕ) :
    (∏ q ∈ Finset.Ico Y N, pairPrimeFactor k q a b) ≤
      gapWeight k Y (Nat.dist a b) := by
  classical
  by_cases hab : a = b
  · subst b
    simp [pairPrimeFactor, gapWeight_zero, Nat.dist_self]
  · have hd0 : Nat.dist a b ≠ 0 := (Nat.dist_pos_of_ne hab).ne'
    let T := (Finset.Ico Y N).filter (fun q => q.Prime ∧ q ∣ Nat.dist a b)
    let U := (Nat.dist a b).primeFactors.filter (fun q => Y ≤ q)
    let f : ℕ → ℝ := fun q => 1 + localConstant k / (q : ℝ)
    have hsub : T ⊆ U := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqi := Finset.mem_Ico.mp hq'.1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq'.2.1, hq'.2.2, hd0⟩, hqi.1⟩
    have hprod : (∏ q ∈ T, f q) ≤ ∏ q ∈ U, f q := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      · intro q hq
        dsimp [f]
        have h := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg q)
        linarith
      · intro q hq hnot
        dsimp [f]
        have h := div_nonneg (localConstant_nonneg k) (Nat.cast_nonneg q)
        linarith
    have heq : (∏ q ∈ Finset.Ico Y N, pairPrimeFactor k q a b) = ∏ q ∈ T, f q := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro q hq
      simp [pairPrimeFactor, f, hab]
    simpa [heq, gapWeight, U, f] using hprod

/-- Uniform pointwise bound for any finite tail of local factors. -/
theorem finite_prime_tail_le_collisionMajorant (S : Finset ℕ) (Y N : ℕ)
    (hY2 : 2 ≤ Y) (hYk : S.card ≤ Y) :
    (∏ q ∈ Finset.Ico Y N, primeFactor S q) ≤ collisionMajorant S Y := by
  classical
  have hlocal : (∏ q ∈ Finset.Ico Y N, primeFactor S q) ≤
      ∏ q ∈ Finset.Ico Y N, ∏ a ∈ S, ∏ b ∈ S, pairPrimeFactor S.card q a b := by
    apply Finset.prod_le_prod (fun q hq => primeFactor_nonneg S q)
    intro q hq
    have hq' := (Finset.mem_Ico.mp hq).1
    exact primeFactor_le_pair_product S q (hY2.trans hq') (hYk.trans hq')
  have hswap : (∏ q ∈ Finset.Ico Y N, ∏ a ∈ S, ∏ b ∈ S,
      pairPrimeFactor S.card q a b) =
      ∏ a ∈ S, ∏ b ∈ S, ∏ q ∈ Finset.Ico Y N, pairPrimeFactor S.card q a b := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro a ha
    rw [Finset.prod_comm]
  have hbound : (∏ a ∈ S, ∏ b ∈ S, ∏ q ∈ Finset.Ico Y N,
      pairPrimeFactor S.card q a b) ≤ collisionMajorant S Y := by
    unfold collisionMajorant
    apply Finset.prod_le_prod
    · intro a ha
      exact Finset.prod_nonneg (fun b hb => Finset.prod_nonneg
        (fun q hq => (pairPrimeFactor_ge_one _ _ _ _).trans' (by norm_num)))
    · intro a ha
      apply Finset.prod_le_prod
      · intro b hb
        exact Finset.prod_nonneg (fun q hq =>
          (pairPrimeFactor_ge_one _ _ _ _).trans' (by norm_num))
      · intro b hb
        exact pair_prime_tail_le_gapWeight S.card Y N a b
  exact (hlocal.trans_eq hswap).trans hbound

/-- Pointwise upper bound for the full singular series: small-prime cutoff
times a finite collision majorant. -/
theorem singularSeries_le_cutoff_collisionMajorant (S : Finset ℕ) (Y : ℕ)
    (hY2 : 2 ≤ Y) (hYk : S.card ≤ Y) :
    singularSeries S ≤ cutoff S Y * collisionMajorant S Y := by
  apply le_of_tendsto (tendsto_singularSeries_product S)
  filter_upwards [eventually_ge_atTop Y] with N hN
  have htail := finite_prime_tail_le_collisionMajorant S Y N hY2 hYk
  have hprod := mul_le_mul_of_nonneg_left htail (cutoff_nonneg S Y)
  have hsplit := Finset.prod_Ico_consecutive (primeFactor S)
    (show 0 ≤ Y by omega) hN
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
  change (∏ q ∈ Finset.range N, primeFactor S q) ≤ cutoff S Y * collisionMajorant S Y
  rw [← hsplit]
  exact hprod

#print axioms modEq_iff_dvd_dist
#print axioms setLocalFactor_le_one_of_no_collision
#print axioms primeFactor_le_pair_product
#print axioms pair_prime_tail_le_gapWeight
#print axioms finite_prime_tail_le_collisionMajorant
#print axioms singularSeries_le_cutoff_collisionMajorant

end GPY.SingularCollision
