import Submission.Maynard.PrimeSlice

/-!
# Möbius expansion of cross-coordinate collisions

For product-squarefree divisor vectors, pairwise coprimality of the
coordinate lcms is equivalent to coprimality of every directed
cross-coordinate pair.  This indicator has an exact finite Möbius expansion
indexed by a separate divisor on each directed edge.  No collision estimate
is asserted here.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.CollisionKernel

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.SeparatedLocal
open Maynard.MobiusInterval

/-- A directed pair of distinct coordinates. -/
abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

/-- Directed cross-coordinate coprimality. -/
def CrossCoprime {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∀ a : Edge k, Nat.Coprime (d a.val.1) (e a.val.2)

instance crossCoprimeDecidable {k : ℕ} (d e : Fin k → ℕ) : Decidable (CrossCoprime d e) := by
  unfold CrossCoprime
  infer_instance

/-- Product-squarefree support forces its coordinates to be pairwise coprime. -/
theorem coordinate_coprime_of_squarefree_product {k : ℕ} (d : Fin k → ℕ)
    (hsq : Squarefree (∏ i, d i)) {i j : Fin k} (hij : i ≠ j) :
    Nat.Coprime (d i) (d j) := by
  classical
  have hdiv : d i * d j ∣ ∏ x, d x := by
    have h := Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin k)) Finset.univ d
      (Finset.subset_univ _)
    simpa [Finset.prod_pair hij] using h
  exact Nat.coprime_of_squarefree_mul (Squarefree.squarefree_of_dvd hdiv hsq)

/-- For product-squarefree supports the pairwise lcm condition consists
exactly of the directed cross-coordinate coprimality conditions. -/
theorem pairwiseCoordinates_iff_cross {k : ℕ} (d e : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (he : Squarefree (∏ i, e i)) :
    PairwiseCoordinates d e ↔ CrossCoprime d e := by
  constructor
  · intro hp a
    have hpair := hp a.val.1 a.val.2 a.property
    exact (hpair.of_dvd_left (Nat.dvd_lcm_left _ _)).of_dvd_right (Nat.dvd_lcm_right _ _)
  · intro hc i j hij
    have hdd := coordinate_coprime_of_squarefree_product d hd hij
    have hee := coordinate_coprime_of_squarefree_product e he hij
    have hde : Nat.Coprime (d i) (e j) := hc ⟨(i, j), hij⟩
    have hed : Nat.Coprime (e i) (d j) := (hc ⟨(j, i), Ne.symm hij⟩).symm
    have hprod : Nat.Coprime (d i * e i) (d j * e j) :=
      (hdd.mul_right hde).mul_left (hed.mul_right hee)
    exact (hprod.of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

/-- Möbius divisor sum for a gcd, over a large positive interval. -/
theorem coprime_indicator_eq_mobius_sum {a b R : ℕ}
    (ha : 0 < a) (hb : 0 < b) (haR : a ≤ R) :
    (if Nat.Coprime a b then (1 : ℝ) else 0) =
      ∑ s ∈ Finset.Icc 1 R,
        if s ∣ a ∧ s ∣ b then ((μ s : ℤ) : ℝ) else 0 := by
  classical
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgR : g ≤ R := (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans haR
  have hfilter : (Finset.Icc 1 R).filter (fun s => s ∣ a ∧ s ∣ b) = g.divisors := by
    ext s
    constructor
    · intro hs
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (Finset.mem_filter.mp hs).2, hg.ne'⟩
    · intro hs
      have hs' := (Nat.mem_divisors.mp hs).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hs' hg, (Nat.le_of_dvd hg hs').trans hgR⟩,
        Nat.dvd_gcd_iff.mp hs'⟩
  rw [← Finset.sum_filter, hfilter, sum_moebius_divisors]

/-- Box of directed-edge divisor variables. -/
noncomputable def edgeBox (k R : ℕ) : Finset (Edge k → ℕ) :=
  Fintype.piFinset (fun _ : Edge k => Finset.Icc 1 R)

/-- Product of edge Möbius values. -/
noncomputable def edgeMu {k : ℕ} (s : Edge k → ℕ) : ℝ :=
  ∏ a, ((μ (s a) : ℤ) : ℝ)

/-- Each edge variable divides its source `d` coordinate and its target
`e` coordinate. -/
def EdgeDivides {k : ℕ} (s : Edge k → ℕ) (d e : Fin k → ℕ) : Prop :=
  ∀ a, s a ∣ d a.val.1 ∧ s a ∣ e a.val.2

instance edgeDividesDecidable {k : ℕ} (s : Edge k → ℕ) (d e : Fin k → ℕ) :
    Decidable (EdgeDivides s d e) := by
  unfold EdgeDivides
  infer_instance

/-- Exact finite expansion of the cross-coprimality indicator. -/
theorem cross_indicator_eq_edge_sum {k R : ℕ} (d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hdR : ∀ i, d i ≤ R) :
    (if CrossCoprime d e then (1 : ℝ) else 0) =
      ∑ s ∈ edgeBox k R, if EdgeDivides s d e then edgeMu s else 0 := by
  classical
  calc
    _ = ∏ a : Edge k, if Nat.Coprime (d a.val.1) (e a.val.2) then (1 : ℝ) else 0 := by
      rw [Finset.prod_ite_zero]
      simp [CrossCoprime]
    _ = ∏ a : Edge k, ∑ s ∈ Finset.Icc 1 R,
        if s ∣ d a.val.1 ∧ s ∣ e a.val.2 then ((μ s : ℤ) : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro a ha
      exact coprime_indicator_eq_mobius_sum (hd a.val.1) (he a.val.2) (hdR a.val.1)
    _ = ∑ s ∈ edgeBox k R, ∏ a : Edge k,
        if s a ∣ d a.val.1 ∧ s a ∣ e a.val.2 then ((μ (s a) : ℤ) : ℝ) else 0 := by
      unfold edgeBox
      symm
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun (a : Edge k) s => if s ∣ d a.val.1 ∧ s ∣ e a.val.2 then ((μ s : ℤ) : ℝ) else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_ite_zero]
      simp [EdgeDivides, edgeMu]

/-- The actual coordinate-lcm coprimality indicator has this exact edge
expansion on product-squarefree support. -/
theorem pairwise_indicator_eq_edge_sum {k R : ℕ} (d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hdR : ∀ i, d i ≤ R)
    (hdsq : Squarefree (∏ i, d i)) (hesq : Squarefree (∏ i, e i)) :
    (if PairwiseCoordinates d e then (1 : ℝ) else 0) =
      ∑ s ∈ edgeBox k R, if EdgeDivides s d e then edgeMu s else 0 := by
  simpa only [pairwiseCoordinates_iff_cross d e hdsq hesq] using
    cross_indicator_eq_edge_sum d e hd he hdR

#print axioms coordinate_coprime_of_squarefree_product
#print axioms pairwiseCoordinates_iff_cross
#print axioms coprime_indicator_eq_mobius_sum
#print axioms cross_indicator_eq_edge_sum
#print axioms pairwise_indicator_eq_edge_sum

end Maynard.CollisionKernel
