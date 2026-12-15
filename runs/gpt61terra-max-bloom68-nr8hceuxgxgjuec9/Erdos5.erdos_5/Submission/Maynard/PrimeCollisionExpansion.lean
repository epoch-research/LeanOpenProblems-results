import Submission.Maynard.CollisionExpansion
import Submission.Maynard.PrimeDiagonal
import Submission.Maynard.CollisionTail

/-!
# Prime-coordinate directed-edge expansion

The actual restricted prime form admits an exact finite expansion over the
ordinary Selberg divisor vectors and the directed cross-coordinate collision
divisors.  The selected coordinate is imposed by truncating the coefficient
before taking each independent prime Selberg transform.  The trivial edge
vector contributes precisely the ideal prime form, leaving an explicit signed
nontrivial tail.  This division-free identity also permits the local factor
`g(2)=0`; no collision estimate is asserted here.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeCollisionExpansion

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.SeparatedLocal
open Maynard.SeparatedForms Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.PrimeKernel Maynard.PrimeDiagonal Maynard.CollisionKernel
open Maynard.CollisionCoordinates Maynard.CollisionExpansion
open GPY.DivisorHarmonic

/-- Prime-incidence and edge-divisibility indicators separate after
forming the left and right required lcm vectors. -/
theorem prime_incidence_edge_factor {k : ℕ} (u d e : Fin k → ℕ)
    (s : Edge k → ℕ) :
    (vectorG u * primeIncidence u d * primeIncidence u e) *
      (if EdgeDivides s d e then edgeMu s else 0) =
    vectorG u * edgeMu s * primeIncidence (leftRequired u s) d *
      primeIncidence (rightRequired u s) e := by
  classical
  have hiff := required_dvd_iff u d e s
  by_cases hd : VectorDvd u d <;> by_cases he : VectorDvd u e <;>
    by_cases hs : EdgeDivides s d e <;> by_cases hl : VectorDvd (leftRequired u s) d <;>
      by_cases hr : VectorDvd (rightRequired u s) e <;>
        simp_all [primeIncidence] <;> ring

/-- The prime Selberg transform before multiplication by `μ(u)g(u)`. -/
noncomputable def primeInner {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) : ℝ :=
  ∑ d ∈ D, primeTruncate i coeff d * primeIncidence u d

theorem primeInner_eq_sum {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) :
    primeInner D coeff i u =
      ∑ d ∈ D, if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0 := by
  unfold primeInner
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : VectorDvd u d <;> by_cases hi : d i = 1 <;>
    simp [primeTruncate, primeIncidence, h, hi, div_eq_mul_inv]

theorem primeInner_eq_zero_of_coord_ne_one {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (i : Fin k) (u : Fin k → ℕ) (hu : u i ≠ 1) : primeInner D coeff i u = 0 := by
  rw [primeInner_eq_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hno : ¬ (VectorDvd u d ∧ d i = 1) := by
    rintro ⟨hud, hdi⟩
    have : u i ∣ 1 := by simpa [hdi] using hud i
    exact hu (Nat.dvd_one.mp this)
  simp [hno]

/-- Expand one restricted prime-form summand into diagonal and collision
variables. -/
theorem prime_summand_eq_edge_expansion {k R : ℕ} (d e : Fin k → ℕ)
    (cd ce : ℝ) (i : Fin k) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    (hdR : ∀ j, d j ≤ R)
    (hdsq : Squarefree (∏ j, d j)) (hesq : Squarefree (∏ j, e j)) :
    (if PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 then
      cd * ce / ∏ j, ((coordLcm d e j).totient : ℝ) else 0) =
      ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorG u * edgeMu s *
          (primeTruncate i (fun _ => cd) d * primeIncidence (leftRequired u s) d) *
          (primeTruncate i (fun _ => ce) e * primeIncidence (rightRequired u s) e) := by
  classical
  have hk := reciprocal_totient_lcm_product_eq_kernel hd he hdR hdsq
  have hc := pairwise_indicator_eq_edge_sum d e hd he hdR hdsq hesq
  calc
    _ = primeTruncate i (fun _ => cd) d * primeTruncate i (fun _ => ce) e *
        ((1 : ℝ) / ∏ j, ((coordLcm d e j).totient : ℝ)) *
        (if PairwiseCoordinates d e then (1 : ℝ) else 0) := by
      by_cases hp : PairwiseCoordinates d e <;> by_cases hdi : d i = 1 <;>
        by_cases hei : e i = 1 <;> simp [primeTruncate, hp, hdi, hei] <;> ring
    _ = primeTruncate i (fun _ => cd) d * primeTruncate i (fun _ => ce) e *
        (∑ u ∈ boxTuples k R, vectorG u * primeIncidence u d * primeIncidence u e) *
        (∑ s ∈ edgeBox k R, if EdgeDivides s d e then edgeMu s else 0) := by rw [hk, hc]
    _ = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        primeTruncate i (fun _ => cd) d * primeTruncate i (fun _ => ce) e *
          ((vectorG u * primeIncidence u d * primeIncidence u e) *
            (if EdgeDivides s d e then edgeMu s else 0)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      rw [prime_incidence_edge_factor]
      ring

/-- Exact directed-edge expansion of the restricted prime-coordinate form. -/
theorem primeForm_eq_edge_expansion {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    primeForm D coeff i =
      ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorG u * edgeMu s * primeInner D coeff i (leftRequired u s) *
          primeInner D coeff i (rightRequired u s) := by
  classical
  calc
    primeForm D coeff i = ∑ d ∈ D, ∑ e ∈ D,
        ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
          vectorG u * edgeMu s *
            (primeTruncate i coeff d * primeIncidence (leftRequired u s) d) *
            (primeTruncate i coeff e * primeIncidence (rightRequired u s) e) := by
      unfold primeForm
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      simpa only [primeTruncate] using
        prime_summand_eq_edge_expansion d e (coeff d) (coeff e) i
          (hpos d hd) (hpos e he) (hbound d hd) (hsq d hd) (hsq e he)
    _ = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        vectorG u * edgeMu s *
          (∑ d ∈ D, primeTruncate i coeff d * primeIncidence (leftRequired u s) d) *
          (∑ e ∈ D, primeTruncate i coeff e * primeIncidence (rightRequired u s) e) :=
      bilinear_rearrange D (boxTuples k R) (edgeBox k R)
        (fun u s => vectorG u * edgeMu s)
        (fun u s d => primeTruncate i coeff d * primeIncidence (leftRequired u s) d)
        (fun u s e => primeTruncate i coeff e * primeIncidence (rightRequired u s) e)
    _ = _ := rfl

/-- One directed-edge prime term in division-free Selberg transforms. -/
noncomputable def primeEdgeTerm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (u : Fin k → ℕ) (s : Edge k → ℕ) : ℝ :=
  vectorG u * edgeMu s * primeInner D coeff i (leftRequired u s) *
    primeInner D coeff i (rightRequired u s)

/-- The signed sum over nontrivial edge vectors. -/
noncomputable def primeEdgeTail {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) : ℝ := by
  classical
  exact ∑ u ∈ boxTuples k R, ∑ s ∈ (edgeBox k R).erase trivialEdges,
    primeEdgeTerm D coeff i u s

/-- The trivial edge term is the ideal prime diagonal term. -/
theorem primeEdgeTerm_trivial {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) :
    primeEdgeTerm D coeff i u trivialEdges = vectorG u * (primeInner D coeff i u) ^ 2 := by
  unfold primeEdgeTerm
  rw [(required_trivial u).1, (required_trivial u).2, edgeMu_trivial]
  ring

/-- Exact ideal prime form plus the signed nontrivial collision tail. -/
theorem primeForm_eq_ideal_add_tail {k R : ℕ} (hR : 1 ≤ R)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    primeForm D coeff i = idealPrimeForm D coeff i + primeEdgeTail (R := R) D coeff i := by
  classical
  calc
    primeForm D coeff i = ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
        primeEdgeTerm D coeff i u s := primeForm_eq_edge_expansion D coeff i hpos hbound hsq
    _ = ∑ u ∈ boxTuples k R, (primeEdgeTerm D coeff i u trivialEdges +
        ∑ s ∈ (edgeBox k R).erase trivialEdges, primeEdgeTerm D coeff i u s) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact (Finset.add_sum_erase (edgeBox k R) (primeEdgeTerm D coeff i u)
        (trivialEdges_mem_box hR)).symm
    _ = (∑ u ∈ boxTuples k R, vectorG u * (primeInner D coeff i u) ^ 2) +
        primeEdgeTail (R := R) D coeff i := by
      rw [Finset.sum_add_distrib]
      simp_rw [primeEdgeTerm_trivial]
      rfl
    _ = _ := by rw [idealPrimeForm_eq_diagonal D coeff i hpos hbound hsq]; simp_rw [primeInner_eq_sum]

/-- The original collision form is minus the directed-edge tail. -/
theorem primeCollisionForm_eq_neg_tail {k R : ℕ} (hR : 1 ≤ R)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    primeCollisionForm D coeff i = -primeEdgeTail (R := R) D coeff i := by
  have h₁ := primeForm_eq_ideal_add_tail hR D coeff i hpos hbound hsq
  have h₂ := idealPrimeForm_eq_primeForm_add_collision D coeff i
  linarith

#print axioms prime_incidence_edge_factor
#print axioms primeInner_eq_sum
#print axioms primeInner_eq_zero_of_coord_ne_one
#print axioms prime_summand_eq_edge_expansion
#print axioms primeForm_eq_edge_expansion
#print axioms primeForm_eq_ideal_add_tail
#print axioms primeCollisionForm_eq_neg_tail

end Maynard.PrimeCollisionExpansion
