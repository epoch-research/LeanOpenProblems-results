import Submission.PairRoots

/-!
# Periodic root counts and remainders

An initial interval has at most one-count discrepancy per residue class.
For the polynomial `q(kq+1)`, this bounds the sieve remainder by the CRT
root count for every squarefree modulus.
-/

noncomputable section
open scoped BigOperators
open Finset Nat ArithmeticFunction
open Erdos821.PairRoots
namespace Erdos821.PeriodicRoot

/-- Count of one residue class in a half-open initial interval. -/
theorem card_mod_class (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Finset.range N).filter (fun q => q % d = r)).card =
      N / d + if r < N % d then 1 else 0 := by
  have hfilters : (Finset.range N).filter (fun q => q % d = r) =
      (Finset.range N).filter (fun q => q ≡ r [MOD d]) := by
    ext q
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr]
  rw [hfilters, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd,
    Nat.mod_eq_of_lt hr]

/-- A finite periodic set consists of complete periods plus a partial period.
This version gives robust lower and upper bounds in natural numbers. -/
theorem periodic_count_bounds (P : ℕ → Prop) [DecidablePred P]
    (N d : ℕ) (hd : 0 < d) (hP : ∀ q, P (q % d) ↔ P q) :
    let R := ((Finset.range d).filter P).card
    R * (N / d) ≤ ((Finset.range N).filter P).card ∧
      ((Finset.range N).filter P).card ≤ R * (N / d + 1) := by
  let S := (Finset.range d).filter P
  let A := (Finset.range N).filter P
  have hs : ∀ q : ℕ, q % d ∈ S ↔ P q := by
    intro q
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hd, true_and, hP]
  have hA : A.card = ∑ r ∈ S, ((Finset.range N).filter (fun q => q % d = r)).card := by
    have h := Finset.sum_fiberwise_eq_sum_filter (Finset.range N) S
      (fun q => q % d) (fun _ => (1 : ℕ))
    simp only [← Finset.card_eq_sum_ones] at h
    have heq : ((Finset.range N).filter (fun q => q % d ∈ S)) = A := by
      ext q
      simp only [A, Finset.mem_filter, hs]
    rw [heq] at h
    exact h.symm
  have hclasses : ∀ r ∈ S, N / d ≤ ((Finset.range N).filter (fun q => q % d = r)).card ∧
      ((Finset.range N).filter (fun q => q % d = r)).card ≤ N / d + 1 := by
    intro r hr
    have hr' : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    rw [card_mod_class N d r hd hr']
    split_ifs <;> omega
  constructor
  · rw [hA]
    calc
      S.card * (N / d) = ∑ _r ∈ S, N / d := by simp
      _ ≤ ∑ r ∈ S, ((Finset.range N).filter (fun q => q % d = r)).card :=
        Finset.sum_le_sum fun r hr => (hclasses r hr).1
  · rw [hA]
    calc
      (∑ r ∈ S, ((Finset.range N).filter (fun q => q % d = r)).card) ≤
          ∑ _r ∈ S, (N / d + 1) :=
        Finset.sum_le_sum fun r hr => (hclasses r hr).2
      _ = S.card * (N / d + 1) := by simp

/-- Real discrepancy of a periodic count from its local density. -/
theorem periodic_count_discrepancy (P : ℕ → Prop) [DecidablePred P]
    (N d : ℕ) (hd : 0 < d) (hP : ∀ q, P (q % d) ↔ P q) :
    |(((Finset.range N).filter P).card : ℝ) -
      (((Finset.range d).filter P).card : ℝ) * (N : ℝ) / d| ≤
      (((Finset.range d).filter P).card : ℝ) := by
  let R : ℝ := (((Finset.range d).filter P).card : ℝ)
  let A : ℝ := (((Finset.range N).filter P).card : ℝ)
  let Q : ℝ := (N / d : ℕ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbounds := periodic_count_bounds P N d hd hP
  have hlow : R * Q ≤ A := by
    dsimp [R, Q, A]
    exact_mod_cast hbounds.1
  have hhigh : A ≤ R * (Q + 1) := by
    dsimp [R, Q, A]
    exact_mod_cast hbounds.2
  have hQlow : Q ≤ (N : ℝ) / d := Nat.cast_div_le
  have hQhigh : (N : ℝ) / d < Q + 1 := by
    dsimp [Q]
    rw [← Nat.floor_div_eq_div (K := ℝ) N d]
    exact Nat.lt_floor_add_one _
  change |A - R * (N : ℝ) / d| ≤ R
  rw [abs_le]
  have h1 := mul_le_mul_of_nonneg_left hQlow hR
  have h2 := mul_le_mul_of_nonneg_left hQhigh.le hR
  have hrw : R * (N : ℝ) / d = R * ((N : ℝ) / d) := by ring
  rw [hrw]
  constructor <;> nlinarith

/-- Divisibility of the polynomial is periodic modulo `d`. -/
theorem pairPolynomial_periodic (k d q : ℕ) :
    d ∣ pairPolynomial k (q % d) ↔ d ∣ pairPolynomial k q := by
  rw [← root_natCast_iff, ← root_natCast_iff]
  have h : ((q % d : ℕ) : ZMod d) = (q : ZMod d) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ d).2
    exact Nat.mod_mod q d
  rw [h]

/-- The exact CRT density gives a remainder bounded by the root count. -/
theorem pair_root_remainder (k N d : ℕ) (hd : Squarefree d) :
    |(((Finset.range N).filter (fun q => d ∣ pairPolynomial k q)).card : ℝ) -
      (Erdos821.PairDensity.pairNu k d) * N| ≤ rho k d := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have h := periodic_count_discrepancy (fun q => d ∣ pairPolynomial k q) N d hdpos
    (pairPolynomial_periodic k d)
  change |(((Finset.range N).filter (fun q => d ∣ pairPolynomial k q)).card : ℝ) -
      rho k d * (N : ℝ) / d| ≤ rho k d at h
  rw [rho_eq_pairNu_mul k d hd] at h ⊢
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have heq : Erdos821.PairDensity.pairNu k d * (d : ℝ) * (N : ℝ) / d =
      Erdos821.PairDensity.pairNu k d * N := by field_simp
  rw [heq] at h
  exact h

#print axioms periodic_count_discrepancy
#print axioms pair_root_remainder
end Erdos821.PeriodicRoot
