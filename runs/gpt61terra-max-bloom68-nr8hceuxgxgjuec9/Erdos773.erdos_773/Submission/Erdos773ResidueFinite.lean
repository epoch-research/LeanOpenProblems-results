import Submission.Erdos773Difference
import Mathlib

/-!
A finite kernel-checked core of the square-residue upper bound.  The analytic
prime number theorem estimates and asymptotic consequences are not formalized.
-/

namespace Erdos773ResidueFinite

open Erdos773Difference

def congruentPairs (S : Finset ℕ) (q : ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun p => p.1 % q = p.2 % q)

def positiveCongruentPairs (S : Finset ℕ) (q : ℕ) : Finset (ℕ × ℕ) :=
  (congruentPairs S q).filter (fun p => p.2 < p.1)

/-- The congruent ordered pairs consist of the diagonal and two orientations
    of the positive-difference pairs. -/
theorem congruentPairs_card (S : Finset ℕ) (q : ℕ) :
    (congruentPairs S q).card = S.card + 2 * (positiveCongruentPairs S q).card := by
  classical
  let Q := congruentPairs S q
  let P := positiveCongruentPairs S q
  let L := Q.filter (fun p => p.1 < p.2)
  let H := Q.filter (fun p => p.2 < p.1)
  let I := Q.filter (fun p => p.1 = p.2)
  have hH : H = P := by rfl
  have hLI : L.card = H.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a,b⟩
    simp [L, H, Q, congruentPairs, and_comm, and_left_comm, eq_comm]
  have hI : I.card = S.card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    · intro p hp r hr heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hr' := (Finset.mem_filter.mp hr).2
      exact Prod.ext heq (by omega)
    · intro a ha
      refine ⟨(a,a), ?_, rfl⟩
      simp [I, Q, congruentPairs, ha]
  have hpart1 := Finset.card_filter_add_card_filter_not (s := Q) (fun p => p.1 < p.2)
  have hpart2 := Finset.card_filter_add_card_filter_not
    (s := Q.filter (fun p => ¬p.1 < p.2)) (fun p => p.2 < p.1)
  have heqH : (Q.filter (fun p => ¬p.1 < p.2)).filter (fun p => p.2 < p.1) = H := by
    ext p
    simp only [Finset.mem_filter, H]
    constructor
    · rintro ⟨⟨hq, hn⟩, hlt⟩
      exact ⟨hq,hlt⟩
    · rintro ⟨hq,hlt⟩
      exact ⟨⟨hq, by omega⟩,hlt⟩
  have heqI : (Q.filter (fun p => ¬p.1 < p.2)).filter (fun p => ¬p.2 < p.1) = I := by
    ext p
    simp only [Finset.mem_filter, I]
    constructor
    · rintro ⟨⟨hq,h₁⟩,h₂⟩
      exact ⟨hq,by omega⟩
    · rintro ⟨hq,he⟩
      exact ⟨⟨hq,by omega⟩,by omega⟩
  rw [heqH, heqI] at hpart2
  change L.card + _ = Q.card at hpart1
  rw [hLI] at hpart1
  rw [hI] at hpart2
  rw [hH] at hpart1 hpart2
  change Q.card = S.card + 2 * P.card
  omega

/-- Positive congruent pairs are exactly positive pairs with a multiple
    of the modulus as their difference. -/
theorem positiveCongruentPairs_eq_filter (S : Finset ℕ) (q : ℕ) :
    positiveCongruentPairs S q =
      (positivePairs S).filter (fun p => q ∣ p.1-p.2) := by
  classical
  ext p
  simp only [positiveCongruentPairs, congruentPairs, positivePairs, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, he⟩, hlt⟩
    have hm : p.2 ≡ p.1 [MOD q] := he.symm
    exact ⟨⟨hp,hlt⟩, (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hm⟩
  · rintro ⟨⟨hp,hlt⟩,hd⟩
    have hm : p.2 ≡ p.1 [MOD q] := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mpr hd
    exact ⟨⟨hp,hm.symm⟩,hlt⟩

/-- A four-distinct-free set has at most twice as many positive congruent
    pairs as positive multiples of the modulus in its ambient interval. -/
theorem positiveCongruentPairs_bound (S : Finset ℕ) (X q : ℕ)
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ))
    (hbound : ∀ x ∈ S, x ≤ X) :
    ((positiveCongruentPairs S q).card : ℝ) ≤ 2 * ((X/q : ℕ) : ℝ) := by
  classical
  let U := Finset.Ioc 0 X
  let w : ℕ → ℝ := fun n => if q ∣ n then 1 else 0
  have hpos : ∀ n ∈ U, 0 < n := by
    intro n hn
    exact (Finset.mem_Ioc.mp hn).1
  have hnonneg : ∀ n ∈ U, 0 ≤ w n := by
    intro n hn
    dsimp [w]
    split_ifs <;> norm_num
  have hmaps : ∀ a ∈ S, ∀ b ∈ S, b < a → a-b ∈ U := by
    intro a ha b hb hlt
    have haX := hbound a ha
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hw := weighted_positive_difference_bound S U w h4 hpos hnonneg hmaps
  have hleft : (∑ p ∈ positivePairs S, w (p.1-p.2)) =
      ((positiveCongruentPairs S q).card : ℝ) := by
    dsimp [w]
    rw [Finset.sum_boole, ← positiveCongruentPairs_eq_filter]
  have hright : (∑ n ∈ U, w n) = ((X/q : ℕ) : ℝ) := by
    dsimp [w, U]
    rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  rw [hleft, hright] at hw
  exact hw

/-- Finite one-modulus inequality, for any four-distinct-free set of
    nonnegative integers.  `T` is any set of residues covering `S mod q`. -/
theorem fourFree_residue_bound (S T : Finset ℕ) (X q : ℕ)
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ))
    (hbound : ∀ x ∈ S, x ≤ X)
    (hres : ∀ x ∈ S, x % q ∈ T) :
    (S.card : ℝ)^2 ≤ (T.card : ℝ) *
      ((S.card : ℝ) + 4 * ((X/q : ℕ) : ℝ)) := by
  have hc := class_pair_count S T (fun x => x % q) hres
  change (S.card : ℝ)^2 ≤ (T.card : ℝ) * ((congruentPairs S q).card : ℝ) at hc
  have hp := positiveCongruentPairs_bound S X q h4 hbound
  have heq : ((congruentPairs S q).card : ℝ) = (S.card : ℝ) +
      2 * ((positiveCongruentPairs S q).card : ℝ) := by
    exact_mod_cast congruentPairs_card S q
  have hpairs : ((congruentPairs S q).card : ℝ) ≤
      (S.card : ℝ) + 4 * ((X/q : ℕ) : ℝ) := by
    rw [heq]
    linarith
  exact hc.trans (mul_le_mul_of_nonneg_left hpairs (by positivity))

/-- The finite set of all square residues modulo a positive modulus. -/
def squareResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).image (fun x => x^2 % q)

/-- Exact finite inequality for four-distinct-free sets of the first `N`
    squares.  The later asymptotic evaluation of `squareResidues` is not
    included here. -/
theorem square_fourFree_residue_bound (S : Finset ℕ) (N q : ℕ)
    (hq : 0 < q)
    (hS : S ⊆ (Finset.Icc 1 N).image (fun n : ℕ => n^2))
    (h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ)) :
    (S.card : ℝ)^2 ≤ ((squareResidues q).card : ℝ) *
      ((S.card : ℝ) + 4 * ((N^2/q : ℕ) : ℝ)) := by
  apply fourFree_residue_bound S (squareResidues q) (N^2) q h4
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hS hx)
    exact Nat.pow_le_pow_left (Finset.mem_Icc.mp ha).2 2
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hS hx)
    apply Finset.mem_image.mpr
    exact ⟨a%q, Finset.mem_range.mpr (Nat.mod_lt a hq), (Nat.pow_mod a 2 q).symm⟩

/-- The same finite inequality for the actual extremal four-free cardinality. -/
theorem square_max_fourFree_residue_bound (N q : ℕ) (hq : 0 < q) :
    let U := (Finset.Icc 1 N).image (fun n : ℕ => n^2)
    let M := Erdos773Diagonal.maxFourDistinctFreeCard U
    (M : ℝ)^2 ≤ ((squareResidues q).card : ℝ) *
      ((M : ℝ) + 4 * ((N^2/q : ℕ) : ℝ)) := by
  classical
  let U := (Finset.Icc 1 N).image (fun n : ℕ => n^2)
  let P := U.powerset.filter fun T : Finset ℕ =>
    Erdos773Diagonal.FourDistinctFree (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by
    dsimp [P, Erdos773Diagonal.FourDistinctFree]
    simp
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅, he⟩ Finset.card
  have hsub : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hSP).1
  have h4 : Erdos773Diagonal.FourDistinctFree (S : Set ℕ) := (Finset.mem_filter.mp hSP).2
  have hm : Erdos773Diagonal.maxFourDistinctFreeCard U = S.card := by
    change P.sup Finset.card = S.card
    exact hmax
  change ((Erdos773Diagonal.maxFourDistinctFreeCard U : ℕ) : ℝ)^2 ≤
    ((squareResidues q).card : ℝ) *
      ((Erdos773Diagonal.maxFourDistinctFreeCard U : ℕ) + 4 * ((N^2/q : ℕ) : ℝ))
  rw [hm]
  exact square_fourFree_residue_bound S N q hq hsub h4

/-- Solving the simple quadratic inequality used in the explicit bound. -/
theorem quadratic_bound (x r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : x^2 ≤ r*x + t^2) : x ≤ r+t := by
  by_contra hn
  have hlt : t < x-r := by linarith
  have hx : 0 ≤ x-r := by linarith
  have hs := mul_self_lt_mul_self ht hlt
  have hp := mul_nonneg hr hx
  nlinarith

/-- Explicit finite upper bound for the maximum four-distinct-free set of
    the first `N` squares, in terms of the number of square residues mod `q`. -/
theorem square_max_fourFree_sqrt_bound (N q : ℕ) (hq : 0 < q) :
    let U := (Finset.Icc 1 N).image (fun n : ℕ => n^2)
    let M := Erdos773Diagonal.maxFourDistinctFreeCard U
    (M : ℝ) ≤ ((squareResidues q).card : ℝ) +
      2 * (N : ℝ) * Real.sqrt (((squareResidues q).card : ℝ)/(q : ℝ)) := by
  let U := (Finset.Icc 1 N).image (fun n : ℕ => n^2)
  let M : ℝ := Erdos773Diagonal.maxFourDistinctFreeCard U
  let R : ℝ := (squareResidues q).card
  let s : ℝ := Real.sqrt (R/(q : ℝ))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd : ((N^2/q : ℕ) : ℝ) ≤ (N : ℝ)^2/(q : ℝ) := by
    have hd' := (Nat.cast_div_le (α := ℝ) (m := N^2) (n := q))
    push_cast at hd'
    exact hd'
  have h := square_max_fourFree_residue_bound N q hq
  change M^2 ≤ R * (M + 4 * ((N^2/q : ℕ) : ℝ)) at h
  have hp := mul_le_mul_of_nonneg_left hd hR
  have h2 : M^2 ≤ R*M + 4*R*((N : ℝ)^2/(q : ℝ)) := by nlinarith
  have hsquare : (2*(N : ℝ)*s)^2 = 4*R*((N : ℝ)^2/(q : ℝ)) := by
    dsimp [s]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R/(q : ℝ))]
    ring
  have hquad : M^2 ≤ R*M + (2*(N : ℝ)*s)^2 := by rw [hsquare]; exact h2
  have ht : 0 ≤ 2*(N : ℝ)*s := by positivity
  have result := quadratic_bound M R (2*(N : ℝ)*s) hR ht hquad
  exact result

/-- The bound also applies to the actual Sidon maximum in `Spec.lean`. -/
theorem square_maxSidon_sqrt_bound (N q : ℕ) (hq : 0 < q) :
    (Finset.maxSidonSubsetCard
      ((Finset.Icc 1 N).image (fun n : ℕ => n^2)) : ℝ) ≤
      ((squareResidues q).card : ℝ) +
      2 * (N : ℝ) * Real.sqrt (((squareResidues q).card : ℝ)/(q : ℝ)) := by
  have hmono := Erdos773Diagonal.maxSidon_le_maxFourDistinctFree
    ((Finset.Icc 1 N).image (fun n : ℕ => n^2))
  have hmonoR : (Finset.maxSidonSubsetCard
      ((Finset.Icc 1 N).image (fun n : ℕ => n^2)) : ℝ) ≤
      Erdos773Diagonal.maxFourDistinctFreeCard
        ((Finset.Icc 1 N).image (fun n : ℕ => n^2)) := by
    exact_mod_cast hmono
  exact hmonoR.trans (square_max_fourFree_sqrt_bound N q hq)

end Erdos773ResidueFinite
