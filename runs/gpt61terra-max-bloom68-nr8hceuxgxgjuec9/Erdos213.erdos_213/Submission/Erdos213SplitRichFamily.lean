import Submission.Erdos213PrimeRichFamily
import Submission.Erdos213GaussianSplit
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
Primitive, genuine general-position characteristic-one configurations can
have arbitrarily many Gaussian-split primes in a single distance.  This shows
that the split-prime degree theorem cannot be made uniform merely by making
the distance gcd equal to one.
-/

namespace Erdos213SplitRichFamily
open EuclideanGeometry Erdos213ParityResearch Erdos213GaussianSplit
open Erdos213PrimeRichFamily
open scoped EuclideanGeometry

/-- A parameter whose long horizontal edge has arbitrarily many prime
factors congruent to one modulo four, while all distances have gcd one. -/
theorem arbitrary_split_rich_parameters (N : ℕ) :
    ∃ t : ℕ, Odd t ∧ 4 < t ∧
      Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4) = 1 ∧
      N ≤ ((8*t).primeFactors.filter (fun p => p % 4 = 1)).card := by
  have hinf : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite := by
    simpa only [Nat.ModEq, Nat.reduceMod] using
      (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num))
  obtain ⟨s,hs,hscard⟩ := hinf.exists_subset_card_eq N
  have hsprime (p : ℕ) (hp : p ∈ s) : p.Prime := (hs hp).1
  have hsmod (p : ℕ) (hp : p ∈ s) : p % 4 = 1 := (hs hp).2
  have hsodd (p : ℕ) (hp : p ∈ s) : Odd p :=
    (hsprime p hp).odd_of_ne_two (by
      intro he
      subst p
      have hh := hsmod 2 hp
      norm_num at hh)
  let prod : ℕ := ∏ p ∈ s, p
  have hprodpos : 0 < prod := Finset.prod_pos (fun p hp => (hsprime p hp).pos)
  have hprododd : Odd prod := by
    apply Finset.prod_induction (fun p : ℕ => p) Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
    exact hsodd
  let t := 5*prod
  have htodd : Odd t := (by norm_num : Odd 5).mul hprododd
  have htlarge : 4 < t := by dsimp [t]; nlinarith
  have hfac : prod.primeFactors = s := Nat.primeFactors_prod hsprime
  have hsub : s ⊆ t.primeFactors := by
    dsimp [t]
    rw [Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) (ne_of_gt hprodpos),hfac]
    exact Finset.subset_union_right
  have hsub' : s ⊆ (8*t).primeFactors.filter (fun p => p % 4 = 1) := by
    intro p hp
    have hp' := hsub hp
    obtain ⟨hpp, hpdvd, htnz⟩ := Nat.mem_primeFactors.mp hp'
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hpdvd 8, ?_⟩, hsmod p hp⟩
    exact Nat.mul_ne_zero (by norm_num) htnz
  refine ⟨t,htodd,htlarge,primitive_distance_gcd t htodd,?_⟩
  have hh := Finset.card_le_card hsub'
  rwa [hscard] at hh

lemma family_integral (t : ℤ) (ht : 4 < t) :
    DistanceIntegral (Set.range (point (t : ℝ))) := by
  exact (family_configuration t ht).2.2.2.2

lemma intDist_points (t : ℤ) (ht : 4 < t) (i j : Fin 4) :
    intDist (point (t : ℝ) i) (point (t : ℝ) j) = lenInt t i j := by
  have htR : (4 : ℝ) < t := by exact_mod_cast ht
  apply Int.cast_injective (α := ℝ)
  rw [intDist_cast (family_integral t ht) ⟨i,rfl⟩ ⟨j,rfl⟩, point_dist _ htR, ← len_cast]

/-- The isosceles triangle in this family has Heron discriminant
`(48*t^2)^2`, so its common characteristic is one. -/
theorem family_characteristic_one (t : ℤ) (ht : 4 < t) :
    CharacteristicOne (Set.range (point (t : ℝ))) := by
  refine ⟨point (t : ℝ) 0, ⟨0,rfl⟩, point (t : ℝ) 1, ⟨1,rfl⟩,
    point (t : ℝ) 2, ⟨2,rfl⟩, 48*t^2, ?_, ?_⟩
  · have ht0 : t ≠ 0 := by omega
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht0)
  · simp only [intDist_points t ht]
    have h01 : lenInt t 0 1 = 8*t := by rfl
    have h02 : lenInt t 0 2 = 5*t := by rfl
    have h12 : lenInt t 1 2 = 5*t := by rfl
    rw [h01,h02,h12]
    simp only [heronSq]
    ring

/-- A genuine four-point Erdős-213 configuration, primitive and of common
characteristic one, can have arbitrarily many distinct Gaussian split primes
in its single edge from vertex 0 to vertex 1. -/
theorem arbitrary_split_rich_genuine_family (N : ℕ) :
    ∃ t : ℕ, Odd t ∧ 4 < t ∧
      Nat.gcd (Nat.gcd (Nat.gcd (8*t) (5*t)) (t^2+4)) ((t-4)*(t+1)) = 1 ∧
      N ≤ ((8*t).primeFactors.filter (fun p => p % 4 = 1)).card ∧
      dist (point ((t : ℤ) : ℝ) 0) (point ((t : ℤ) : ℝ) 1) = ((8*t : ℕ) : ℝ) ∧
      CharacteristicOne (Set.range (point ((t : ℤ) : ℝ))) ∧
      (let S := Set.range (point ((t : ℤ) : ℝ))
       S.Finite ∧ S.ncard = 4 ∧ NonTrilinear S ∧
         (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
         S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ))) := by
  obtain ⟨t,htodd,htlarge,hg,hn⟩ := arbitrary_split_rich_parameters N
  have htZ : (4 : ℤ) < t := by exact_mod_cast htlarge
  have htR : (4 : ℝ) < ((t : ℤ) : ℝ) := by exact_mod_cast htZ
  refine ⟨t,htodd,htlarge,full_distance_gcd_one t htodd,hn,?_,
    family_characteristic_one (t : ℤ) htZ, family_configuration (t : ℤ) htZ⟩
  rw [point_dist _ htR]
  norm_num [len]

#print axioms arbitrary_split_rich_parameters
#print axioms family_characteristic_one
#print axioms arbitrary_split_rich_genuine_family
end Erdos213SplitRichFamily
