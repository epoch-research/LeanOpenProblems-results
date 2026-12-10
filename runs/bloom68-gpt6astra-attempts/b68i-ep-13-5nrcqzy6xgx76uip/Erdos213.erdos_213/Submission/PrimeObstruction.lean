import Submission.FiniteCases

/-!
# An absent odd prime bounds planar integral-distance configurations

The main theorem `Erdos213Prime.card_le_prime_of_integral_distances` proves:
if an indexed family of planar points has integer distances, and an odd prime `p`
divides none of the distances between distinct indices, its cardinality is at most `p`.
No collinearity, circle, or coordinate-integrality assumptions are used.

## APIs

* `card_le_of_sq_dist`: the finite-field diagonal-quadratic-form bound.
* `card_le_of_gram_rank_le_two`: the exact residue-distance-table bound under the
  rank-at-most-two hypothesis on the doubled anchored Gram matrix.
* `card_le_prime_of_integral_distances`: the full transfer from actual planar geometry.
* `ncard_le_prime` and `exists_distance_dvd_prime`: the set-based bound and its contrapositive.
* `GoodConfigAvoidingPrime.card_le`: the bound for a good configuration whose **same
  witness** avoids `p`; `GoodConfigAvoidingPrime.goodConfig` forgets the extra condition.
* `goodConfig_prime_divisor`: a necessary-divisibility consequence of the unchanged
  `Erdos213Finite.GoodConfig` predicate.

## Denominator-free transfer

For integer distances, an origin `o`, and a base label `a`, put

`Gᵢⱼ = dᵢₒ² + dⱼₒ² - dᵢⱼ²`,
`Hᵢⱼ = 2 dₐₒ² Gᵢⱼ - Gᵢₐ Gⱼₐ`.

Over the reals, `Hᵢⱼ` is four times the product of the two signed cross products
with the base vector. Its rank-one identities therefore hold **in the integers**
and reduce modulo every prime. Also

`(Gᵢₐ - Gⱼₐ)² + Hᵢᵢ + Hⱼⱼ - 2 Hᵢⱼ = (2 dₐₒ dᵢⱼ)²`.

When `p` is absent, the factor `2 dₐₒ` is a unit modulo `p`. A nonzero diagonal
entry of `H` gives an explicit binary diagonal form; if all its diagonal entries
vanish, the residual is zero. A nonsquare-norm direction gives an injective
projection to `ZMod p`. No area or cleared-coordinate denominator is inverted.

This is a necessary arithmetic condition, not a bound independent of `p`, and
it does not settle the original Erdős problem. No original statement is changed.
-/

namespace Erdos213Prime

/-- A nondegenerate form `X² + qY²` over an odd prime field has a nonsquare value. -/
theorem exists_nonsquare_norm {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {q : ZMod p} (hq : q ≠ 0) :
    ∃ u v : ZMod p, ¬ IsSquare (u ^ 2 + q * v ^ 2) := by
  classical
  by_cases hs : IsSquare q
  · obtain ⟨t, ht⟩ := hs.exists_sq
    have ht0 : t ≠ 0 := by intro h; simp [h] at ht; exact hq ht
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by simpa only [ZMod.ringChar_zmod_n] using hp)
    obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p c
    refine ⟨u, v / t, ?_⟩
    have heq : u ^ 2 + q * (v / t) ^ 2 = c := by
      rw [ht]
      field_simp
      exact huv
    rwa [heq]
  · exact ⟨0, 1, by simpa using hs⟩

/-- The nonsquare-direction injection, with no geometric incidence assumptions. -/
theorem injective_projection {K : Type*} [Field K] {ι : Type*}
    (q u v : K) (hv : ¬ IsSquare (u ^ 2 + q * v ^ 2))
    (x y : ι → K) (d : ι → ι → K)
    (hd : ∀ i j, i ≠ j → d i j ≠ 0)
    (he : ∀ i j, (x i - x j) ^ 2 + q * (y i - y j) ^ 2 = (d i j) ^ 2) :
    Function.Injective (fun i => v * x i - u * y i) := by
  have hv0 : v ≠ 0 := by
    intro h
    apply hv
    simpa [h] using IsSquare.sq u
  intro i j hij
  by_contra hne
  have hxy : v * (x i - x j) = u * (y i - y j) := by linear_combination hij
  have hy : y i - y j ≠ 0 := by
    intro h
    have hx : x i - x j = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hv0
      simpa [h] using hxy
    have hh := he i j
    rw [hx, h] at hh
    have hd0 : d i j = 0 := by simpa using hh.symm
    exact hd i j hne hd0
  apply hv
  rw [isSquare_iff_exists_sq]
  refine ⟨v * d i j / (y i - y j), ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 hy)).2
  linear_combination v ^ 2 * he i j -
    (v * (x i - x j) + u * (y i - y j)) * hxy

/-- A finite set of points with nonzero square pair norms has at most `p` labels. -/
theorem card_le_of_sq_dist {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] (q : ZMod p) (x y : ι → ZMod p)
    (d : ι → ι → ZMod p)
    (hd : ∀ i j, i ≠ j → d i j ≠ 0)
    (he : ∀ i j, (x i - x j) ^ 2 + q * (y i - y j) ^ 2 = (d i j) ^ 2) :
    Fintype.card ι ≤ p := by
  classical
  by_cases hq : q = 0
  · have hx : Function.Injective x := by
      intro i j hij
      by_contra hne
      have hh := he i j
      rw [hij, sub_self, hq] at hh
      have hd0 : d i j = 0 := by simpa using hh.symm
      exact hd i j hne hd0
    simpa using Fintype.card_le_of_injective x hx
  · obtain ⟨u, v, hv⟩ := exists_nonsquare_norm hp hq
    simpa using Fintype.card_le_of_injective _ (injective_projection q u v hv x y d hd he)

/-- It suffices to have a rank-one residual of the squared-distance table. -/
theorem card_le_of_rank_one_residual {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] (x : ι → ZMod p) (H d : ι → ι → ZMod p)
    (hd : ∀ i j, i ≠ j → d i j ≠ 0)
    (hH : ∀ k i j, H k k * H i j = H i k * H j k)
    (he : ∀ i j, (x i - x j) ^ 2 + H i i + H j j - 2 * H i j = (d i j) ^ 2) :
    Fintype.card ι ≤ p := by
  classical
  by_cases hz : ∀ i, H i i = 0
  · have hzero (i j : ι) : H i j = 0 := by
      have hh := hH j i i
      rw [hz j, zero_mul] at hh
      exact (mul_self_eq_zero.mp hh.symm)
    apply card_le_of_sq_dist hp 0 x (fun _ => 0) d hd
    intro i j
    simpa [hzero] using he i j
  · push Not at hz
    obtain ⟨k, hk⟩ := hz
    apply card_le_of_sq_dist hp (H k k)⁻¹ x (fun i => H i k) d hd
    intro i j
    have hh : H i i + H j j - 2 * H i j = (H i k - H j k) ^ 2 / H k k := by
      apply (eq_div_iff hk).2
      linear_combination hH k i i + hH k j j - 2 * hH k i j
    calc
      _ = (x i - x j) ^ 2 + (H i i + H j j - 2 * H i j) := by
        rw [hh, div_eq_mul_inv]; ring
      _ = _ := by linear_combination he i j

/-- Twice the anchored Gram matrix, integral when the distances are integral. -/
def gramNumerator {R : Type*} [CommRing R] {ι : Type*} (d : ι → ι → R) (o i j : ι) : R :=
  d i o ^ 2 + d j o ^ 2 - d i j ^ 2

/-- An integral Schur residual; neither its definition nor its identities divide by an area. -/
def residual {R : Type*} [CommRing R] {ι : Type*} (d : ι → ι → R) (o a i j : ι) : R :=
  2 * d a o ^ 2 * gramNumerator d o i j -
    gramNumerator d o i a * gramNumerator d o j a

/-- The squared-distance identity for the integral residual, valid over any commutative ring. -/
theorem residual_dist {R : Type*} [CommRing R] {ι : Type*} (d : ι → ι → R)
    (hdiag : ∀ i, d i i = 0) (o a i j : ι) :
    (gramNumerator d o i a - gramNumerator d o j a) ^ 2 +
      residual d o a i i + residual d o a j j - 2 * residual d o a i j =
        (2 * d a o * d i j) ^ 2 := by
  simp only [residual, gramNumerator, hdiag, zero_pow (by decide : 2 ≠ 0), sub_zero]
  ring

/-- Diagonal-pivot minor identities for a symmetric matrix of rank at most two.
The pivot need not be invertible. -/
theorem schur_rank_one_of_rank_le_two {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (B : Matrix ι ι K) (hsym : ∀ i j, B i j = B j i) (hrank : B.rank ≤ 2)
    (a k i j : ι) :
    (B a a * B k k - B k a * B k a) * (B a a * B i j - B i a * B j a) =
      (B a a * B i k - B i a * B k a) * (B a a * B j k - B j a * B k a) := by
  classical
  have hdet : (B.submatrix ![a, k, i] ![a, k, j]).det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := (Matrix.rank_submatrix_le B ![a, k, i] ![a, k, j]).trans hrank
    rw [hfull] at hle
    norm_num at hle
  rw [Matrix.det_fin_three] at hdet
  dsimp [Matrix.submatrix, Matrix.vecHead, Matrix.vecTail] at hdet
  rw [hsym a k, hsym a j, hsym k j] at hdet
  linear_combination B a a * hdet

/-- Exact finite-field distance-table bound from the rank-two anchored Gram
hypothesis. Here the Gram matrix is doubled, so its entries need no division. -/
theorem card_le_of_gram_rank_le_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] (d : ι → ι → ZMod p)
    (hdiag : ∀ i, d i i = 0) (hsym : ∀ i j, d i j = d j i)
    (hunit : ∀ i j, i ≠ j → d i j ≠ 0) (o : ι)
    (hrank : Matrix.rank (gramNumerator d o) ≤ 2) : Fintype.card ι ≤ p := by
  classical
  by_cases hn : Fintype.card ι ≤ 1
  · exact hn.trans (Nat.Prime.one_lt (Fact.out : p.Prime)).le
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, hao⟩ := exists_ne o
  have htwo : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (by simpa only [ZMod.ringChar_zmod_n] using hp)
  have hsymG (i j : ι) : gramNumerator d o i j = gramNumerator d o j i := by
    simp only [gramNumerator, hsym i j]; ring
  have hdiagG : gramNumerator d o a a = 2 * d a o ^ 2 := by
    simp only [gramNumerator, hdiag, zero_pow (by decide : 2 ≠ 0)]; ring
  apply card_le_of_rank_one_residual hp
    (fun i => gramNumerator d o i a) (residual d o a) (fun i j => 2 * d a o * d i j)
  · intro i j hij
    exact mul_ne_zero (mul_ne_zero htwo (hunit a o hao)) (hunit i j hij)
  · intro k i j
    simpa only [residual, hdiagG] using
      schur_rank_one_of_rank_le_two (gramNumerator d o) hsymG hrank a k i j
  · exact residual_dist d hdiag o a

open EuclideanGeometry Erdos213Finite

/-- The doubled integral Gram matrix is the doubled real Euclidean Gram matrix. -/
theorem gramNumerator_cast {ι : Type*} (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) (o i j : ι) :
    ((gramNumerator d o i j : ℤ) : ℝ) =
      2 * ((P i 0 - P o 0) * (P j 0 - P o 0) +
        (P i 1 - P o 1) * (P j 1 - P o 1)) := by
  simp only [gramNumerator, Int.cast_sub, Int.cast_add, Int.cast_pow, hd, plane_dist_sq]
  ring

/-- Twice the oriented area with the chosen base. -/
def crossFrom {ι : Type*} (P : ι → ℝ²) (o a i : ι) : ℝ :=
  (P a 0 - P o 0) * (P i 1 - P o 1) - (P a 1 - P o 1) * (P i 0 - P o 0)

/-- Real factorization of the residual as a product of signed cross products. -/
theorem residual_cast {ι : Type*} (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) (o a i j : ι) :
    ((residual d o a i j : ℤ) : ℝ) = 4 * crossFrom P o a i * crossFrom P o a j := by
  simp only [residual, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    gramNumerator_cast P d hd, hd, plane_dist_sq, crossFrom]
  ring

/-- The residual has rank at most one, as an identity in integers. -/
theorem residual_rank_one {ι : Type*} (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) (o a k i j : ι) :
    residual d o a k k * residual d o a i j =
      residual d o a i k * residual d o a j k := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul, residual_cast P d hd]
  ring

/-- **Absent odd prime bound**, for arbitrary indexed integral-distance planar points.
No collinearity or circle hypotheses, nor any coordinate normalization, are required. -/
theorem card_le_prime_of_integral_distances {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j))
    (hunit : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ d i j) :
    Fintype.card ι ≤ p := by
  classical
  by_cases hn : Fintype.card ι ≤ 1
  · exact hn.trans (Nat.Prime.one_lt (Fact.out : p.Prime)).le
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, o, hao⟩ := exists_pair_ne ι
  have htwo : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (by simpa only [ZMod.ringChar_zmod_n] using hp)
  have hdmod (i j : ι) (hij : i ≠ j) : (d i j : ZMod p) ≠ 0 := by
    simpa only [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] using hunit i j hij
  have hdiag (i : ι) : d i i = 0 := by
    apply Int.cast_injective (α := ℝ)
    simpa using hd i i
  apply card_le_of_rank_one_residual hp
    (fun i => ((gramNumerator d o i a : ℤ) : ZMod p))
    (fun i j => ((residual d o a i j : ℤ) : ZMod p))
    (fun i j => (2 : ZMod p) * (d a o : ZMod p) * (d i j : ZMod p))
  · intro i j hij
    exact mul_ne_zero (mul_ne_zero htwo (hdmod a o hao)) (hdmod i j hij)
  · intro k i j
    simpa only [Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod p)) (residual_rank_one P d hd o a k i j)
  · intro i j
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod p)) (residual_dist d hdiag o a i j)

/-- No distance between distinct members of `S` is divisible by `p`.
Integrality is a separate hypothesis, so this predicate alone does not imply it. -/
def AvoidsPrime (p : ℕ) (S : Set ℝ²) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ d : ℤ, (d : ℝ) = dist x y → ¬ (p : ℤ) ∣ d

/-- Set-based form of the absent-prime bound. -/
theorem ncard_le_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (havoid : AvoidsPrime p S) :
    S.ncard ≤ p := by
  classical
  let := hfin.fintype
  have hex (i j : S) : ∃ d : ℤ, (d : ℝ) = dist i.val j.val := by
    by_cases hij : i = j
    · exact ⟨0, by simp [hij]⟩
    · exact hdist i.property j.property (fun h => hij (Subtype.ext h))
  choose d hd using hex
  have hunit (i j : S) (hij : i ≠ j) : ¬ (p : ℤ) ∣ d i j :=
    havoid i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) (d i j) (hd i j)
  have hh := card_le_prime_of_integral_distances hp (fun i : S => i.val) d hd hunit
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh

/-- Every odd prime smaller than the cardinality divides a pair distance. -/
theorem exists_distance_dvd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (hlarge : p < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d := by
  classical
  by_contra hn
  apply (not_le_of_gt hlarge)
  apply ncard_le_prime hp S hfin hdist
  intro x hx y hy hxy d hd hdiv
  exact hn ⟨x, hx, y, hy, hxy, d, hd, hdiv⟩

/-- `GoodConfig` with an absent prime for the **same** geometric witness.
The original predicate is existential, so avoidance must be attached to its witness,
not to an unrelated or rescaled integer certificate. -/
def GoodConfigAvoidingPrime (n p : ℕ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧ AvoidsPrime p S

/-- Forgetting avoidance recovers exactly the original configuration predicate. -/
theorem GoodConfigAvoidingPrime.goodConfig {n p : ℕ} (h : GoodConfigAvoidingPrime n p) :
    GoodConfig n := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist, _⟩ := h
  exact ⟨S, hfin, hcard, htri, hcircle, hdist⟩

/-- **Necessary arithmetic bound for a good configuration avoiding an odd prime.** -/
theorem GoodConfigAvoidingPrime.card_le {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : GoodConfigAvoidingPrime n p) : n ≤ p := by
  obtain ⟨S, hfin, hcard, _, _, hdist, havoid⟩ := h
  rw [← hcard]
  exact ncard_le_prime hp S hfin hdist havoid

/-- Direct necessary-divisibility consequence for the unchanged `GoodConfig` predicate.
The returned set is itself a good witness and contains the divisible distance. -/
theorem goodConfig_prime_divisor {n p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : GoodConfig n) (hlarge : p < n) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  exact ⟨S, hfin, hcard, htri, hcircle, hdist,
    exists_distance_dvd_prime hp S hfin hdist (by simpa only [hcard] using hlarge)⟩

end Erdos213Prime
