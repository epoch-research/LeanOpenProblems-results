import Submission.FiniteFieldBound
import Submission.FiniteCriteria

/-!
# Prime divisors of distances in arbitrary real-plane configurations

The residual integral Gram matrix has rank at most one. Reducing it modulo an
odd prime that divides no distance produces a binary quadratic-form model over
that prime field, without assuming the original coordinates are rational or
integral. The finite-field projection bound then applies.

A separate Gram-determinant calculation modulo eight bounds all-odd-distance
configurations by three points. These are necessary arithmetic conditions, not
a uniform bound for the conjecture, since the distances have unrestricted size.
-/

open EuclideanGeometry

namespace Erdos213.PrimeReduction

variable {ι : Type*}

def gram {R : Type*} [CommRing R] (d : ι → ι → R) (o i j : ι) : R :=
  d o i ^ 2 + d o j ^ 2 - d i j ^ 2

def residual {R : Type*} [CommRing R] (d : ι → ι → R) (o a i j : ι) : R :=
  2 * d o a ^ 2 * gram d o i j - gram d o a i * gram d o a j

lemma gram_cast (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (o i j : ι) :
    ((gram d o i j : ℤ) : ℝ) = 2 *
      ((P i 0 - P o 0) * (P j 0 - P o 0) +
       (P i 1 - P o 1) * (P j 1 - P o 1)) := by
  simp only [gram, Int.cast_sub, Int.cast_add, Int.cast_pow]
  rw [← hd o i, ← hd o j, ← hd i j]
  simp only [Config.dist_sq]
  ring

lemma residual_cast (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (o a i j : ι) :
    ((residual d o a i j : ℤ) : ℝ) =
      4 * Config.area (P o) (P a) (P i) * Config.area (P o) (P a) (P j) := by
  simp only [residual, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [gram_cast P d hd, gram_cast P d hd, gram_cast P d hd, ← hd o a]
  simp only [Config.dist_sq, Config.area]
  ring

lemma residual_rank_one (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (o a b i j : ι) :
    residual d o a b i * residual d o a b j =
      residual d o a b b * residual d o a i j := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [residual_cast P d hd]
  ring

lemma residual_symm (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (o a i j : ι) :
    residual d o a i j = residual d o a j i := by
  apply Int.cast_injective (α := ℝ)
  rw [residual_cast P d hd, residual_cast P d hd]
  ring

lemma residual_dist {R : Type*} [CommRing R] (d : ι → ι → R)
    (hdiag : ∀ i, d i i = 0) (o a i j : ι) :
    (gram d o a i - gram d o a j) ^ 2 +
      (residual d o a i i + residual d o a j j - 2 * residual d o a i j) =
        (2 * d o a) ^ 2 * d i j ^ 2 := by
  simp only [residual, gram, hdiag]
  ring

/-- A rank-one residual Gram matrix gives a binary diagonal-form realization.
The coefficient of the second coordinate is allowed to vanish. -/
lemma field_model {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (d : ι → ι → F) (o a : ι) (ha : d o a ≠ 0)
    (hdiag : ∀ i, d i i = 0)
    (hrank : ∀ b i j, residual d o a b i * residual d o a b j =
      residual d o a b b * residual d o a i j) :
    ∃ (k : F) (x y : ι → F), ∀ i j,
      (x i - x j) ^ 2 + k * (y i - y j) ^ 2 = d i j ^ 2 := by
  classical
  let x : ι → F := fun i => gram d o a i / (2 * d o a)
  have hden : 2 * d o a ≠ 0 := mul_ne_zero h2 ha
  by_cases hzero : ∀ i, residual d o a i i = 0
  · have hvzero (i j : ι) : residual d o a i j = 0 := by
      have h := hrank i j j
      rw [hzero i, zero_mul] at h
      exact mul_self_eq_zero.mp h
    refine ⟨0, x, fun _ => 0, ?_⟩
    intro i j
    have h := residual_dist d hdiag o a i j
    simp only [hvzero, add_zero, mul_zero, sub_zero] at h
    dsimp [x]
    simp only [zero_mul, add_zero]
    rw [← sub_div, div_pow, h]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hden)
  · push Not at hzero
    obtain ⟨b, hb⟩ := hzero
    let y : ι → F := fun i => residual d o a b i / residual d o a b b
    have hfactor (i j : ι) : residual d o a i j =
        residual d o a b i * residual d o a b j / residual d o a b b := by
      apply (eq_div_iff hb).mpr
      exact (mul_comm _ _).trans (hrank b i j).symm
    have hvnorm (i j : ι) : residual d o a b b * (y i - y j) ^ 2 =
        residual d o a i i + residual d o a j j - 2 * residual d o a i j := by
      rw [hfactor i i, hfactor j j, hfactor i j]
      dsimp [y]
      field_simp
      ring
    refine ⟨residual d o a b b / (2 * d o a) ^ 2, x, y, ?_⟩
    intro i j
    calc
      (x i - x j) ^ 2 + residual d o a b b / (2 * d o a) ^ 2 *
          (y i - y j) ^ 2 =
          ((gram d o a i - gram d o a j) ^ 2 +
            residual d o a b b * (y i - y j) ^ 2) / (2 * d o a) ^ 2 := by
        dsimp [x]
        rw [← sub_div, div_pow]
        ring
      _ = ((gram d o a i - gram d o a j) ^ 2 +
          (residual d o a i i + residual d o a j j - 2 * residual d o a i j)) /
            (2 * d o a) ^ 2 := by rw [hvnorm]
      _ = d i j ^ 2 := by
        rw [residual_dist d hdiag o a i j]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hden)

/-- Every real-plane integral-distance configuration with no distance divisible
by an odd prime has cardinality at most that prime. No coordinate-integrality or
noncollinearity assumption is needed. -/
theorem real_card_le_prime {n : ℕ} (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (P : Fin n → ℝ²) (d : Fin n → Fin n → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ))
    (hndvd : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ d i j) : n ≤ p := by
  classical
  have hprime : p.Prime := Fact.out
  by_cases hn : n ≤ 1
  · have := hprime.two_le
    omega
  let o : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  have hoa : o ≠ a := by
    intro h
    have hval := congrArg Fin.val h
    simp [o, a] at hval
  let δ : Fin n → Fin n → ZMod p := fun i j => (d i j : ZMod p)
  have hne (i j : Fin n) (hij : i ≠ j) : δ i j ≠ 0 := by
    intro hz
    exact hndvd i j hij ((ZMod.intCast_zmod_eq_zero_iff_dvd (d i j) p).mp hz)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact hprime.ne_one h
    · exact hp h
  have hdiag (i : Fin n) : δ i i = 0 := by
    have hdi : d i i = 0 := by
      apply Int.cast_injective (α := ℝ)
      simpa using (hd i i).symm
    simp [δ, hdi]
  have hrank (b i j : Fin n) :
      residual δ o a b i * residual δ o a b j =
        residual δ o a b b * residual δ o a i j := by
    have h := congrArg (fun z : ℤ => (z : ZMod p))
      (residual_rank_one P d hd o a b i j)
    simpa [δ, residual, gram] using h
  obtain ⟨k, x, y, hmodel⟩ := field_model htwo δ o a (hne o a hoa) hdiag hrank
  exact FiniteFieldBound.indexed_card_le_prime p hp k x y δ hmodel hne

/-- Contrapositively, every odd prime smaller than the configuration size
must divide at least one of its integer distances. -/
theorem exists_distance_dvd {n : ℕ} (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (P : Fin n → ℝ²) (d : Fin n → Fin n → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (hn : p < n) :
    ∃ i j, i ≠ j ∧ (p : ℤ) ∣ d i j := by
  by_contra h
  push Not at h
  exact (not_le_of_gt hn) (real_card_le_prime p hp P d hd h)

/-- The prime obstruction in the same arbitrary-real-coordinate set language
as the conjecture. Neither general-position condition is required. -/
theorem set_exists_distance_dvd {S : Set ℝ²} (hfin : S.Finite)
    (hdist : S.Pairwise fun a b => dist a b ∈ Set.range Int.cast)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : p < S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z : ℤ, dist a b = (z : ℝ) ∧ (p : ℤ) ∣ z := by
  classical
  let : Fintype S := hfin.fintype
  let e := (Fintype.equivFin S).symm
  let P : Fin (Fintype.card S) → ℝ² := fun i => (e i).val
  have hex (i j : Fin (Fintype.card S)) : ∃ z : ℤ, dist (P i) (P j) = (z : ℝ) := by
    by_cases h : P i = P j
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨z, hz⟩ := hdist (e i).property (e j).property h
      exact ⟨z, hz.symm⟩
  choose d hd using hex
  have hcard : S.ncard = Fintype.card S := (Set.fintypeCard_eq_ncard (s := S)).symm
  obtain ⟨i, j, hij, hdiv⟩ := exists_distance_dvd p hp P d hd (hcard ▸ hn)
  refine ⟨P i, (e i).property, P j, (e j).property, ?_, d i j, hd i j, hdiv⟩
  intro h
  apply hij
  apply e.injective
  exact Subtype.ext h

lemma gram_det_zero (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ)) (o a b c : ι) :
    gram d o a a * gram d o b b * gram d o c c +
      2 * gram d o a b * gram d o b c * gram d o c a -
      gram d o a a * gram d o b c ^ 2 -
      gram d o b b * gram d o c a ^ 2 -
      gram d o c c * gram d o a b ^ 2 = 0 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [gram_cast P d hd]
  ring

lemma odd_square_mod_eight (z : ℤ) (hz : ¬ (2 : ℤ) ∣ z) :
    (z : ZMod 8) ^ 2 = 1 := by
  have hodd : z % 2 ≠ 0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hz
  have hrem : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
  rw [← ZMod.intCast_mod z 8]
  rcases hrem with h | h | h | h <;> norm_num [h] <;> decide

/-- Four real-plane points cannot have all six distances odd integers. -/
lemma four_not_all_odd (P : Fin 4 → ℝ²) (d : Fin 4 → Fin 4 → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ))
    (hodd : ∀ i j, i ≠ j → ¬ (2 : ℤ) ∣ d i j) : False := by
  have hdiag (i : Fin 4) : d i i = 0 := by
    apply Int.cast_injective (α := ℝ)
    simpa using (hd i i).symm
  have hsquare (i j : Fin 4) (hij : i ≠ j) : (d i j : ZMod 8) ^ 2 = 1 :=
    odd_square_mod_eight (d i j) (hodd i j hij)
  have hgdiag (i : Fin 4) (hi : 0 ≠ i) : ((gram d 0 i i : ℤ) : ZMod 8) = 2 := by
    simp [gram, hdiag, hsquare 0 i hi]
    ring
  have hgoff (i j : Fin 4) (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j) :
      ((gram d 0 i j : ℤ) : ZMod 8) = 1 := by
    simp [gram, hsquare 0 i hi, hsquare 0 j hj, hsquare i j hij]
  have h := congrArg (fun z : ℤ => (z : ZMod 8)) (gram_det_zero P d hd 0 1 2 3)
  push_cast at h
  rw [hgdiag 1 (by decide), hgdiag 2 (by decide), hgdiag 3 (by decide),
    hgoff 1 2 (by decide) (by decide) (by decide),
    hgoff 2 3 (by decide) (by decide) (by decide),
    hgoff 3 1 (by decide) (by decide) (by decide)] at h
  norm_num at h
  exact (by decide : (4 : ZMod 8) ≠ 0) h

/-- The dyadic companion to the odd-prime bound. -/
theorem card_le_three_of_odd {n : ℕ} (P : Fin n → ℝ²) (d : Fin n → Fin n → ℤ)
    (hd : ∀ i j, dist (P i) (P j) = (d i j : ℝ))
    (hodd : ∀ i j, i ≠ j → ¬ (2 : ℤ) ∣ d i j) : n ≤ 3 := by
  by_contra hn
  have hn4 : 4 ≤ n := by omega
  let e : Fin 4 → Fin n := Fin.castLE hn4
  apply four_not_all_odd (P ∘ e) (fun i j => d (e i) (e j)) (fun i j => hd (e i) (e j))
  intro i j hij
  apply hodd (e i) (e j)
  intro heq
  apply hij
  exact Fin.ext (congrArg (fun z : Fin n => z.val) heq)

end Erdos213.PrimeReduction
