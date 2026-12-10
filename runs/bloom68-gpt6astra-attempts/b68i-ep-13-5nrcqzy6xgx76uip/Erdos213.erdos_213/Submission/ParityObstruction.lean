import Submission.PrimeObstruction

/-!
# The prime-two obstruction for planar integral distances

Four planar points cannot have all six distances odd integers. The doubled
anchored `3 × 3` Gram determinant is zero over the integers, because the points
lie in the real plane. Modulo `8`, odd squares are `1`, so that matrix has
diagonal entries `2`, off-diagonal entries `1`, and determinant `4`: a contradiction.

The sharp parity bound is **three**, not two: a unit equilateral triangle has
all distances odd. Combined with `Erdos213Prime`, an avoided prime `p` gives the
bound `max 3 p`. Thus every prime below the cardinality divides some distance
when the cardinality is at least four. These are necessary conditions only;
they do not settle the original Erdős problem.
-/

namespace Erdos213Parity

open EuclideanGeometry Erdos213Finite Erdos213Prime

/-- Every odd integer has square `1` modulo `8`. The finite computation uses
kernel reduction, not an external decision procedure. -/
theorem odd_sq_zmod_eight {z : ℤ} (hz : Odd z) : (z : ZMod 8) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := hz
  have h : ∀ k : ZMod 8, (2 * k + 1) ^ 2 = 1 := by decide
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h (k : ZMod 8)

/-- Three vectors in the real plane have zero doubled Gram determinant;
integer distances transfer this equality to the integers without division. -/
theorem gram_det_eq_zero {ι : Type*} (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) (o : ι) (a : Fin 3 → ι) :
    Matrix.det (Matrix.of fun i j : Fin 3 => gramNumerator d o (a i) (a j)) = 0 := by
  rw [Matrix.det_fin_three]
  apply Int.cast_injective (α := ℝ)
  simp only [Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_zero, gramNumerator_cast P d hd]
  ring

/-- The `Fin 4` parity obstruction, using the anchored determinant modulo `8`. -/
theorem not_all_odd_fin_four (P : Fin 4 → ℝ²) (d : Fin 4 → Fin 4 → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) :
    ¬ (∀ i j, i ≠ j → Odd (d i j)) := by
  intro hodd
  have hdiag (i : Fin 4) : d i i = 0 := by
    apply Int.cast_injective (α := ℝ)
    simpa using hd i i
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j => gramNumerator d 0 i.succ j.succ
  have hG (i j : Fin 3) : (G i j : ZMod 8) = if i = j then 2 else 1 := by
    have hi := odd_sq_zmod_eight (hodd i.succ 0 (Fin.succ_ne_zero i))
    have hj := odd_sq_zmod_eight (hodd j.succ 0 (Fin.succ_ne_zero j))
    simp only [G, Matrix.of_apply, gramNumerator, Int.cast_sub, Int.cast_add, Int.cast_pow]
    rw [hi, hj]
    by_cases hij : i = j
    · subst j
      simp [hdiag, one_add_one_eq_two]
    · rw [odd_sq_zmod_eight (hodd i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))]
      simp [hij]
  have hdet : G.det = 0 := gram_det_eq_zero P d hd 0 Fin.succ
  have hmod : (G.det : ZMod 8) = 4 := by
    simp only [Matrix.det_fin_three, Int.cast_sub, Int.cast_add, Int.cast_mul, hG]
    decide
  rw [hdet] at hmod
  exact (by decide : (0 : ZMod 8) ≠ 4) hmod

/-- Among four indexed planar points with integer distances there is an even edge. -/
theorem exists_even_distance_fin_four (P : Fin 4 → ℝ²) (d : Fin 4 → Fin 4 → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j)) :
    ∃ i j, i ≠ j ∧ Even (d i j) := by
  by_contra hn
  apply not_all_odd_fin_four P d hd
  intro i j hij
  exact Int.not_even_iff_odd.mp (fun he => hn ⟨i, j, hij, he⟩)

/-- **Sharp parity bound.** An indexed family of planar points whose distances
between distinct indices are odd integers has at most three indices. -/
theorem card_le_three_of_odd_distances {ι : Type*} [Fintype ι]
    (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j))
    (hodd : ∀ i j, i ≠ j → Odd (d i j)) : Fintype.card ι ≤ 3 := by
  classical
  by_contra hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := ι)
    (by simp only [Fintype.card_fin]; omega)
  exact not_all_odd_fin_four (fun i => P (e i)) (fun i j => d (e i) (e j))
    (fun i j => hd (e i) (e j))
    (fun i j hij => hodd (e i) (e j) (fun h => hij (e.injective h)))

/-- Set-based parity bound, with parity attached to the actual integer distances. -/
theorem ncard_le_three_of_odd_distances (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (hodd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ d : ℤ, (d : ℝ) = dist x y → Odd d) : S.ncard ≤ 3 := by
  classical
  let := hfin.fintype
  have hex (i j : S) : ∃ d : ℤ, (d : ℝ) = dist i.val j.val := by
    by_cases hij : i = j
    · exact ⟨0, by simp [hij]⟩
    · exact hdist i.property j.property (fun h => hij (Subtype.ext h))
  choose d hd using hex
  have hh := card_le_three_of_odd_distances (fun i : S => i.val) d hd
    (fun i j hij => hodd i.val i.property j.val j.property
      (fun h => hij (Subtype.ext h)) (d i j) (hd i j))
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh

/-- Every finite integral-distance planar set of more than three points has
an even distance between distinct points. No incidence hypotheses are needed. -/
theorem exists_even_distance (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (hlarge : 3 < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ d : ℤ, (d : ℝ) = dist x y ∧ Even d := by
  classical
  by_contra hn
  apply (not_le_of_gt hlarge)
  apply ncard_le_three_of_odd_distances S hfin hdist
  intro x hx y hy hxy d hd
  exact Int.not_even_iff_odd.mp (fun he => hn ⟨x, hx, y, hy, hxy, d, hd, he⟩)

/-- **Absent-prime bound including two.** The exceptional parity bound is three. -/
theorem card_le_max_three_prime_of_integral_distances {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j))
    (hunit : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ d i j) :
    Fintype.card ι ≤ max 3 p := by
  by_cases hp : p = 2
  · subst p
    refine (card_le_three_of_odd_distances P d hd ?_).trans (le_max_left _ _)
    intro i j hij
    exact Int.not_even_iff_odd.mp (fun he => hunit i j hij he.two_dvd)
  · exact (Erdos213Prime.card_le_prime_of_integral_distances hp P d hd hunit).trans
      (le_max_right _ _)

/-- Indexed all-prime divisibility. The four-point hypothesis cannot be omitted at `p = 2`. -/
theorem exists_distance_dvd_prime_of_card {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] (P : ι → ℝ²) (d : ι → ι → ℤ)
    (hd : ∀ i j, (d i j : ℝ) = dist (P i) (P j))
    (hlarge : p < Fintype.card ι) (hfour : 4 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧ (p : ℤ) ∣ d i j := by
  classical
  by_contra hn
  have hle := card_le_max_three_prime_of_integral_distances P d hd
    (fun i j hij hdiv => hn ⟨i, j, hij, hdiv⟩)
  omega

/-- Set-based absent-prime bound, valid for every prime, including two. -/
theorem ncard_le_max_three_prime {p : ℕ} [Fact p.Prime]
    (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (havoid : AvoidsPrime p S) : S.ncard ≤ max 3 p := by
  by_cases hp : p = 2
  · subst p
    refine (ncard_le_three_of_odd_distances S hfin hdist ?_).trans (le_max_left _ _)
    intro x hx y hy hxy d hd
    exact Int.not_even_iff_odd.mp (fun he => havoid x hx y hy hxy d hd he.two_dvd)
  · exact (Erdos213Prime.ncard_le_prime hp S hfin hdist havoid).trans (le_max_right _ _)

/-- Every prime below the cardinality divides a distance, provided there are
at least four points. In particular this includes `p = 2`, but not `n = 3`. -/
theorem exists_distance_dvd_prime {p : ℕ} [Fact p.Prime]
    (S : Set ℝ²) (hfin : S.Finite)
    (hdist : S.Pairwise fun x y => dist x y ∈ Set.range Int.cast)
    (hlarge : p < S.ncard) (hfour : 4 ≤ S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d := by
  classical
  by_contra hn
  have hle := ncard_le_max_three_prime S hfin hdist
    (fun x hx y hy hxy d hd hdiv => hn ⟨x, hx, y, hy, hxy, d, hd, hdiv⟩)
  omega

/-- The corrected all-prime bound for a good configuration avoiding a prime
on the same witness, using the unchanged predicate from `PrimeObstruction`. -/
theorem goodConfigAvoidingPrime_card_le {n p : ℕ} [Fact p.Prime]
    (h : GoodConfigAvoidingPrime n p) : n ≤ max 3 p := by
  obtain ⟨S, hfin, hcard, _, _, hdist, havoid⟩ := h
  rw [← hcard]
  exact ncard_le_max_three_prime S hfin hdist havoid

/-- A single good witness has distance divisors for **all** primes below `n`,
including two when `n ≥ 4`. This is only a necessary condition for `GoodConfig`. -/
theorem goodConfig_with_prime_divisors {n : ℕ} (h : GoodConfig n) (hfour : 4 ≤ n) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧
      ∀ p : ℕ, p.Prime → p < n →
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
          ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  refine ⟨S, hfin, hcard, htri, hcircle, hdist, ?_⟩
  intro p hp hlarge
  let : Fact p.Prime := ⟨hp⟩
  exact exists_distance_dvd_prime S hfin hdist (by simpa only [hcard] using hlarge)
    (by simpa only [hcard] using hfour)

end Erdos213Parity
