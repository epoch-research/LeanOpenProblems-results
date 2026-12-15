import Submission.Erdos3.Equivalence

/-!
# Uniform harmonic bounds and dyadic extremal densities

These are conditional equivalences; they do not establish `Target`.
-/

open scoped BigOperators

namespace Erdos3Reduction

/-- A summable dyadic density series bounds the harmonic mass of every finite
    progression-free set, uniformly by the sum of that series. -/
theorem harmonic_mass_le_extremal_density_tsum (k : ℕ)
    (hs : Summable (Harmonic.extremalDensity k))
    (F : Finset ℕ) (hfree : ¬ standardAP (F : Set ℕ) k) :
    ∑ n ∈ F, 1 / (n : ℝ) ≤ ∑' j, Harmonic.extremalDensity k j := by
  classical
  let N : ℕ := F.sup id + 1
  have hprefix : Harmonic.dyadicPrefix (F : Set ℕ) N = F.erase 0 := by
    ext n
    simp only [Harmonic.dyadicPrefix, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hn1, _⟩, hnF⟩
      exact ⟨by omega, hnF⟩
    · rintro ⟨hn0, hnF⟩
      refine ⟨⟨by omega, ?_⟩, hnF⟩
      have hnle : n ≤ F.sup id := Finset.le_sup (s := F) (f := id) hnF
      have hnN : n < N := by dsimp [N]; omega
      exact hnN.trans Nat.lt_two_pow_self
  -- The dyadic shells start at 1, and the term at 0 contributes zero.
  have herase : (∑ n ∈ F.erase 0, 1 / (n : ℝ)) = ∑ n ∈ F, 1 / (n : ℝ) := by
    apply Finset.sum_subset (Finset.erase_subset 0 F)
    intro n hnF hnnot
    have hn0 : n = 0 := by simpa [Finset.mem_erase, hnF] using hnnot
    simp [hn0]
  have hdensity (j : ℕ) :
      (∑ n ∈ Harmonic.shell (F : Set ℕ) j, 1 / (n : ℝ)) ≤
        Harmonic.extremalDensity k j := by
    apply (Harmonic.shell_harmonic_bound (F : Set ℕ) j).trans
    unfold Harmonic.extremalDensity
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Harmonic.shell_card_le_extremal (F : Set ℕ) k j hfree
  have hnonneg (j : ℕ) : 0 ≤ Harmonic.extremalDensity k j := by
    unfold Harmonic.extremalDensity
    positivity
  calc
    ∑ n ∈ F, 1 / (n : ℝ) =
        ∑ n ∈ Harmonic.dyadicPrefix (F : Set ℕ) N, 1 / (n : ℝ) := by
      rw [hprefix, herase]
    _ = ∑ j ∈ Finset.range N,
        ∑ n ∈ Harmonic.shell (F : Set ℕ) j, 1 / (n : ℝ) :=
      (Harmonic.dyadic_partition (F : Set ℕ) N).symm
    _ ≤ ∑ j ∈ Finset.range N, Harmonic.extremalDensity k j := by
      exact Finset.sum_le_sum (fun j _ => hdensity j)
    _ ≤ ∑' j, Harmonic.extremalDensity k j :=
      hs.sum_le_tsum (Finset.range N) (by intro j _; exact hnonneg j)

/-- For every fixed length at least three, summability of the dyadic extremal
    density series is exactly a uniform harmonic bound on finite free sets. -/
theorem extremal_density_iff_uniform_harmonic_bound (k : ℕ) (hk : 3 ≤ k) :
    Summable (Harmonic.extremalDensity k) ↔
      ∃ C : ℝ, ∀ F : Finset ℕ, ¬ standardAP (F : Set ℕ) k →
        ∑ n ∈ F, 1 / (n : ℝ) ≤ C := by
  constructor
  · intro hs
    exact ⟨∑' j, Harmonic.extremalDensity k j,
      fun F hfree => harmonic_mass_le_extremal_density_tsum k hs F hfree⟩
  · rintro ⟨C, hC⟩
    apply (extremal_density_iff_free_summable k hk).2
    intro A hfree
    classical
    have hind : Summable (A.indicator (fun n : ℕ => 1 / (n : ℝ))) := by
      apply summable_of_sum_le (c := C)
      · intro n
        apply Set.indicator_nonneg
        intro x hx
        positivity
      · intro s
        let F := s.filter (fun n => n ∈ A)
        have hF : (F : Set ℕ) ⊆ A := by
          intro n hn
          exact (Finset.mem_filter.mp hn).2
        have hFF : ¬ standardAP (F : Set ℕ) k := by
          rintro ⟨a, d, hd, hm⟩
          exact hfree ⟨a, d, hd, fun i hi => hF (hm i hi)⟩
        calc
          _ = ∑ n ∈ F, 1 / (n : ℝ) := by
            simp [F, Set.indicator, Finset.sum_filter]
          _ ≤ C := hC F hFF
    exact (summable_subtype_iff_indicator (s := A)
      (f := fun n : ℕ => 1 / (n : ℝ))).mpr hind

/-- A uniform bound for a longer progression length also bounds sets avoiding
    any shorter length, since a longer progression contains a shorter one. -/
theorem uniform_harmonic_bound_of_le {k l : ℕ} (hkl : k ≤ l)
    (h : ∃ C : ℝ, ∀ F : Finset ℕ, ¬ standardAP (F : Set ℕ) l →
      ∑ n ∈ F, 1 / (n : ℝ) ≤ C) :
    ∃ C : ℝ, ∀ F : Finset ℕ, ¬ standardAP (F : Set ℕ) k →
      ∑ n ∈ F, 1 / (n : ℝ) ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro F hfree
  apply hC F
  rintro ⟨a, d, hd, hmem⟩
  exact hfree ⟨a, d, hd, fun i hi => hmem i (hi.trans_le hkl)⟩

/-- The exact Erdős 3 proposition is equivalent to uniform finite harmonic
    bounds for every progression length at least three. -/
theorem target_iff_uniform_harmonic_bounds :
    Target ↔ ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ F : Finset ℕ,
      ¬ standardAP (F : Set ℕ) k → ∑ n ∈ F, 1 / (n : ℝ) ≤ C := by
  constructor
  · intro ht k hk
    exact (extremal_density_iff_uniform_harmonic_bound k hk).mp
      ((target_iff_extremal_density.mp ht) k hk)
  · intro h
    apply target_iff_extremal_density.mpr
    intro k hk
    exact (extremal_density_iff_uniform_harmonic_bound k hk).mpr (h k hk)

/-- It is enough, and also necessary, to have the finite uniform bounds at
    every prime length at least three. -/
theorem target_iff_prime_uniform_harmonic_bounds :
    Target ↔ ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ C : ℝ, ∀ F : Finset ℕ,
      ¬ standardAP (F : Set ℕ) p → ∑ n ∈ F, 1 / (n : ℝ) ≤ C := by
  constructor
  · intro ht p _ hp3
    exact (target_iff_uniform_harmonic_bounds.mp ht) p hp3
  · intro h
    apply target_iff_uniform_harmonic_bounds.mpr
    intro k hk
    obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
    exact uniform_harmonic_bound_of_le hkp (h p hp (hk.trans hkp))

/-- Even a cofinal sequence of prime lengths with such uniform bounds is
    equivalent to the target. -/
theorem target_iff_cofinally_prime_uniform_harmonic_bounds :
    Target ↔ ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ 3 ≤ p ∧
      ∃ C : ℝ, ∀ F : Finset ℕ, ¬ standardAP (F : Set ℕ) p →
        ∑ n ∈ F, 1 / (n : ℝ) ≤ C := by
  constructor
  · intro ht
    apply Filter.frequently_atTop.mpr
    intro b
    obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (max b 3)
    have hp3 : 3 ≤ p := (le_max_right b 3).trans hbp
    have hb : b ≤ p := (le_max_left b 3).trans hbp
    exact ⟨p, hb, hp, hp3, (target_iff_prime_uniform_harmonic_bounds.mp ht) p hp hp3⟩
  · intro h
    apply target_iff_uniform_harmonic_bounds.mpr
    intro k _
    obtain ⟨p, hkp, _hp, _hp3, hbound⟩ := Filter.frequently_atTop.mp h k
    exact uniform_harmonic_bound_of_le hkp hbound

end Erdos3Reduction
