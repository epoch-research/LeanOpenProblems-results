import Mathlib

/-!
# Separating an isolated component in an affine fiber

If the ideal of a point is a minimal prime over a system, the point can be
separated from every other root of the system, without a degree bound.
-/

namespace Erdos1083.Jets

/-- A single element separates a fixed minimal prime from the other ones. -/
theorem exists_minimalPrime_separator {R : Type*} [CommSemiring R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    ∃ u ∉ P, ∀ Q ∈ I.minimalPrimes, Q ≠ P → u ∈ Q := by
  classical
  let S : Set (Ideal R) := I.minimalPrimes \ {P}
  let _ : Fintype S := (I.finite_minimalPrimes_of_isNoetherianRing R).sdiff.fintype
  have he (Q : S) : ∃ u ∈ Q.val, u ∉ P := by
    apply SetLike.not_le_iff_exists.mp
    intro h
    have hm : Q.val ∈ I.minimalPrimes := Q.property.1
    exact Q.property.2 (le_antisymm h (hP.2 hm.1 h))
  choose f hmem hnmem using he
  have : P.IsPrime := hP.isPrime
  refine ⟨∏ Q : S, f Q, ?_, ?_⟩
  · intro h
    obtain ⟨Q,_,hq⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hnmem Q hq
  · intro Q hq hne
    let q : S := ⟨Q,hq,hne⟩
    exact Q.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ q)) (hmem q)

open MvPolynomial

/-- In an affine fiber, a point component admits a possibly very high degree
separator. No algebraic closedness is needed for this direction. -/
theorem exists_affine_separator_of_minimalPrime {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} {p : σ → k}
    (hp : vanishingIdeal k {p} ∈ I.minimalPrimes) :
    ∃ u : MvPolynomial σ k, eval p u ≠ 0 ∧
      ∀ x ∈ zeroLocus k I, x ≠ p → eval x u = 0 := by
  obtain ⟨u, hu, hsep⟩ := exists_minimalPrime_separator hp
  refine ⟨u, ?_, ?_⟩
  · simpa only [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hu
  · intro x hx hxp
    have hle : I ≤ vanishingIdeal k {x} := fun y hy ↦
      (mem_vanishingIdeal_singleton_iff x y).2 (hx y hy)
    obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le hle
    have hne : Q ≠ vanishingIdeal k {p} := by
      rintro rfl
      apply hxp
      ext i
      have hp0 : X i - C (p i) ∈ vanishingIdeal k {p} := by
        simp
      have hx0 := (mem_vanishingIdeal_singleton_iff x _).mp (hQx hp0)
      exact sub_eq_zero.mp (by simpa using hx0 : x i - p i = 0)
    simpa only [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hQx (hsep _ hQ hne)

/-- A finite list of elements of a radical ideal has a single positive
exponent which takes the list into the original ideal. -/
theorem exists_common_power_mem {R ι : Type*} [CommSemiring R] [Finite ι]
    (I : Ideal R) (x : ι → R) (hx : ∀ i, x i ∈ I.radical) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, x i ^ m ∈ I := by
  classical
  let _ := Fintype.ofFinite ι
  have he : ∀ i, ∃ e : ℕ, x i ^ e ∈ I := hx
  choose e he using he
  refine ⟨(∑ i, e i) + 1, Nat.succ_pos _, fun i ↦ I.pow_mem_of_pow_mem (he i) ?_⟩
  exact (Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_succ _)

/-- Clear powers without localizing: all elements of a finite list from a fixed
minimal prime land in the ideal after taking powers and clearing one factor
that does not belong to this prime. -/
theorem exists_cleared_powers_of_minimalPrime {R ι : Type*} [CommSemiring R] [Finite ι]
    [IsNoetherianRing R] {I P : Ideal R} (hP : P ∈ I.minimalPrimes)
    (x : ι → R) (hx : ∀ i, x i ∈ P) :
    ∃ (m : ℕ) (v : R), 0 < m ∧ v ∉ P ∧ ∀ i, v * x i ^ m ∈ I := by
  obtain ⟨u,hu,hs⟩ := exists_minimalPrime_separator hP
  have hu' (i : ι) : u * x i ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases h : Q = P
    · subst Q; exact P.mul_mem_left _ (hx i)
    · exact Q.mul_mem_right _ (hs _ hQ h)
  obtain ⟨m,hm,hm'⟩ := exists_common_power_mem I _ hu'
  refine ⟨m,u^m,hm,fun h ↦ hu (hP.isPrime.mem_of_pow_mem _ h),fun i ↦ ?_⟩
  simpa [mul_pow] using hm' i

/-- Uniform cleared coordinate powers at a point whose vanishing ideal is
minimal, without a split-fiber or algebraic closedness hypothesis. -/
theorem exists_cleared_coordinate_powers_of_minimalPrime {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} {p : σ → k}
    (hp : vanishingIdeal k {p} ∈ I.minimalPrimes) :
    ∃ (m : ℕ) (v : MvPolynomial σ k), 0 < m ∧ eval p v ≠ 0 ∧
      ∀ i, v * (X i - C (p i)) ^ m ∈ I := by
  have h (i : σ) : X i - C (p i) ∈ vanishingIdeal k {p} := by simp
  obtain ⟨m,v,hm,hn,hmem⟩ := exists_cleared_powers_of_minimalPrime hp _ h
  exact ⟨m,v,hm, by simpa only [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] using hn, hmem⟩

/-- Over an algebraically closed field, any separator of a point in the zero
locus can be used instead of a minimal-prime witness. -/
theorem exists_cleared_coordinate_powers_of_separator {k σ : Type*} [Field k]
    [IsAlgClosed k] [Finite σ] {I : Ideal (MvPolynomial σ k)} {p : σ → k}
    (u : MvPolynomial σ k) (hn : eval p u ≠ 0)
    (hsep : ∀ x ∈ zeroLocus k I, x ≠ p → eval x u = 0) :
    ∃ m : ℕ, 0 < m ∧ eval p (u ^ m) ≠ 0 ∧ ∀ i, u ^ m * (X i - C (p i)) ^ m ∈ I := by
  have hrad (i : σ) : u * (X i - C (p i)) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro x hx
    by_cases he : x = p
    · subst x; simp
    · simp [aeval_eq_eval, hsep x hx he]
  obtain ⟨m,hm,hm'⟩ := exists_common_power_mem I _ hrad
  exact ⟨m,hm, by simpa only [map_pow] using pow_ne_zero m hn, fun i ↦ by
    simpa [mul_pow] using hm' i⟩

/-- The square-system version at the origin used for the divided-difference
interpolation matrix. Works equally with more equations than variables. -/
theorem exists_clearing_matrix_zero_of_minimalPrime {k σ τ : Type*} [Field k]
    [Finite σ] [Fintype τ] (f : τ → MvPolynomial σ k)
    (hp : vanishingIdeal k {(0 : σ → k)} ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ (m : ℕ) (u : MvPolynomial σ k) (B : Matrix σ τ (MvPolynomial σ k)),
      0 < m ∧ eval 0 u ≠ 0 ∧ ∀ i, ∑ j, B i j * f j = u * X i ^ m := by
  obtain ⟨m,u,hm,hn,h⟩ := exists_cleared_coordinate_powers_of_minimalPrime hp
  have h' (i : σ) : ∃ c : τ → MvPolynomial σ k, ∑ j, c j * f j = u * X i ^ m :=
    Ideal.mem_span_range_iff_exists_fun.mp (by simpa using h i)
  choose B hB using h'
  exact ⟨m,u,B,hm,hn,hB⟩

end Erdos1083.Jets
