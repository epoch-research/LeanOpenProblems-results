import Submission.ResidualPolynomial
import Submission.ResidualCounting

/-!
# Polynomial-specific short-residual transfer

For a nonconstant `g` of degree below an irreducible `f`, one fixed
irreducible polynomial `h` controls all finite sets of divisor incidences
with short residual `b*q - g(n)`. The same `h` works for every integer
multiplier, residual width, and finite set of integer inputs.

This is a finite counting theorem, not an assertion of convergence for
the unrestricted middle-divisor sum.
-/

namespace Erdos975

/-- An irreducible transfer polynomial gives a bound uniform in the multiplier,
residual width, and the finite collection of divisor incidences. -/
theorem exists_irreducible_short_residual_bound (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    ∃ h : Polynomial ℤ, Irreducible h ∧ 2 ≤ h.natDegree ∧ f ∣ h.comp g ∧
      ∀ (b : ℤ) (H : ℕ) (s : Finset (ℤ × ℕ)),
        (∀ n q, (n, q) ∈ s →
          0 < q ∧ (q : ℤ) ∣ f.eval n ∧
            |b * (q : ℤ) - g.eval n| ≤ (H : ℤ)) →
        s.card ≤ g.natDegree *
          ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
  obtain ⟨h, hhirr, hdeg, hcomp, hnonzero⟩ :=
    exists_residual_polynomial_with_nonvanishing f g hf hg hgf
  exact ⟨h, hhirr, hdeg, hcomp,
    fun b H s hs ↦ card_short_residual_le f g h hcomp hg hnonzero b H s hs⟩

/-- Finite-input version of the uniform polynomial-specific transfer. The
bound is independent of the size and location of `inputs`. -/
theorem exists_irreducible_shortResidualPairs_bound (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    ∃ h : Polynomial ℤ, Irreducible h ∧ 2 ≤ h.natDegree ∧ f ∣ h.comp g ∧
      ∀ (b : ℤ) (H : ℕ) (inputs : Finset ℤ),
        (shortResidualPairs f g b H inputs).card ≤ g.natDegree *
          ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
  obtain ⟨h, hhirr, hdeg, hcomp, hnonzero⟩ :=
    exists_residual_polynomial_with_nonvanishing f g hf hg hgf
  exact ⟨h, hhirr, hdeg, hcomp,
    fun b H inputs ↦ card_shortResidualPairs_le f g h hcomp hg hnonzero b H inputs⟩

/-- The short-residual condition cuts out only finitely many incidences even
when the integer input and the positive divisor are both unrestricted. -/
theorem finite_short_residual_set (f g h : Polynomial ℤ)
    (hcomp : f ∣ h.comp g) (hg : 0 < g.natDegree)
    (hh : ∀ m : ℤ, h.eval m ≠ 0) (b : ℤ) (H : ℕ) :
    {p : ℤ × ℕ | 0 < p.2 ∧ (p.2 : ℤ) ∣ f.eval p.1 ∧
      |b * (p.2 : ℤ) - g.eval p.1| ≤ (H : ℤ)}.Finite := by
  classical
  apply Set.not_infinite.mp
  intro hinf
  let K := g.natDegree * ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
    ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs
  obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq (K + 1)
  have hbound : s.card ≤ K :=
    card_short_residual_le f g h hcomp hg hh b H s
      (fun _ _ hp ↦ hsub hp)
  omega

/-- The global finite set satisfies the same exact cardinal bound as every
finite-input restriction. Thus no implicit dependence on the input range is
hidden in the short-residual transfer. -/
theorem ncard_short_residual_set_le (f g h : Polynomial ℤ)
    (hcomp : f ∣ h.comp g) (hg : 0 < g.natDegree)
    (hh : ∀ m : ℤ, h.eval m ≠ 0) (b : ℤ) (H : ℕ) :
    {p : ℤ × ℕ | 0 < p.2 ∧ (p.2 : ℤ) ∣ f.eval p.1 ∧
      |b * (p.2 : ℤ) - g.eval p.1| ≤ (H : ℤ)}.ncard ≤
      g.natDegree * ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ArithmeticFunction.sigma 0 (h.eval (-m)).natAbs := by
  classical
  have hfinite := finite_short_residual_set f g h hcomp hg hh b H
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  exact card_short_residual_le f g h hcomp hg hh b H hfinite.toFinset
    (fun _ _ hp ↦ hfinite.mem_toFinset.mp hp)

/-- Irreducibility and the degree inequality discharge all algebraic
hypotheses in global short-residual finiteness. -/
theorem finite_short_residual_set_of_irreducible (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree)
    (b : ℤ) (H : ℕ) :
    {p : ℤ × ℕ | 0 < p.2 ∧ (p.2 : ℤ) ∣ f.eval p.1 ∧
      |b * (p.2 : ℤ) - g.eval p.1| ≤ (H : ℤ)}.Finite := by
  obtain ⟨h, _, _, hcomp, hnonzero⟩ :=
    exists_residual_polynomial_with_nonvanishing f g hf hg hgf
  exact finite_short_residual_set f g h hcomp hg hnonzero b H

/-- An irreducible polynomial has only finitely many integer inputs at which
a fixed nonconstant polynomial of smaller degree divides its value. This
excludes exact lower-degree polynomial tracks on the whole integer line. -/
theorem finite_polynomial_divisor_track (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    {n : ℤ | g.eval n ∣ f.eval n}.Finite := by
  let Spos : Set (ℤ × ℕ) := {p | 0 < p.2 ∧ (p.2 : ℤ) ∣ f.eval p.1 ∧
    |(1 : ℤ) * (p.2 : ℤ) - g.eval p.1| ≤ (0 : ℤ)}
  let Sneg : Set (ℤ × ℕ) := {p | 0 < p.2 ∧ (p.2 : ℤ) ∣ f.eval p.1 ∧
    |(-1 : ℤ) * (p.2 : ℤ) - g.eval p.1| ≤ (0 : ℤ)}
  have hS : (Spos ∪ Sneg).Finite :=
    (finite_short_residual_set_of_irreducible f g hf hg hgf 1 0).union
      (finite_short_residual_set_of_irreducible f g hf hg hgf (-1) 0)
  let φ : ℤ → ℤ × ℕ := fun n ↦ (n, (g.eval n).natAbs)
  have hφ : Function.Injective φ := fun _ _ h ↦ congrArg Prod.fst h
  apply (Set.Finite.preimage hφ.injOn hS).subset
  intro n hn
  change φ n ∈ Spos ∪ Sneg
  have hf0 := irreducible_int_polynomial_eval_ne_zero f hf (by omega) n
  have hg0 : g.eval n ≠ 0 := by
    intro hz
    exact hf0 (zero_dvd_iff.mp (hz ▸ hn))
  have hqpos : 0 < (g.eval n).natAbs := Int.natAbs_pos.mpr hg0
  have hqdiv : ((g.eval n).natAbs : ℤ) ∣ f.eval n := Int.natAbs_dvd.mpr hn
  by_cases hnpos : 0 ≤ g.eval n
  · left
    refine ⟨hqpos, hqdiv, ?_⟩
    simp only [φ, Int.natCast_natAbs, abs_of_nonneg hnpos, one_mul, sub_self,
      abs_zero, le_refl]
  · right
    refine ⟨hqpos, hqdiv, ?_⟩
    simp only [φ, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnpos), neg_one_mul,
      neg_neg, sub_self, abs_zero, le_refl]

/-- In particular, no fixed lower-degree polynomial track persists at large
positive integer inputs of an irreducible polynomial. -/
theorem eventually_not_polynomial_divisor_track (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    ∀ᶠ n : ℤ in Filter.atTop, ¬ g.eval n ∣ f.eval n := by
  obtain ⟨M, hM⟩ := (finite_polynomial_divisor_track f g hf hg hgf).bddAbove
  apply Filter.eventually_atTop.mpr
  refine ⟨M + 1, ?_⟩
  intro n hn hdiv
  have hbound := hM hdiv
  omega

end Erdos975
