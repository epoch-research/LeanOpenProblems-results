import FormalConjecturesUtil
import Submission.AsymptoticCriterion
import Submission.PrimeGapsBoseChowla
import Submission.SignedPacking
import Submission.PairWindows

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
-/

open Filter Finset
open scoped Asymptotics Topology

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/-- Every admissible finite set supplies a lower bound for the maximum. -/
theorem card_le_f {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : BoseChowla.StrongB r A) : A.card ≤ f N r := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hB⟩)

/-- The finite supremum defining `f` is attained by an admissible set. -/
theorem exists_extremal (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ BoseChowla.StrongB r A ∧ A.card = f N r := by
  classical
  let C := (Icc 1 N).powerset.filter (BoseChowla.StrongB r)
  have he : BoseChowla.StrongB r ∅ := by
    intro s t _ _ hs ht _
    have hs0 : s = 0 := by
      by_contra h
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
      simpa using hs x hx
    have ht0 : t = 0 := by
      by_contra h
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
      simpa using ht x hx
    exact hs0.trans ht0.symm
  have hne : C.Nonempty := ⟨∅, by simp [C, he]⟩
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup C hne Finset.card
  obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hsub, hB, hcard.symm⟩

/-- Every candidate is contained in an interval with `N` elements. -/
theorem f_le_N (N r : ℕ) : f N r ≤ N := by
  obtain ⟨A, hA, _, hcard⟩ := exists_extremal N r
  rw [← hcard]
  simpa using Finset.card_le_card hA

/-- Enlarging the ambient interval does not decrease the extremal function. -/
theorem monotone_f (r : ℕ) : Monotone (fun N ↦ f N r) := by
  intro N M hNM
  change f N r ≤ f M r
  obtain ⟨A, hA, hB, hcard⟩ := exists_extremal N r
  rw [← hcard]
  apply card_le_f (hA.trans ?_) hB
  intro x hx
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨hx1, hxN.trans hNM⟩

/-- The elementary signed-sum packing bound. Its leading cubic coefficient is
six, so this is strictly weaker than the proposed asymptotic coefficient one. -/
theorem f_cubic_upper {N : ℕ} (hN : 1 ≤ N) :
    (f N 3) ^ 3 + 2 * f N 3 + 4 ≤ 6 * N + (f N 3) ^ 2 := by
  obtain ⟨A, hA, hB, hcard⟩ := exists_extremal N 3
  rw [← hcard]
  exact BoseChowla.SignedPacking.polynomial_bound hN hA hB

/-- The extremal function satisfies the construction interface. -/
theorem dominates_f : PrimeGaps.DominatesB3 (fun N ↦ f N 3) := by
  intro N A hA hB
  exact card_le_f hA hB

/-- The finite Bose–Chowla lower bound at every prime-power index. -/
theorem primePower_le_f (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ≤ f ((p ^ k) ^ 3 - 1) 3 :=
  PrimeGaps.primePower_le dominates_f p k hp hk

/-- The finite pair-window bound applied to an extremal set. -/
theorem f_scaled_bound {k : ℕ} (hk : 0 < k) (N : ℕ) :
    k * (Erdos241.f N 3) ^ 3 ≤
      4 * (k + 1) * N + 2 * k * (k + 2) * (Erdos241.f N 3) ^ 2 := by
  obtain ⟨A, hA, hB, hcard⟩ := Erdos241.exists_extremal N 3
  rw [← hcard]
  apply BoseChowla.PairWindows.scaled_bound hk (hA.trans ?_) hB
  intro x hx
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hx).2⟩

/-- Prime-power constructions and monotonicity make the extremal function unbounded. -/
theorem tendsto_f : Tendsto (fun N ↦ Erdos241.f N 3) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes b
  refine ⟨p ^ 3 - 1, ?_⟩
  intro N hN
  have hprime : p ≤ Erdos241.f (p ^ 3 - 1) 3 := by
    simpa using Erdos241.primePower_le_f p 1 hp (by decide)
  exact hbp.trans (hprime.trans (Erdos241.monotone_f 3 hN))

/-- The quadratic term is negligible relative to the ambient interval length. -/
theorem tendsto_f_sq_div :
    Tendsto (fun N ↦ (Erdos241.f N 3 : ℝ)^2 / (N : ℝ)) atTop (𝓝 0) := by
  have hfR : Tendsto (fun N ↦ (Erdos241.f N 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_f
  have h0 : Tendsto (fun N ↦ (12 : ℝ) / Erdos241.f N 3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hfR.inv_tendsto_atTop.const_mul (12 : ℝ)
  apply squeeze_zero' (Eventually.of_forall (fun N ↦ by positivity)) ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_atTop.mp tendsto_f) 2]
    with N hN hm
  have hbound := Erdos241.f_cubic_upper hN
  have hcube : (Erdos241.f N 3)^3 ≤ 12 * N := by
    have hm2 := Nat.mul_le_mul_left ((Erdos241.f N 3)^2) hm
    nlinarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmR : (0 : ℝ) < Erdos241.f N 3 := by exact_mod_cast (show 0 < Erdos241.f N 3 by omega)
  apply (div_le_div_iff₀ hNR hmR).mpr
  have hcR : (Erdos241.f N 3 : ℝ)^3 ≤ 12 * N := by exact_mod_cast hcube
  nlinarith

/-- A coefficient-four upper bound, not the coefficient-one conjecture. -/
theorem eventually_f_cube_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (Erdos241.f N 3 : ℝ)^3 / (N : ℝ) < 4 + ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / ε)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hfrac : (4 : ℝ) / k < ε / 2 := by
    apply (div_lt_iff₀ hkR).mpr
    have hmul := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hlim : Tendsto
      (fun N ↦ 2 * ((k : ℝ) + 2) * ((Erdos241.f N 3 : ℝ)^2 / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_f_sq_div.const_mul (2 * ((k : ℝ) + 2))
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hs hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hscaled : (k : ℝ) * (Erdos241.f N 3 : ℝ)^3 ≤
      4 * ((k : ℝ) + 1) * N +
        2 * (k : ℝ) * ((k : ℝ) + 2) * (Erdos241.f N 3 : ℝ)^2 := by
    exact_mod_cast f_scaled_bound hkN N
  have hq := (div_le_div_iff_of_pos_right (mul_pos hkR hNR)).mpr hscaled
  have hd : (Erdos241.f N 3 : ℝ)^3 / (N : ℝ) ≤
      4 + (4 : ℝ) / k + 2 * ((k : ℝ) + 2) *
        ((Erdos241.f N 3 : ℝ)^2 / (N : ℝ)) := by
    convert hq using 1 <;> first
    | rfl
    | field_simp [ne_of_gt hkR, ne_of_gt hNR]
  linarith

/-- Unconditionally, the normalized extremal function is at least one at
arbitrarily large positive indices. This is not an all-indices asymptotic. -/
theorem unbounded_f_ratio_lower :
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      1 ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) :=
  PrimeGaps.unbounded_normalized_lower_bound dominates_f

/-- A uniform cubic-density gain along an unbounded family of admissible sets
would refute the proposed asymptotic. The existence of such a family is not
asserted here. -/
theorem not_equivalent_of_dense_B3_family
    {N : ℕ → ℕ} {A : ℕ → Finset ℕ} {c : ℝ}
    (hc : 1 < c) (hN : Tendsto N atTop atTop)
    (hA : ∀ᶠ k : ℕ in atTop, A k ⊆ Icc 1 (N k))
    (hB : ∀ᶠ k : ℕ in atTop, BoseChowla.StrongB 3 (A k))
    (hdensity : ∀ᶠ k : ℕ in atTop,
      c * (N k : ℝ) ≤ ((A k).card : ℝ) ^ 3) :
    ¬ ((fun n ↦ (f n 3 : ℝ)) ~[atTop]
      (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply AsymptoticCriterion.not_isEquivalent_cuberoot_of_sequence hc hN ?_ hdensity
  filter_upwards [hA, hB] with k hkA hkB
  exact card_le_f hkA hkB

/-- Conditional reduction to the sharp upper bound and the explicitly stated
prime-gap input. Neither hypothesis is asserted by this theorem. -/
theorem isEquivalent_of_sharp_upper_and_prime_gaps
    (hgap : PrimeGaps.RelativePrimeGaps)
    (hu : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ)^3 / (N : ℝ) < 1 + ε) :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  PrimeGaps.isEquivalent_of_sharp_upper dominates_f hgap hu

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
