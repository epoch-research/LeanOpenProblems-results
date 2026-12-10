import FormalConjecturesUtil
import Submission.BoseChowla
import Submission.AsymptoticCriteria
import Submission.Analytic.PrimeIntervals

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
open scoped Asymptotics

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


/- Elementary extremal bounds and the finite Bose–Chowla lower bound. -/

def Good (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

theorem card_le_f {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hGood : Good r A) : A.card ≤ f N r := by
  classical
  unfold f
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA, hGood⟩)


theorem f_le (N r : ℕ) : f N r ≤ N := by
  classical
  unfold f
  apply Finset.sup_le
  intro A hA
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  simpa using Finset.card_le_card hsub


theorem good_empty (r : ℕ) : Good r ∅ := by
  intro m₁ m₂ _ _ h₁ h₂ _
  have hm₁ : m₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using h₁)
  have hm₂ : m₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using h₂)
  exact hm₁.trans hm₂.symm

theorem f_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Good r A ∧ f N r = A.card := by
  classical
  let C := (Icc 1 N).powerset.filter (Good r)
  have hC : C.Nonempty := ⟨∅, by simp [C, good_empty]⟩
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup C hC Finset.card
  exact ⟨A, Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1,
    (Finset.mem_filter.mp hA).2, hcard⟩


-- Pigeonhole upper bound, counting every multiset with multiplicities.
theorem counting_bound {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hGood : Good r A) :
    (A.card + r - 1).choose r ≤ r * N + 1 - r := by
  classical
  let toM : Sym A r → Multiset ℕ := fun m ↦ (m : Multiset A).map (fun a : A ↦ (a : ℕ))
  have hcard (m : Sym A r) : (toM m).card = r := by simp [toM]
  have hmem (m : Sym A r) : ∀ x ∈ toM m, x ∈ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  have hbounds (m : Sym A r) : (toM m).sum ∈ Icc r (r * N) := by
    apply Finset.mem_Icc.mpr
    constructor
    · simpa [hcard] using (Multiset.card_nsmul_le_sum
        (s := toM m) (a := 1) (fun x hx ↦ (Finset.mem_Icc.mp (hA (hmem m x hx))).1))
    · simpa [hcard] using (Multiset.sum_le_card_nsmul
        (toM m) N (fun x hx ↦ (Finset.mem_Icc.mp (hA (hmem m x hx))).2))
  let F : Sym A r → (Icc r (r * N) : Finset ℕ) := fun m ↦ ⟨(toM m).sum, hbounds m⟩
  have hF : Function.Injective F := by
    intro m₁ m₂ h
    apply Sym.ext
    apply Multiset.map_injective (Subtype.val_injective (p := fun a : ℕ ↦ a ∈ A))
    exact hGood (toM m₁) (toM m₂) (hcard m₁) (hcard m₂)
      (hmem m₁) (hmem m₂) (congrArg Subtype.val h)
  simpa [Sym.card_sym_eq_choose] using Fintype.card_le_of_injective F hF

theorem f_counting_bound (N r : ℕ) :
    (f N r + r - 1).choose r ≤ r * N + 1 - r := by
  obtain ⟨A, hA, hg, heq⟩ := f_attained N r
  rw [heq]
  exact counting_bound hA hg

theorem f_three_counting_bound (N : ℕ) :
    (f N 3 + 2).choose 3 ≤ 3 * N - 2 := by
  simpa [Nat.add_sub_assoc] using f_counting_bound N 3

/-- The elementary multiset count gives a cubic upper bound, but not the
sharp leading constant needed by the conjecture. -/
theorem f_cube_le_eighteen_mul (N : ℕ) : f N 3 ^ 3 ≤ 18 * N := by
  have h := f_three_counting_bound N
  have he := Nat.ascFactorial_eq_factorial_mul_choose' (f N 3) 3
  norm_num [Nat.ascFactorial, Nat.factorial] at he
  have hn := Nat.sub_le (3 * N) 2
  nlinarith

/-- Enlarging the ambient interval cannot decrease the extremal cardinality. -/
theorem f_mono (r : ℕ) : Monotone (fun N ↦ f N r) := by
  intro M N hMN
  change f M r ≤ f N r
  obtain ⟨A, hA, hgood, hcard⟩ := f_attained M r
  rw [hcard]
  apply card_le_f (hGood := hgood)
  intro a ha
  have h := Finset.mem_Icc.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans hMN⟩

/-- The finite Bose–Chowla construction gives a sharp-leading lower bound at
prime-cubic indices. This does not assert an asymptotic upper bound. -/
theorem prime_le_f_cube_sub_one (p : ℕ) (hp : p.Prime) :
    p ≤ f (p ^ 3 - 1) 3 := by
  obtain ⟨A, hA, hcard, hgood⟩ := BoseChowla.exists_b3_prime p hp
  simpa only [hcard] using (card_le_f hA hgood)

/-- Arbitrarily large indices attain at least the cube-root leading constant.
This cofinal assertion uses only infinitude of primes, not a prime-gap theorem. -/
theorem cofinally_cube_root_le_f :
    ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
      (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  intro T
  obtain ⟨p, hpT, hp⟩ := Nat.exists_infinite_primes (T + 1)
  refine ⟨p ^ 3 - 1, ?_, ?_⟩
  · have hpow : p ≤ p ^ 3 := Nat.le_pow (by decide)
    omega
  · have hroot : ((p ^ 3 - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
      apply (Odd.pow_le_pow (by decide : Odd 3)).1
      rw [Criteria.cube_rpow_one_third (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.sub_le (p ^ 3) 1)
    exact hroot.trans (by exact_mod_cast prime_le_f_cube_sub_one p hp)

/-- An infinite family with a fixed cubic improvement would refute the target.
In particular, isolated finite improvements are not sufficient. -/
theorem not_asymptotic_of_cubic_set_family {c : ℚ} (hc : 1 < c)
    (hfamily : ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ Good 3 A ∧
      (c : ℝ) * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply Criteria.not_isEquivalent_of_nat_cubic_family hc
  intro T
  obtain ⟨N, hN, A, hA, hgood, hcube⟩ := hfamily T
  exact ⟨N, hN, A.card, card_le_f hA hgood, hcube⟩

/-- The finite Bose–Chowla construction and relative prime intervals give
the sharp lower bound at every sufficiently large index. -/
theorem eventually_cube_root_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  have hpos : 0 < 1 + ε := by linarith
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop := by
    apply (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    exact tendsto_natCast_atTop_atTop
  have hprime := (hroot.atTop_div_const hpos).eventually
    (Analytic.eventually_prime_between hε)
  filter_upwards [hprime] with N hN
  obtain ⟨p, hp, hl, hu⟩ := hN
  have hpR : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    simpa only [mul_div_cancel₀ _ hpos.ne'] using hu
  have hp3 : p ^ 3 ≤ N := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg p) hpR 3
    rw [Criteria.cube_rpow_one_third (Nat.cast_nonneg N)] at hh
    exact_mod_cast hh
  have hpf : p ≤ f N 3 := (prime_le_f_cube_sub_one p hp).trans
    (f_mono 3 ((Nat.sub_le (p ^ 3) 1).trans hp3))
  have hcoef : (1 - ε) ≤ 1 / (1 + ε) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [sq_nonneg ε]
  calc
    (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        (1 / (1 + ε)) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = (N : ℝ) ^ ((1 : ℝ) / 3) / (1 + ε) := by ring
    _ ≤ (p : ℝ) := hl.le
    _ ≤ (f N 3 : ℝ) := by exact_mod_cast hpf


/-- With the lower bound established, only a sharp eventual upper bound is
needed for the conjectured asymptotic. -/
theorem asymptotic_iff_eventually_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (f N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  constructor
  · intro h ε hε
    exact (Criteria.eventually_strict_bounds_of_isEquivalent h hε).mono
      (fun _ hN ↦ hN.2.le)
  · intro h
    exact Criteria.isEquivalent_of_eventually_bounds h eventually_cube_root_lower

/-- A sharp cubic upper estimate would complete the asymptotic. -/
theorem asymptotic_of_eventually_cubic_upper
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  Criteria.isEquivalent_of_eventually_cubic_upper hupper eventually_cube_root_lower

/-- Failure of the asymptotic must produce a fixed rational cubic gain
along an unbounded family of actual strong-B3 sets. -/
theorem rational_cubic_family_of_not_asymptotic
    (h : ¬ (fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) :
    ∃ c : ℚ, 1 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ Good 3 A ∧ (c : ℝ) * (N : ℝ) ≤ (A.card : ℝ) ^ 3 := by
  have hbad : ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
    fun hu ↦ h (asymptotic_iff_eventually_upper.mpr hu)
  push Not at hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  obtain ⟨c, hc, hcε⟩ := exists_rat_btwn (show (1 : ℝ) < 1 + ε by linarith)
  refine ⟨c, by exact_mod_cast hc, ?_⟩
  intro T
  have hex : ∃ N : ℕ, T ≤ N ∧
      (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) < (f N 3 : ℝ) := by
    by_contra! hn
    exact hbad ((eventually_ge_atTop T).mono fun N hN ↦ not_lt.mpr (hn N hN))
  obtain ⟨N, hN, hex⟩ := hex
  obtain ⟨A, hA, hg, hcard⟩ := f_attained N 3
  refine ⟨N, hN, A, hA, hg, ?_⟩
  have hcoeff : 1 + ε ≤ (1 + ε) ^ 3 := by
    nlinarith [sq_nonneg ε, pow_nonneg hε.le 3]
  have hcube := (Odd.pow_lt_pow (by decide : Odd 3)).2 hex
  rw [mul_pow, Criteria.cube_rpow_one_third (Nat.cast_nonneg N)] at hcube
  have hfinal : (c : ℝ) * (N : ℝ) ≤ (f N 3 : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_right (hcε.le.trans hcoeff) (Nat.cast_nonneg N)).trans hcube.le
  simpa only [hcard] using hfinal

/-- A necessary-and-sufficient counterfamily criterion, using the established
all-index lower bound. This does not assert the existence of a counterfamily. -/
theorem not_asymptotic_iff_rational_cubic_family :
    (¬ (fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    ∃ c : ℚ, 1 < c ∧ ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ Good 3 A ∧ (c : ℝ) * (N : ℝ) ≤ (A.card : ℝ) ^ 3 := by
  constructor
  · exact rational_cubic_family_of_not_asymptotic
  · rintro ⟨c, hc, hfamily⟩
    exact not_asymptotic_of_cubic_set_family hc hfamily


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
