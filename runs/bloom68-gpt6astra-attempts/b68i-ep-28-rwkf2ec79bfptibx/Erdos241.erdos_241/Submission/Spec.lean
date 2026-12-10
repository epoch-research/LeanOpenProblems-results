import FormalConjecturesUtil
import Submission.BoseChowla
import Submission.B3Counting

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

/-- Every admissible set contributes its cardinality to the maximum. -/
theorem card_le_f_three {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : BoseChowla.StrongB3 A) : A.card ≤ f N 3 := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hB⟩)

/-- Upper bounds for `f` are exactly uniform cardinality bounds for admissible sets. -/
theorem f_three_le_iff {N k : ℕ} : f N 3 ≤ k ↔
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → BoseChowla.StrongB3 A → A.card ≤ k := by
  classical
  constructor
  · intro h A hA hB
    exact (card_le_f_three hA hB).trans h
  · intro h
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
    exact h A (Finset.mem_powerset.mp hsub) hB

/-- The elementary triple-multiset counting bound for the extremal function. -/
theorem f_three_multichoose_le (N : ℕ) :
    (f N 3).multichoose 3 ≤ 3 * N - 2 := by
  classical
  unfold f
  apply Finset.sup_induction (p := fun k : ℕ => k.multichoose 3 ≤ 3 * N - 2)
  · simp
  · intro a ha b hb
    rcases le_total a b with h | h
    · simpa only [sup_eq_right.mpr h] using hb
    · simpa only [sup_eq_left.mpr h] using ha
  · intro A h
    obtain ⟨hA, hB⟩ := Finset.mem_filter.mp h
    exact BoseChowla.multichoose_card_le (Finset.mem_powerset.mp hA) hB

/-- A coarse upper bound; the conjecture requires leading cubic constant one, not eighteen. -/
theorem f_three_cube_le (N : ℕ) : (f N 3) ^ 3 ≤ 18 * N := by
  have h := Nat.mul_le_mul_left 6 (f_three_multichoose_le N)
  rw [BoseChowla.six_mul_multichoose_three] at h
  have h₂ : 6 * (3 * N - 2) ≤ 18 * N := by omega
  nlinarith

/-- Increasing the ambient interval cannot decrease the extremal cardinality. -/
theorem f_monotone (r : ℕ) : Monotone (fun N ↦ f N r) := by
  classical
  intro M N hMN
  unfold f
  apply Finset.sup_mono
  intro A hA
  obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hB⟩
  exact (Finset.mem_powerset.mp hsub).trans
    (Finset.Icc_subset_Icc le_rfl hMN)

/-- The finite Bose–Chowla lower bound for every prime. This is not the
asymptotic conjecture: the matching leading-constant upper bound is still required. -/
theorem boseChowla_lower (p : ℕ) (hp : p.Prime) : p ≤ f (p ^ 3 - 2) 3 := by
  obtain ⟨A, hA, hcard, hB⟩ := BoseChowla.exists_strongB3_prime p hp
  simpa only [hcard] using card_le_f_three hA hB

/-- The same lower bound in any larger interval. -/
theorem boseChowla_lower_of_le (p N : ℕ) (hp : p.Prime)
    (hN : p ^ 3 - 2 ≤ N) : p ≤ f N 3 :=
  (boseChowla_lower p hp).trans (f_monotone 3 hN)

/-- The finite construction exceeds the cube root at arbitrarily large arguments.
This strict inequality is compatible with asymptotic equivalence; it is not a disproof. -/
theorem arbitrarily_large_cuberoot_lt_f (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 3) < (f N 3 : ℝ) := by
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 2)
  have hpcube : p ≤ p ^ 3 := Nat.le_pow (by decide : 0 < 3)
  have hp2 : 2 ≤ p := by omega
  have hp3pos : 0 < p ^ 3 := by omega
  have hsub : p ^ 3 - 2 < p ^ 3 := Nat.sub_lt hp3pos (by decide)
  refine ⟨p ^ 3 - 2, by omega, ?_⟩
  have hlt : ((p ^ 3 - 2 : ℕ) : ℝ) < (p : ℝ) ^ 3 := by exact_mod_cast hsub
  have hroot : ((p : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p) 3 ((1 : ℝ) / 3)]
    norm_num
  calc
    ((p ^ 3 - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) < ((p : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt (by norm_num)
    _ = (p : ℝ) := hroot
    _ ≤ (f (p ^ 3 - 2) 3 : ℝ) := by exact_mod_cast boseChowla_lower p hp

/-- Filter formulation of the subsequential lower bound. -/
theorem frequently_cuberoot_lt_f :
    ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) < (f N 3 : ℝ) :=
  Filter.frequently_atTop.mpr arbitrarily_large_cuberoot_lt_f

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
