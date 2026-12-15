import Submission.Cofactors

/-!
# Localization of large square factors

A hypothetical gap supplies clusters of arbitrary fixed size, with each hit
coming from a prime and a cofactor both large compared to the cluster diameter.
-/

namespace Erdos208
open Finset Filter Asymptotics

/-- Pigeonhole a cluster of fixed diameter. The parameter `L` is both the
number of blocks and a lower bound on the primes and cofactors in the cluster. -/
theorem cluster_of_gap {k N L X : ℕ} (hN : 8 ≤ N) (hL : 16 * N < L) (hX : X ≤ L ^ k)
    (hg : ∀ y ∈ Ioc X (X + 16 * N * L), ¬ Squarefree y) :
    ∃ Y ≤ L ^ (k + 2), ∃ S : Finset ℕ, S ⊆ Ioc Y (Y + 16 * N) ∧ N ≤ #S ∧
      ∀ y ∈ S, ∃ p m : ℕ, p.Prime ∧ L < p ∧ L < m ∧ y = p * p * m := by
  let W := 16 * N
  let A := largePairs X (W * L)
  let f (y : ℕ) := (y - (X + 1)) / W
  have hw : 128 ≤ W := by unfold W; omega
  have hw' : 0 < W := by omega
  have hmul : L * W = W * L := Nat.mul_comm _ _
  have hf : ∀ y ∈ A, f y ∈ range L := by
    intro y hy
    obtain ⟨hx, hx', _⟩ := mem_largePairs.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw').mpr (by omega))
  have hb : #(range L) * N ≤ #A := by
    rw [card_range]
    have ha : W * L ≤ 8 * #A := le_largePairs hg
    rw [show W * L = 16 * (L * N) by unfold W; ring] at ha
    omega
  obtain ⟨j, hj, hj'⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    ⟨0, mem_range.mpr (by omega)⟩ hb
  replace hj := mem_range.mp hj
  let Y := X + j * W
  have hyl : Y ≤ L ^ (k + 2) := by
    have hjw := Nat.mul_le_mul_right W hj.le
    have hwl : W + 1 ≤ L := hL
    calc
      Y ≤ L ^ k + L * W := Nat.add_le_add hX hjw
      _ ≤ L ^ (k + 1) + L ^ (k + 1) * W := Nat.add_le_add
        (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.mul_le_mul_right _
          (Nat.le_self_pow (by omega) L))
      _ = L ^ (k + 1) * (W + 1) := by ring
      _ ≤ L ^ (k + 1) * L := Nat.mul_le_mul_left _ hwl
      _ = L ^ (k + 2) := (pow_succ _ _).symm
  refine ⟨Y, hyl, A.filter (fun y => f y = j), ?_, hj', ?_⟩
  · intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    have hx := (mem_largePairs.mp hy).1
    have heq : j * W + (y - (X + 1)) % W = y - (X + 1) := by
      rw [← he]; exact Nat.div_add_mod' _ _
    have hmod := Nat.mod_lt (y - (X + 1)) hw'
    change y ∈ Ioc (X + j * W) (X + j * W + W)
    rw [mem_Ioc]
    omega
  · intro y hy
    obtain ⟨_, _, p, m, hp, hpl, hml, hm⟩ := mem_largePairs.mp (mem_filter.mp hy).1
    have h128 : 128 * L ≤ W * L := Nat.mul_le_mul_right L hw
    exact ⟨p, m, hp, by omega, by omega, hm⟩

theorem gaps_of_no_clusters
    (h : ∀ k : ℕ, ∃ N ≥ 8, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ Y ≤ L ^ k,
      ∀ S : Finset ℕ, S ⊆ Ioc Y (Y + 16 * N) →
        (∀ y ∈ S, ∃ p m : ℕ, p.Prime ∧ L < p ∧ L < m ∧ y = p * p * m) → #S < N) :
    ∀ ε > (0 : ℝ),
      (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
        =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN, L₀, h₀⟩ := h (k + 2)
  refine gap_bound_of_intervals (k := k) (C := 16 * N) (H₀ := L₀ + 16 * N + 1) hε ?_ ?_
  · rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  intro L hL X hX
  by_contra! hgap
  obtain ⟨Y, hY, S, hs, hs', hrep⟩ := cluster_of_gap hN (by omega) hX hgap
  exact (h₀ L (by omega) Y hY S hs hrep).not_ge hs'

end Erdos208
