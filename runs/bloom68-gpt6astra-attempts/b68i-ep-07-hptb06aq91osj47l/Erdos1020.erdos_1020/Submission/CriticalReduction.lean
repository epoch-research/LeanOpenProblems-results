import Submission.DeletionLink
import Submission.PerfectBoundary

/-!
# Conditional two-critical-value reduction for the Erdős matching problem

This file proves a reduction, not the general EMC upper bound. Write
`A r k = (r*k-1).choose r` and
`B n r k = n.choose r - (n-(k-1)).choose r`.
Given the full formula at rank `r-1`, upper bounds at two consecutive crossing
values `N-1, N` imply the full formula at rank `r`. No specification theorem is
imported. The arithmetic `choose_growth` and `boundary_ratio` is adapted from
`/workspace/research/EMCResearchArithmetic.lean`.
-/

namespace Erdos1020.Shifting

/-- Any injective relabelling preserves uniformity. -/
theorem Uniform.image_injection {n m r : ℕ} {F : Finset (Finset (Fin n))}
    (hu : Uniform r F) (f : Fin n → Fin m) (hf : Function.Injective f) :
    Uniform r (F.image (Finset.image f)) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.card_image_of_injective _ hf]
  exact hu t ht

/-- An injective relabelling cannot create a matching, including for rank zero.
Pull a proposed matching back as a subfamily, rather than choosing vertices. -/
theorem MatchingFree.image_injection {n m k : ℕ} {F : Finset (Finset (Fin n))}
    (hm : MatchingFree k F) (f : Fin n → Fin m) (hf : Function.Injective f) :
    MatchingFree k (F.image (Finset.image f)) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨L, hL, rfl⟩ := Finset.subset_image_iff.mp hM
  apply hm
  refine ⟨L, hL, ?_, ?_⟩
  · simpa only [Finset.card_image_of_injective _ (Finset.image_injective hf)] using hc
  · intro s hs t ht hst
    exact (Finset.disjoint_image hf).mp
      (hd (Finset.mem_image_of_mem _ hs) (Finset.mem_image_of_mem _ ht)
        (fun h ↦ hst (Finset.image_injective hf h)))

end Erdos1020.Shifting

namespace Erdos1020

/-- Add isolated vertices. This preserves each admissible count, not just its supremum. -/
theorem admissibleEdgeCounts_mono_ambient {n m r k : ℕ} (hnm : n ≤ m) :
    admissibleEdgeCounts n r k ⊆ admissibleEdgeCounts m r k := by
  intro c hc
  obtain ⟨H, _, hu, hm, hcard⟩ := hc
  let F := Shifting.edgeFamily H
  let f : Fin n → Fin m := Fin.castLE hnm
  have hf : Function.Injective f := Fin.castLE_injective hnm
  have h := Shifting.card_mem_admissibleEdgeCounts_of_uniform_matchingFree
    (F.image (Finset.image f))
    ((Shifting.uniform_edgeFamily hu).image_injection f hf)
    ((Shifting.matchingFree_edgeFamily hm).image_injection f hf)
  simpa only [Finset.card_image_of_injective _ (Finset.image_injective hf),
    F, Shifting.card_edgeFamily, hcard] using h

/-- The extremal count is nondecreasing in the ambient number of vertices. -/
theorem sSup_admissibleEdgeCounts_mono_ambient (r k : ℕ) :
    Monotone (fun n ↦ sSup (admissibleEdgeCounts n r k)) := by
  intro n m hnm
  apply csSup_le'
  intro c hc
  exact le_csSup (admissibleEdgeCounts_bddAbove m r k)
    (admissibleEdgeCounts_mono_ambient hnm hc)

namespace CriticalReduction

/-- The clique candidate. -/
def A (r k : ℕ) : ℕ := (r * k - 1).choose r

/-- The cover/star candidate, with safe natural subtraction. -/
def B (n r k : ℕ) : ℕ := n.choose r - (n - (k - 1)).choose r

/-- The full formula at one fixed rank and forbidden matching size.
This is a proposition, not an axiom or an asserted general theorem. -/
def Formula (r k : ℕ) : Prop :=
  ∀ n, r * k - 1 ≤ n → sSup (admissibleEdgeCounts n r k) = max (A r k) (B n r k)

lemma B_eq_original (n r k : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    B n r k = n.choose r - (n - k + 1).choose r := by
  unfold B
  congr 2
  omega

/-- Pascal's recurrence for the star expression. -/
lemma B_pascal (n r k : ℕ) (hr : 0 < r) (hn : k - 1 ≤ n) :
    B (n + 1) r k = B n r k + B n (r - 1) k := by
  have hrr : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hp := Nat.choose_succ_succ' n (r - 1)
  have hq := Nat.choose_succ_succ' (n - (k - 1)) (r - 1)
  rw [hrr] at hp hq
  have h₁ := Nat.choose_le_choose r (Nat.sub_le n (k - 1))
  have h₂ := Nat.choose_le_choose (r - 1) (Nat.sub_le n (k - 1))
  unfold B
  rw [show n + 1 - (k - 1) = n - (k - 1) + 1 by omega, hp, hq]
  omega

/-- Monotonicity holds even below the usual admissible range. -/
lemma B_monotone (r k : ℕ) : Monotone (fun n ↦ B n r k) := by
  cases r with
  | zero => simp [B, Monotone]
  | succ d =>
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : k - 1 ≤ n
    · rw [B_pascal n (d + 1) k (by omega) hn]
      exact Nat.le_add_right _ _
    · have h₁ : n - (k - 1) = 0 := by omega
      have h₂ : n + 1 - (k - 1) = 0 := by omega
      unfold B
      rw [h₁, h₂]
      exact Nat.sub_le_sub_right (Nat.choose_le_choose (d + 1) (Nat.le_succ n)) _

lemma choose_growth (q t d : ℕ) :
    q.choose (d + 1) + t * q.choose d ≤ (q + t).choose (d + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.choose_le_choose d (Nat.le_add_right q t)
    have hp := Nat.choose_succ_succ (q + t) d
    simp only [Nat.succ_eq_add_one] at hp
    rw [show q + (t + 1) = q + t + 1 by omega, hp]
    nlinarith

lemma boundary_ratio (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r * k - 1).choose r = (k - 1) * (r * k - 1).choose (r - 1) := by
  have hrr : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hprod : 0 < r * k := Nat.mul_pos hr hk
  have hsub : r * k - 1 - (r - 1) = r * (k - 1) := by
    have h₁ : r * k = r * (k - 1) + r := by
      have hh : k - 1 + 1 = k := Nat.sub_add_cancel hk
      nlinarith
    omega
  have h := Nat.choose_succ_right_eq (r * k - 1) (r - 1)
  rw [hrr, hsub] at h
  apply Nat.eq_of_mul_eq_mul_right hr
  nlinarith [h]

/-- The elementary crossover upper bound, at `(r*k-1)+(k-1)`. -/
lemma A_le_B_crossover (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    A r k ≤ B (r * k - 1 + (k - 1)) r k := by
  have h := choose_growth (r * k - 1) (k - 1) (r - 1)
  rw [Nat.sub_add_cancel hr, ← boundary_ratio r k hr hk] at h
  unfold A B
  rw [Nat.add_sub_cancel_right]
  omega

lemma A_le_B_of_crossover (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 + (k - 1) ≤ n) : A r k ≤ B n r k :=
  (A_le_B_crossover r k hr hk).trans (B_monotone r k hn)

/-- For the rank used in a link, the star already dominates throughout `n ≥ r*k-1`. -/
lemma lower_rank_star_dominates (n r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) : A (r - 1) k ≤ B n (r - 1) k := by
  apply A_le_B_of_crossover n (r - 1) k (by omega) hk
  have hmul : (r - 1) * k + k = r * k := by
    have hrr : r - 1 + 1 = r := by omega
    nlinarith
  have hpos : 0 < (r - 1) * k := Nat.mul_pos (by omega) hk
  omega

/-- Both lower constructions, in the safe-subtraction notation, including rank one. -/
lemma max_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max (A r k) (B n r k) ≤ sSup (admissibleEdgeCounts n r k) := by
  have hkr : k ≤ r * k := by simpa using Nat.mul_le_mul_right k hr
  have hsn : k - 1 ≤ n := by omega
  obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := k - 1) (by simpa using hsn)
  apply max_le
  · exact le_csSup (admissibleEdgeCounts_bddAbove n r k)
      (clique_lower_construction n r k hr hk hn)
  · apply le_csSup (admissibleEdgeCounts_bddAbove n r k)
    simpa only [B, hs] using cover_count_mem (r := r) (k := k) s (by omega)

/-- The rank-one induction base in the safe-subtraction convention. -/
theorem formula_one (k : ℕ) (hk : 0 < k) : Formula 1 k := by
  intro n hn
  have hkn : k - 1 ≤ n := by simpa using hn
  rw [sSup_admissibleEdgeCounts_uniform_one n k hk, min_eq_right hkn]
  simp only [A, B, Nat.one_mul, Nat.choose_one_right]
  omega

/-- Full lower-rank EMC supplies precisely the star value needed by the link. -/
lemma lower_rank_formula_star (n r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hlower : Formula (r - 1) k) (hn : r * k - 1 ≤ n) :
    sSup (admissibleEdgeCounts n (r - 1) k) = B n (r - 1) k := by
  have hmul := Nat.mul_le_mul_right k (Nat.sub_le r 1)
  rw [hlower n (by omega)]
  exact max_eq_right (lower_rank_star_dominates n r k hr hk hn)

/-- Propagation above a critical point: the lower-rank formula and one star
upper bound suffice. The threshold may be as low as `r*k-1`. -/
theorem propagate_star_bound (r k N : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hN : r * k - 1 ≤ N) (hlower : Formula (r - 1) k)
    (hbase : sSup (admissibleEdgeCounts N r k) ≤ B N r k)
    (n : ℕ) (hn : N ≤ n) : sSup (admissibleEdgeCounts n r k) ≤ B n r k := by
  have hkr : k ≤ r * k := by
    exact (by simpa using Nat.mul_le_mul_right k (show 1 ≤ r by omega))
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hqn : r * k - 1 ≤ n := hN.trans hn
    calc
      sSup (admissibleEdgeCounts (n + 1) r k) ≤
          sSup (admissibleEdgeCounts n r k) +
            sSup (admissibleEdgeCounts n (r - 1) k) :=
        sSup_admissibleEdgeCounts_succ_le n r k hr hk (by omega)
      _ ≤ B n r k + B n (r - 1) k :=
        Nat.add_le_add ih (lower_rank_formula_star n r k hr hk hlower hqn).le
      _ = B (n + 1) r k := (B_pascal n r k (by omega) (by omega)).symm

/-- **Two-critical-value reduction**, conditional, not a proof of general EMC.
The only extremal upper-bound inputs at rank `r` are those at `N-1` and `N`.
The crossing inequalities need only hold at these two endpoints (ties allowed).
The remaining substantive input is the full formula at rank `r-1`. -/
theorem two_critical_values (r k N : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hN : r * k - 1 ≤ N)
    (hcross_prev : B (N - 1) r k ≤ A r k) (hcross : A r k ≤ B N r k)
    (hlower : Formula (r - 1) k)
    (hprev : sSup (admissibleEdgeCounts (N - 1) r k) ≤ A r k)
    (hcrit : sSup (admissibleEdgeCounts N r k) ≤ B N r k) : Formula r k := by
  intro n hn
  apply le_antisymm ?_ (max_lower_bound n r k (by omega) (by omega) hn)
  by_cases hlt : n < N
  · have hnn : n ≤ N - 1 := by omega
    rw [max_eq_left ((B_monotone r k hnn).trans hcross_prev)]
    exact (sSup_admissibleEdgeCounts_mono_ambient r k hnn).trans hprev
  · have hNn : N ≤ n := by omega
    rw [max_eq_right (hcross.trans (B_monotone r k hNn))]
    exact propagate_star_bound r k N hr (by omega) hN hlower hcrit n hNn

/-- With `N ≥ r*k`, both endpoints are admissible, so the reduction is an equivalence. -/
theorem two_critical_values_iff (r k N : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hN : r * k ≤ N)
    (hcross_prev : B (N - 1) r k ≤ A r k) (hcross : A r k ≤ B N r k)
    (hlower : Formula (r - 1) k) :
    Formula r k ↔
      sSup (admissibleEdgeCounts (N - 1) r k) ≤ A r k ∧
      sSup (admissibleEdgeCounts N r k) ≤ B N r k := by
  constructor
  · intro h
    constructor
    · rw [h (N - 1) (by omega), max_eq_left hcross_prev]
    · rw [h N (by omega), max_eq_right hcross]
  · rintro ⟨hprev, hcrit⟩
    exact two_critical_values r k N hr hk (by omega) hcross_prev hcross hlower hprev hcrit

/-- A crossing pair always exists in the elementary interval
`r*k ≤ N ≤ (r*k-1)+(k-1) = (r+1)*k-2`.
No unproved extremal upper bound is used to choose it. -/
theorem exists_crossing (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ∃ N, r * k ≤ N ∧ N ≤ r * k - 1 + (k - 1) ∧
      B (N - 1) r k ≤ A r k ∧ A r k ≤ B N r k := by
  classical
  have hpos : 0 < r * k := Nat.mul_pos (by omega) (by omega)
  have hU : r * k ≤ r * k - 1 + (k - 1) := by omega
  let P : ℕ → Prop := fun n ↦ r * k ≤ n ∧ A r k ≤ B n r k
  have hU' : P (r * k - 1 + (k - 1)) :=
    ⟨hU, A_le_B_crossover r k (by omega) (by omega)⟩
  have hex : ∃ n, P n := ⟨_, hU'⟩
  let N := Nat.find hex
  have hs : P N := Nat.find_spec hex
  refine ⟨N, hs.1, Nat.find_min' hex hU', ?_, hs.2⟩
  by_cases heq : N = r * k
  · rw [heq]
    exact Nat.sub_le _ _
  · have hpred : r * k ≤ N - 1 := by have := hs.1; omega
    have hmin : ¬ P (N - 1) := Nat.find_min hex (by have := hs.1; omega)
    have hnot : ¬ A r k ≤ B (N - 1) r k := fun h ↦ hmin ⟨hpred, h⟩
    omega

/-- The exact reduction with an existentially chosen pair: conditional on lower-rank
EMC, the full rank-`r` formula is equivalent to just two finite upper bounds. -/
theorem exists_two_critical_values (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hlower : Formula (r - 1) k) :
    ∃ N, r * k ≤ N ∧ N ≤ r * k - 1 + (k - 1) ∧
      (Formula r k ↔
        sSup (admissibleEdgeCounts (N - 1) r k) ≤ A r k ∧
        sSup (admissibleEdgeCounts N r k) ≤ B N r k) := by
  obtain ⟨N, hN, hU, hp, hc⟩ := exists_crossing r k hr hk
  exact ⟨N, hN, hU, two_critical_values_iff r k N hr hk hN hp hc hlower⟩

/-- Convert the safe formula to the original printed binomial expression on its
usual range. This references only the count predicate, not any specification theorem. -/
theorem Formula.original {r k : ℕ} (h : Formula r k) (hr : 2 ≤ r) (hk : 0 < k)
    (n : ℕ) (hn : r * k - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  have hkr := Nat.mul_le_mul_right k hr
  have hkn : k ≤ n := by omega
  simpa only [A, B_eq_original n r k hk hkn] using h n hn

/-- The main reduction with the original expression explicitly in its conclusion. -/
theorem two_critical_values_original (r k N : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hN : r * k - 1 ≤ N)
    (hcross_prev : B (N - 1) r k ≤ A r k) (hcross : A r k ≤ B N r k)
    (hlower : Formula (r - 1) k)
    (hprev : sSup (admissibleEdgeCounts (N - 1) r k) ≤ A r k)
    (hcrit : sSup (admissibleEdgeCounts N r k) ≤ B N r k)
    (n : ℕ) (hn : r * k - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r k) =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  (two_critical_values r k N hr hk hN hcross_prev hcross hlower hprev hcrit).original
    hr (by omega) n hn

/-- Conditional one-point reduction at `N = r*k+1`, using the checked perfect
boundary at `r*k`. In particular this can be used for small `k` once the displayed
arithmetic crossover is supplied; no midpoint crossover inequality is asserted here. -/
theorem formula_of_mul_succ (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hcross : A r k ≤ B (r * k + 1) r k)
    (hlower : Formula (r - 1) k)
    (hcrit : sSup (admissibleEdgeCounts (r * k + 1) r k) ≤ B (r * k + 1) r k) :
    Formula r k := by
  have hboundary : sSup (admissibleEdgeCounts (r * k) r k) = A r k :=
    sSup_admissibleEdgeCounts_at_mul r k (by omega) (by omega)
  have hstar : B (r * k) r k ≤ A r k := by
    have h := (le_max_right (A r k) (B (r * k) r k)).trans
      (max_lower_bound (r * k) r k (by omega) (by omega) (Nat.sub_le _ _))
    rwa [hboundary] at h
  apply two_critical_values r k (r * k + 1) hr hk (by omega) ?_ hcross hlower ?_ hcrit
  · simpa only [Nat.add_sub_cancel] using hstar
  · simpa only [Nat.add_sub_cancel] using hboundary.le

end CriticalReduction
end Erdos1020
