import FormalConjecturesUtil
import Submission.ClassicalSunflower
import Submission.Transversal

/-!
# Erdős Problem 20

*References:*
* [erdosproblems.com/20](https://www.erdosproblems.com/20)
* [Wikipedia](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
* [ErRa60] Erdős, Paul and Rado, Richard. Intersection theorems for systems of sets.
  J. London Math. Soc. 35 (1960), 85--90.

-/
namespace Erdos20

/--
Let $f(n,k)$ be minimal such that every $F$ family of $n$-uniform sets with $|F| \ge f(n,k)$
contains a $k$-sunflower.
-/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

/-- The classical factorial upper bound; it is weaker than the conjectured bound below. -/
theorem f_le_factorial {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    f n k ≤ n.factorial * (k - 1)^n + 1 := by
  exact Nat.sInf_le (SunflowerFoundation.factorial_threshold n k hn hk)

/-- At positive rank, the infimum is an actual admissible threshold. -/
theorem threshold_f {n k : ℕ} (hn : 0 < n) :
    SunflowerFoundation.Threshold n k (f n k) := by
  exact Nat.sInf_mem (SunflowerFoundation.threshold_exists n k hn)

/-- The defining threshold property is equivalent to being above its minimum. -/
theorem f_le_iff_threshold {n k m : ℕ} (hn : 0 < n) :
    f n k ≤ m ↔ SunflowerFoundation.Threshold n k m := by
  constructor
  · intro h
    exact SunflowerFoundation.threshold_mono h (threshold_f hn)
  · intro h
    exact Nat.sInf_le h

theorem f_zero (n : ℕ) : f n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (SunflowerFoundation.threshold_zero n)

theorem f_pos_iff {n k : ℕ} (hn : 0 < n) : 0 < f n k ↔ 0 < k := by
  constructor
  · intro h
    by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, f_zero] at h
    omega
  · intro hk
    by_contra h
    have hf0 : f n k = 0 := by omega
    have hgood : SunflowerFoundation.Threshold n k (f n k) := threshold_f hn
    rw [hf0] at hgood
    have := (SunflowerFoundation.threshold_zero_iff n k).mp hgood
    omega

/-- A sunflower-free family gives a strict lower bound on the threshold. -/
theorem card_lt_f_of_free {α : Type} {n k : ℕ} (hn : 0 < n)
    (F : Set (Set α)) (hsize : ∀ A ∈ F, A.ncard = n)
    (hfree : ∀ S ⊆ F, S.ncard = k → ¬ IsSunflower S) : F.ncard < f n k := by
  by_contra h
  obtain ⟨S, hS, hcard, hflower⟩ :=
    threshold_f hn F ⟨hsize, Nat.le_of_not_gt h⟩
  exact hfree S hS hcard hflower

/-- Exact reduction to a constant-base bound for sunflower-free families.
The right-hand side remains the unresolved mathematical assertion. -/
theorem exponential_threshold_iff_free_bound :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k)^n) ↔
    ∃ b : ℕ → ℕ, ∀ n k, 0 < n → ∀ {α : Type} (F : Set (Set α)),
      (∀ A ∈ F, A.ncard = n) →
      (∀ S ⊆ F, S.ncard = k → ¬ IsSunflower S) → F.ncard < (b k)^n := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro n k hn α F hsize hfree
    exact (card_lt_f_of_free hn F hsize hfree).trans (hc n k hn)
  · rintro ⟨b, hb⟩
    refine ⟨fun k => b k + 1, ?_⟩
    intro n k hn
    have hf : f n k ≤ (b k)^n := by
      apply (f_le_iff_threshold hn).mpr
      intro α F h
      by_contra! hno
      have hlt := hb n k hn F h.1 hno
      exact (not_lt_of_ge h.2) hlt
    exact hf.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))

theorem f_one (n : ℕ) : f n 1 = 1 := by
  change sInf {m | SunflowerFoundation.Threshold n 1 m} = 0 + 1
  apply (Nat.sInf_upward_closed_eq_succ_iff
    (s := {m | SunflowerFoundation.Threshold n 1 m})
    (fun a b hab ha => SunflowerFoundation.threshold_mono hab ha) 0).mpr
  exact ⟨SunflowerFoundation.threshold_one n, fun h => by
    simpa using (SunflowerFoundation.threshold_zero_iff n 1).mp h⟩

theorem f_two (n : ℕ) : f n 2 = 2 := by
  change sInf {m | SunflowerFoundation.Threshold n 2 m} = 1 + 1
  apply (Nat.sInf_upward_closed_eq_succ_iff
    (s := {m | SunflowerFoundation.Threshold n 2 m})
    (fun a b hab ha => SunflowerFoundation.threshold_mono hab ha) 1).mpr
  refine ⟨SunflowerFoundation.threshold_two n, ?_⟩
  intro h
  obtain ⟨S, hS, hcard, _⟩ := h ({Set.univ} : Set (Set (Fin n))) (by simp)
  have hc := Set.ncard_le_ncard hS (Set.finite_singleton _)
  simp only [Set.ncard_singleton, hcard] at hc
  omega

theorem f_one_left (k : ℕ) : f 1 k = k := by
  apply le_antisymm
  · exact Nat.sInf_le (SunflowerFoundation.threshold_rank_one k)
  · change k ≤ sInf {m | SunflowerFoundation.Threshold 1 k m}
    exact le_csInf ⟨k, SunflowerFoundation.threshold_rank_one k⟩
      (fun _ h => SunflowerFoundation.rank_one_threshold_lower h)

theorem exponential_small_petals {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2) :
    f n k < (k + 1)^n := by
  have hf : f n k = k := by
    interval_cases k <;> simp [f_zero, f_one, f_two]
  rw [hf]
  exact (Nat.lt_succ_self k).trans_le (Nat.le_self_pow (by omega) _)

/-- All remaining cases have at least three petals. -/
theorem exponential_bound_iff_large_petals :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k)^n) ↔
    ∀ k, 3 ≤ k → ∃ C : ℕ, ∀ n, 0 < n → f n k < C^n := by
  classical
  constructor
  · rintro ⟨c, hc⟩ k _
    exact ⟨c k, fun n hn => hc n k hn⟩
  · intro h
    have hpoint : ∀ k, ∃ C : ℕ, ∀ n, 0 < n → f n k < C^n := by
      intro k
      by_cases hk : 3 ≤ k
      · exact h k hk
      · exact ⟨k + 1, fun n hn => exponential_small_petals hn (by omega)⟩
    choose c hc using hpoint
    exact ⟨c, fun n k hn => hc k n hn⟩

/-- A disproof would require unbounded exponential bases at one fixed petal count.
This equivalence does not establish the existence of such a petal count. -/
theorem failure_iff_fixed_petals :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k)^n) ↔
    ∃ k, 3 ≤ k ∧ ∀ C : ℕ, ∃ n, 0 < n ∧ C^n ≤ f n k := by
  rw [exponential_bound_iff_large_petals]
  push Not
  rfl

/-- The standard transversal construction gives an exponential lower bound.
Its base depends only on k, so this is not a disproof of the conjecture. -/
theorem pow_sub_one_lt_f {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (k - 1)^n < f n k := by
  have hfree := SunflowerFoundation.transversalFamily_free n (k - 1) k (by omega) hk
  have hlt := card_lt_f_of_free hn (SunflowerFoundation.transversalFamily n (k - 1))
    (SunflowerFoundation.transversalFamily_uniform n (k - 1)) hfree
  rwa [SunflowerFoundation.transversalFamily_card] at hlt

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
