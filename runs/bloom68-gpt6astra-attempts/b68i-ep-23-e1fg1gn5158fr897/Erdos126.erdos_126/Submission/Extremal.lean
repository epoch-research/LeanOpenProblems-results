import FormalConjecturesUtil

/-!
# Extremal prime-factor counts for pairwise sums

The off-diagonal sum product is positive and its prime-factor count is monotone
under inclusion. Its minimum over sets of any fixed cardinality is attained and
is the unique greatest universal lower bound.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- The number of distinct prime divisors of the off-diagonal sum product. -/
def primeSumCount (A : Finset ℕ) : ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card

/-- Distinct natural numbers have positive sum, so every factor is positive. -/
theorem primeSumProduct_pos (A : Finset ℕ) :
    0 < ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) := by
  apply Finset.prod_pos
  intro p hp
  have hne := (Finset.mem_offDiag.mp hp).2.2
  change 0 < p.1 + p.2
  omega

theorem primeSumProduct_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 :=
  ne_of_gt (primeSumProduct_pos A)

/-- Inclusion of sets gives divisibility of their off-diagonal sum products. -/
theorem primeSumProduct_dvd_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ∣
      (∏ ⟨a, b⟩ ∈ B.offDiag, (a + b)) := by
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

/-- The prime-factor count is monotone under inclusion. -/
theorem primeSumCount_mono : Monotone primeSumCount := by
  intro A B hAB
  exact Finset.card_le_card (Nat.primeFactors_mono
    (primeSumProduct_dvd_of_subset hAB) (primeSumProduct_ne_zero B))

/-- Every cardinality has at least one attainable prime-factor count. -/
theorem exists_primeSumCount (n : ℕ) :
    ∃ m : ℕ, ∃ A : Finset ℕ, A.card = n ∧ primeSumCount A = m := by
  exact ⟨primeSumCount (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

/-- The least attainable prime-factor count for sets of size `n`. -/
noncomputable def g (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_primeSumCount n)

/-- The minimum defining `g` is attained. -/
theorem g_attained (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ primeSumCount A = g n := by
  classical
  exact Nat.find_spec (exists_primeSumCount n)

/-- The minimum is a lower bound for every set of the specified size. -/
theorem g_le_primeSumCount {n : ℕ} {A : Finset ℕ} (hA : A.card = n) :
    g n ≤ primeSumCount A := by
  classical
  exact Nat.find_min' (exists_primeSumCount n) ⟨A, hA, rfl⟩

/-- The minimum is nondecreasing with the prescribed cardinality. -/
theorem g_monotone : Monotone g := by
  intro m n hmn
  obtain ⟨B, hB, hcount⟩ := g_attained n
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq
    (show m ≤ B.card by simpa only [hB] using hmn)
  calc
    g m ≤ primeSumCount A := g_le_primeSumCount hA
    _ ≤ primeSumCount B := primeSumCount_mono hAB
    _ = g n := hcount

/-- The attained minimum is the greatest universal lower bound. -/
theorem g_isGreatest (n : ℕ) :
    IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ primeSumCount A} (g n) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    exact g_le_primeSumCount hA
  · intro m hm
    obtain ⟨A, hA, hcount⟩ := g_attained n
    simpa only [hcount] using hm A hA

/-- Any function with the greatest-lower-bound property equals `g`. -/
theorem eq_g_of_isGreatest {f : ℕ → ℕ}
    (hf : ∀ n : ℕ,
      IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ primeSumCount A} (f n)) :
    f = g := by
  funext n
  exact (hf n).unique (g_isGreatest n)

/-- There is exactly one function of greatest universal lower bounds. -/
theorem exists_unique_extremal :
    ∃! f : ℕ → ℕ, ∀ n : ℕ,
      IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ primeSumCount A} (f n) := by
  refine ⟨g, g_isGreatest, ?_⟩
  intro f hf
  exact eq_g_of_isGreatest hf

/-- Any greatest universal lower bound is itself attained by a finite set. -/
theorem attained_of_isGreatest {n m : ℕ}
    (hm : IsGreatest {k : ℕ | ∀ A : Finset ℕ, A.card = n → k ≤ primeSumCount A} m) :
    ∃ A : Finset ℕ, A.card = n ∧ primeSumCount A = m := by
  rw [hm.unique (g_isGreatest n)]
  exact g_attained n

/-- Uniform lower bounds on all sufficiently large sets force the extremal
function divided by the logarithm to tend to positive infinity. -/
theorem tendsto_div_log_of_uniform_lower_bound {f : ℕ → ℕ}
    (hf : ∀ n : ℕ,
      IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ primeSumCount A} (f n))
    (h : ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ,
      N ≤ A.card → C * Real.log (A.card : ℝ) ≤ (primeSumCount A : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr ?_
  intro C
  obtain ⟨N, hN⟩ := h C
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_left N 2).trans hn
  have h2n : 2 ≤ n := (le_max_right N 2).trans hn
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  obtain ⟨A, hA, hcount⟩ := attained_of_isGreatest (hf n)
  apply (le_div_iff₀ hlog).mpr
  have hbound := hN A (by simpa only [hA] using hNn)
  simpa only [hA, hcount] using hbound

/-- The limit reduction specialized to the canonical minimum `g`. -/
theorem tendsto_g_div_log_of_uniform_lower_bound
    (h : ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ,
      N ≤ A.card → C * Real.log (A.card : ℝ) ≤ (primeSumCount A : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (g n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
  tendsto_div_log_of_uniform_lower_bound g_isGreatest h

end Erdos126Aux
