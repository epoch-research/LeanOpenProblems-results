import FormalConjecturesUtil
import Submission.SunflowerBound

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

private def thresholds (n k : ℕ) : Set ℕ :=
  {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

/-- Positive rank makes all the tested petals finite, and a positive
threshold makes the tested family finite. -/
theorem factorial_threshold {n k : ℕ} (hn : 0 < n) :
    ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧
        Nat.factorial n * (k - 1) ^ n + 1 ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  intro α F hF
  have hfinite : F.Finite := Set.finite_of_ncard_pos
    (lt_of_lt_of_le (Nat.succ_pos _) hF.2)
  apply SunflowerBound.factorial_bound hfinite
  · intro A hA
    exact ⟨Set.finite_of_ncard_pos (by rw [hF.1 A hA]; exact hn), hF.1 A hA⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) hF.2

theorem f_le_factorial {n k : ℕ} (hn : 0 < n) :
    f n k ≤ Nat.factorial n * (k - 1) ^ n + 1 := by
  exact Nat.sInf_le (factorial_threshold hn)

/-- At positive rank, the infimum is an actual sufficient threshold. -/
theorem f_spec {n k : ℕ} (hn : 0 < n) :
    ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ f n k ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S :=
  Nat.sInf_mem (s := thresholds n k) ⟨_, factorial_threshold hn⟩

/-- At positive rank, `f` is exactly the least sufficient threshold. -/
theorem f_le_iff {n k m : ℕ} (hn : 0 < n) :
    f n k ≤ m ↔
      ∀ {α : Type} (F : Set (Set α)),
        ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
        ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · intro h α F hF
    exact f_spec hn F ⟨hF.1, h.trans hF.2⟩
  · intro h
    exact Nat.sInf_le h

theorem f_zero (n : ℕ) : f n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro α F _
  exact SunflowerBound.exists_sunflower_zero F

theorem one_threshold (n : ℕ) :
    ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ 1 ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = 1 ∧ IsSunflower S := by
  intro α F hF
  exact SunflowerBound.exists_sunflower_one
    (Set.nonempty_of_ncard_ne_zero (by omega))

theorem f_one (n : ℕ) : f n 1 = 1 := by
  have hle : f n 1 ≤ 1 := Nat.sInf_le (one_threshold n)
  have hspec : ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ f n 1 ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = 1 ∧ IsSunflower S :=
    Nat.sInf_mem (s := thresholds n 1) ⟨1, one_threshold n⟩
  have hne : f n 1 ≠ 0 := by
    intro hzero
    obtain ⟨S, hS, hcard, _⟩ := hspec (∅ : Set (Set ℕ)) (by simp [hzero])
    have hSzero : S = ∅ := Set.subset_empty_iff.mp hS
    simp [hSzero] at hcard
  omega

theorem two_threshold (n : ℕ) :
    ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ 2 ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = 2 ∧ IsSunflower S := by
  intro α F hF
  exact SunflowerBound.exists_sunflower_two hF.2

theorem f_two (n : ℕ) : f n 2 = 2 := by
  have hle : f n 2 ≤ 2 := Nat.sInf_le (two_threshold n)
  have hspec : ∀ {α : Type} (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ f n 2 ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = 2 ∧ IsSunflower S :=
    Nat.sInf_mem (s := thresholds n 2) ⟨2, two_threshold n⟩
  have hlow : 2 ≤ f n 2 := by
    by_contra h
    have hsmall : f n 2 ≤ 1 := by omega
    obtain ⟨S, hS, hcard, _⟩ := hspec ({Set.univ} : Set (Set (Fin n)))
      ⟨by simp, by simpa only [Set.ncard_singleton] using hsmall⟩
    have hc := Set.ncard_le_ncard hS (Set.finite_singleton Set.univ)
    rw [hcard, Set.ncard_singleton] at hc
    omega
  exact Nat.le_antisymm hle hlow

/-- Every family of singleton sets is a sunflower with empty kernel. -/
theorem rank_one_threshold (k : ℕ) : k ∈ thresholds 1 k := by
  intro α F hF
  obtain ⟨S, hSF, hSk⟩ := Set.exists_subset_card_eq hF.2
  refine ⟨S, hSF, hSk, ∅, ?_⟩
  intro A hA B hB hAB
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hF.1 A (hSF hA))
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hF.1 B (hSF hB))
  apply Set.disjoint_iff_inter_eq_empty.mp
  apply Set.disjoint_singleton.mpr
  intro hab
  exact hAB (congrArg (fun x => ({x} : Set α)) hab)

theorem f_rank_one (k : ℕ) : f 1 k = k := by
  have hle : f 1 k ≤ k := Nat.sInf_le (rank_one_threshold k)
  let F : Set (Set (Fin (f 1 k))) := Set.range (fun i => ({i} : Set (Fin (f 1 k))))
  have hcard : F.ncard = f 1 k := by
    simpa only [Nat.card_fin] using
      (Set.ncard_range_of_injective
        (Set.singleton_injective : Function.Injective (fun i : Fin (f 1 k) => ({i} : Set (Fin (f 1 k))))))
  obtain ⟨S, hSF, hSk, _⟩ := f_spec (n := 1) (k := k) (by decide) F
    ⟨by rintro A ⟨i, rfl⟩; exact Set.ncard_singleton i, hcard.ge⟩
  have hkle := Set.ncard_le_ncard hSF (Set.finite_range _)
  rw [hSk, hcard] at hkle
  exact Nat.le_antisymm hle hkle

/-- The requested exponential estimate holds for zero, one, or two petals. -/
theorem small_petals_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2) :
    f n k < (k + 1) ^ n := by
  have hpow (a : ℕ) (ha : 0 < a) : a ≤ a ^ n := by
    simpa only [pow_one] using (Nat.pow_le_pow_right ha (show 1 ≤ n by omega))
  interval_cases k
  · simp [f_zero]
  · rw [f_one]
    exact lt_of_lt_of_le (by decide : 1 < 2) (hpow 2 (by decide))
  · rw [f_two]
    exact lt_of_lt_of_le (by decide : 2 < 3) (hpow 3 (by decide))


/-- A constant-base bound for finite uniform families suffices for the precise
threshold formulation. Increasing the base by two handles the strict inequality. -/
theorem conjecture_of_finite_bounds
    (hbound : ∃ b : ℕ → ℕ, ∀ n k, 0 < n →
      ∀ {α : Type} (F : Set (Set α)), F.Finite →
        (∀ A ∈ F, A.ncard = n) → (b k) ^ n < F.ncard →
        ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n := by
  obtain ⟨b, hb⟩ := hbound
  refine ⟨fun k => b k + 2, ?_⟩
  intro n k hn
  have hf : f n k ≤ (b k) ^ n + 1 := by
    apply (f_le_iff hn).mpr
    intro α F hF
    have hfinite : F.Finite := Set.finite_of_ncard_pos
      (lt_of_lt_of_le (Nat.succ_pos _) hF.2)
    exact hb n k hn F hfinite hF.1 (lt_of_lt_of_le (Nat.lt_succ_self _) hF.2)
  have hp₁ : (b k) ^ n < (b k + 1) ^ n :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hp₂ : (b k + 1) ^ n < (b k + 2) ^ n :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  exact lt_of_le_of_lt (hf.trans (by omega)) hp₂


/-- Choosing a base separately for each petal count is equivalent to choosing
one function of petal counts. This does not assert either condition. -/
theorem conjecture_iff_pointwise :
    (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∀ k, ∃ C : ℕ, ∀ n, 0 < n → f n k < C ^ n := by
  constructor
  · rintro ⟨c, hc⟩ k
    exact ⟨c k, fun n hn => hc n k hn⟩
  · intro h
    choose c hc using h
    exact ⟨c, fun n k hn => hc k n hn⟩

/-- The negation requires failure at one fixed petal count. -/
theorem not_conjecture_iff_fixed_petals :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∃ k, ∀ C : ℕ, ∃ n, 0 < n ∧ C ^ n ≤ f n k := by
  rw [conjecture_iff_pointwise]
  push Not
  rfl

/-- If no exponential base works, counterexamples occur beyond every finite
rank cutoff. -/
theorem fixed_petals_failure_large_rank {k : ℕ}
    (h : ∀ C : ℕ, ∃ n, 0 < n ∧ C ^ n ≤ f n k) :
    ∀ C N : ℕ, ∃ n, N < n ∧ C ^ n ≤ f n k := by
  intro C N
  let B := C + (∑ i ∈ Finset.range (N + 1), f i k) + 1
  obtain ⟨n, hn, hB⟩ := h B
  have hlarge : N < n := by
    by_contra hsmall
    have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsum : f n k ≤ ∑ i ∈ Finset.range (N + 1), f i k :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (f i k)) hmem
    have hpow : B ≤ B ^ n := Nat.le_self_pow (by omega) B
    dsimp [B] at hpow hB
    omega
  refine ⟨n, hlarge, (Nat.pow_le_pow_left ?_ n).trans hB⟩
  dsimp [B]
  omega

/-- An exact characterization of the negation, not a proof of that negation:
one fixed petal count at least three must defeat every base at arbitrarily
large ranks. -/
theorem not_conjecture_iff_large_ranks :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∃ k, 3 ≤ k ∧ ∀ C N : ℕ, ∃ n, N < n ∧ C ^ n ≤ f n k := by
  rw [not_conjecture_iff_fixed_petals]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, fixed_petals_failure_large_rank hk⟩
    by_contra hsmall
    obtain ⟨n, hn, hbound⟩ := hk (k + 1)
    have hstrict := small_petals_bound hn (show k ≤ 2 by omega)
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, fun C => hk C 0⟩


/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
