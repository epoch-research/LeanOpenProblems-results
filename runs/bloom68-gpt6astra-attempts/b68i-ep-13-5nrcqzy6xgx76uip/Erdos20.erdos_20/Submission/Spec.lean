import FormalConjecturesUtil
import Submission.SunflowerBounds
import Submission.SunflowerLowerBounds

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

/-- The classical factorial threshold is admissible for every positive uniformity. -/
theorem factorial_threshold {n k : ℕ} (hn : 0 < n) {α : Type}
    (F : Set (Set α)) (huniform : ∀ A ∈ F, A.ncard = n)
    (hlarge : n.factorial * (k - 1) ^ n + 1 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hF : F.Finite := Set.finite_of_ncard_pos
    ((Nat.succ_pos (n.factorial * (k - 1) ^ n)).trans_le hlarge)
  apply SunflowerBounds.erdos_rado_of_finite F hF ?_ huniform (by omega)
  intro A hA
  exact Set.finite_of_ncard_pos (by rw [huniform A hA]; exact hn)

/-- In particular, the infimum defining `f` is over a nonempty set when `n > 0`. -/
theorem f_le_factorial {n k : ℕ} (hn : 0 < n) :
    f n k ≤ n.factorial * (k - 1) ^ n + 1 := by
  apply Nat.sInf_le
  intro α F hF
  exact factorial_threshold hn F hF.1 hF.2

/-- The least threshold is itself admissible at positive uniformity. -/
theorem f_spec {n k : ℕ} (hn : 0 < n) {α : Type}
    (F : Set (Set α)) (huniform : ∀ A ∈ F, A.ncard = n)
    (hlarge : f n k ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hne : {m : ℕ | ∀ {β : Type}, ∀ G : Set (Set β),
      ((∀ A ∈ G, A.ncard = n) ∧ m ≤ G.ncard) →
        ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S}.Nonempty := by
    refine ⟨n.factorial * (k - 1) ^ n + 1, ?_⟩
    intro β G hG
    exact factorial_threshold hn G hG.1 hG.2
  exact Nat.sInf_mem hne F ⟨huniform, hlarge⟩

/-- The complete transversal family gives the standard exponential lower bound.
This lower bound is compatible with, and does not disprove, the conjecture. -/
theorem pow_lt_f {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (k - 1) ^ n < f n k := by
  obtain ⟨F, huniform, hcard, hfree⟩ :=
    SunflowerLowerBounds.transversal_counterexample n (k - 1) k (by omega) (by omega)
  by_contra h
  exact hfree (f_spec hn F huniform (by omega))

/-- Empty subfamilies give the exact threshold for zero petals. -/
@[simp] theorem f_zero (n : ℕ) : f n 0 = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  intro α F _
  exact ⟨∅, Set.empty_subset F, Set.ncard_empty _, isSunflower_empty⟩

/-- Positive petal counts have positive thresholds when `n > 0`. -/
theorem f_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < f n k := by
  by_contra h
  have hf : f n k = 0 := by omega
  obtain ⟨S, hS, hSk, _⟩ := f_spec (k := k) hn (∅ : Set (Set ℕ))
    (by simp) (by simp [hf])
  have hSempty : S = ∅ := Set.subset_empty_iff.mp hS
  simp [hSempty] at hSk
  omega

/-- The threshold for one petal is exactly one at positive uniformity. -/
@[simp] theorem f_one {n : ℕ} (hn : 0 < n) : f n 1 = 1 := by
  have hu := f_le_factorial (k := 1) hn
  have hl := f_pos hn (by decide : 0 < 1)
  simp only [Nat.sub_self, zero_pow (by omega : n ≠ 0), mul_zero, zero_add] at hu
  omega

/-- Every two-element family is a sunflower. -/
theorem isSunflower_of_ncard_eq_two {α : Type*} {S : Set (Set α)}
    (hS : S.ncard = 2) : IsSunflower S := by
  obtain ⟨A, B, _, rfl⟩ := Set.ncard_eq_two.mp hS
  refine ⟨A ∩ B, ?_⟩
  simp [IsSunflowerWithKernel, Set.pairwise_pair, Set.inter_comm]

/-- Two petals always suffice once a family has at least two members. -/
theorem f_le_two (n : ℕ) : f n 2 ≤ 2 := by
  apply Nat.sInf_le
  intro α F hF
  obtain ⟨S, hSF, hS⟩ := Set.exists_subset_card_eq hF.2
  exact ⟨S, hSF, hS, isSunflower_of_ncard_eq_two hS⟩

/-- The threshold for two petals is exactly two at positive uniformity. -/
@[simp] theorem f_two {n : ℕ} (hn : 0 < n) : f n 2 = 2 := by
  apply Nat.le_antisymm (f_le_two n)
  by_contra h
  have hsmall : f n 2 ≤ 1 := by omega
  obtain ⟨S, hS, hcard, _⟩ := f_spec (k := 2) hn
    ({Set.univ} : Set (Set (Fin n))) (by simp) (by simpa using hsmall)
  have hbound : S.ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hS (Set.finite_singleton _)
  omega

/-- The conjectured exponential bound holds for zero, one, and two petals. -/
theorem exponential_bound_small_petals {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2) :
    f n k < (k + 1) ^ n := by
  have hp : k + 1 ≤ (k + 1) ^ n := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < k + 1) hn)
  interval_cases k
  · simp
  · rw [f_one hn]
    omega
  · rw [f_two hn]
    omega

/-- At uniformity one, the threshold is exactly the number of petals. -/
@[simp] theorem f_rank_one (k : ℕ) : f 1 k = k := by
  by_cases hk : 2 ≤ k
  · have hu := f_le_factorial (n := 1) (k := k) (by decide)
    have hl := pow_lt_f (n := 1) (k := k) (by decide) hk
    simp only [pow_one, Nat.factorial_one, one_mul] at hu hl
    omega
  · interval_cases k
    · exact f_zero 1
    · exact f_one (by decide)

/-- Any function of exponential bases witnessing the conjecture must exceed
its petal count at every argument. -/
theorem necessary_base_bound {c : ℕ → ℕ}
    (hc : ∀ n k, 0 < n → f n k < (c k) ^ n) (k : ℕ) : k < c k := by
  simpa using hc 1 k (by decide)

/-- The threshold conjecture is exactly an exponential size bound on finite
sunflower-free uniform families. In particular, restricting to finite families
does not weaken the unresolved assertion. -/
theorem finite_family_characterization :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k) ^ n) ↔
      ∃ c : ℕ → ℕ, ∀ n k, 0 < n → ∀ {α : Type} (F : Set (Set α)),
        F.Finite → (∀ A ∈ F, A.ncard = n) →
        (¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) → F.ncard < (c k) ^ n := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro n k hn α F _ huniform hfree
    have hsmall : F.ncard < f n k := by
      by_contra h
      exact hfree (f_spec hn F huniform (by omega))
    exact hsmall.trans (hc n k hn)
  · rintro ⟨c, hc⟩
    refine ⟨fun k => c k + 2, ?_⟩
    intro n k hn
    have hthreshold : f n k ≤ (c k + 1) ^ n := by
      apply Nat.sInf_le
      intro α F hF
      have hfinite : F.Finite := Set.finite_of_ncard_pos
        (lt_of_lt_of_le (by positivity : 0 < (c k + 1) ^ n) hF.2)
      by_contra hfree
      have hsmall := hc n k hn F hfinite hF.1 hfree
      have hmono : (c k) ^ n ≤ (c k + 1) ^ n := by gcongr; omega
      omega
    apply lt_of_le_of_lt hthreshold
    change (c k + 1) ^ n < (c k + 2) ^ n
    gcongr
    omega

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
