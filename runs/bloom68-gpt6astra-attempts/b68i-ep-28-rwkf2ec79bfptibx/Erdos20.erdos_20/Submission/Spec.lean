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

/-- The classical factorial bound shows that the defining threshold set is nonempty
at positive rank. -/
theorem f_le_factorial (n k : ℕ) (hn : 0 < n) :
    f n k ≤ n.factorial * (k - 1) ^ n + 1 := by
  apply Nat.sInf_le
  intro α F hF
  exact SunflowerBound.exists_sunflower_of_pos n k hn F hF.1 hF.2

/-- At positive rank the infimum is an actual sunflower threshold. -/
theorem f_spec (n k : ℕ) (hn : 0 < n) {α : Type} (F : Set (Set α))
    (huniform : ∀ A ∈ F, A.ncard = n) (hcard : f n k ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hne : {m : ℕ | ∀ {β : Type}, ∀ (G : Set (Set β)),
      ((∀ A ∈ G, A.ncard = n) ∧ m ≤ G.ncard) →
        ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S}.Nonempty := by
    refine ⟨n.factorial * (k - 1) ^ n + 1, ?_⟩
    intro β G hG
    exact SunflowerBound.exists_sunflower_of_pos n k hn G hG.1 hG.2
  exact Nat.sInf_mem hne F ⟨huniform, hcard⟩

/-- The least-threshold interpretation of `f`, with no empty-infimum ambiguity. -/
theorem f_le_iff (n k m : ℕ) (hn : 0 < n) :
    f n k ≤ m ↔ ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
        ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · intro h α F hF
    exact f_spec n k hn F hF.1 (h.trans hF.2)
  · intro h
    exact Nat.sInf_le h

/-- It suffices to establish a constant-base bound for finite uniform families.
The constants in this hypothesis must be independent of the rank. -/
theorem exponential_bound_of_finite_family_bound
    (h : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, 0 < n →
      ∀ {α : Type} (F : Set (Set α)), F.Finite →
        (∀ A ∈ F, A.ncard = n) → B ^ n < F.ncard →
          ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n := by
  classical
  choose B hB using h
  refine ⟨fun k => B k + 2, ?_⟩
  intro n k hn
  have hthreshold : f n k ≤ B k ^ n + 1 := by
    apply Nat.sInf_le
    intro α F hF
    have hpos : 0 < F.ncard := by omega
    exact hB k n hn F (Set.finite_of_ncard_pos hpos) hF.1 (by omega)
  calc
    f n k ≤ B k ^ n + 1 := hthreshold
    _ ≤ (B k + 1) ^ n :=
      Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
    _ < (B k + 2) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)

/-- The conjectured estimate is exactly an exponential bound for finite uniform
families; the change between strict and non-strict thresholds costs only a change
of the base. -/
theorem exponential_bound_iff_finite_family_bound :
    (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, 0 < n →
        ∀ {α : Type} (F : Set (Set α)), F.Finite →
          (∀ A ∈ F, A.ncard = n) → B ^ n < F.ncard →
            ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · rintro ⟨c, hc⟩ k
    refine ⟨c k, ?_⟩
    intro n hn α F _ huniform hcard
    exact f_spec n k hn F huniform ((hc n k hn).le.trans hcard.le)
  · exact exponential_bound_of_finite_family_bound

/-- Negating the conjecture requires one fixed petal count whose thresholds have
unbounded exponential bases. -/
theorem not_exponential_bound_iff :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∃ k, ∀ B : ℕ, ∃ n, 0 < n ∧ B ^ n ≤ f n k := by
  have hsep : (∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∀ k, ∃ B : ℕ, ∀ n, 0 < n → f n k < B ^ n := by
    constructor
    · rintro ⟨c, hc⟩ k
      exact ⟨c k, fun n hn => hc n k hn⟩
    · intro h
      choose c hc using h
      exact ⟨c, fun n k hn => hc k n hn⟩
  rw [hsep]
  push Not
  rfl

/-- An exact finite-witness formulation of a disproof. The ambient type may vary,
but the number of petals must be the same for every proposed exponential base. -/
theorem not_exponential_bound_iff_finite_counterexamples :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k) ^ n) ↔
      ∃ k : ℕ, ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
        ∃ (α : Type) (F : Set (Set α)), F.Finite ∧
          (∀ A ∈ F, A.ncard = n) ∧ B ^ n < F.ncard ∧
            ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  rw [exponential_bound_iff_finite_family_bound]
  push Not
  rfl

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
