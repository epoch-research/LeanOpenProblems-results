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

/-- The empty subfamily is a sunflower with zero petals. -/
theorem f_zero_petals (n : ℕ) : f n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold f
  apply Nat.sInf_le
  intro α F _
  exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩

/-- The classical bound, with the threshold convention used by `f`. -/
theorem f_le_classical {n k : ℕ} (hn : 0 < n) :
    f n k ≤ (k - 1) ^ n * n.factorial + 1 := by
  unfold f
  apply Nat.sInf_le
  intro α F hF
  by_cases hk : 2 ≤ k
  · exact SunflowerBound.exists_sunflower_of_pos hn hk hF.1 (by omega)
  · have hpos : 0 < F.ncard := by omega
    interval_cases k
    · exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩
    · obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
      exact ⟨{A}, Set.singleton_subset_iff.mpr hA,
        Set.ncard_singleton _, isSunflower_singleton _⟩

/-- At positive uniformity, the defining infimum is a genuine forcing threshold. -/
theorem f_is_threshold {n k : ℕ} (hn : 0 < n) {α : Type}
    (F : Set (Set α)) (hF : (∀ A ∈ F, A.ncard = n) ∧ f n k ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hnonempty : {m : ℕ | ∀ {β : Type}, ∀ (G : Set (Set β)),
      ((∀ A ∈ G, A.ncard = n) ∧ m ≤ G.ncard) →
        ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S}.Nonempty := by
    refine ⟨(k - 1) ^ n * n.factorial + 1, ?_⟩
    intro β G hG
    by_cases hk : 2 ≤ k
    · exact SunflowerBound.exists_sunflower_of_pos hn hk hG.1 (by omega)
    · have hpos : 0 < G.ncard := by omega
      interval_cases k
      · exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, isSunflower_empty⟩
      · obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
        exact ⟨{A}, Set.singleton_subset_iff.mpr hA,
          Set.ncard_singleton _, isSunflower_singleton _⟩
  exact Nat.sInf_mem hnonempty F hF

/-- At positive uniformity, comparison with `f` is exactly the forcing property. -/
theorem f_le_iff_forces {n k m : ℕ} (hn : 0 < n) :
    f n k ≤ m ↔ ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
        ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · intro hm α F hF
    exact f_is_threshold hn F ⟨hF.1, hm.trans hF.2⟩
  · intro h
    exact Nat.sInf_le h

/-- A positive number of petals requires a positive threshold. -/
theorem f_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < f n k := by
  by_contra h
  have hz : f n k = 0 := by omega
  obtain ⟨S, hS, hcard, _⟩ := f_is_threshold (k := k) hn (∅ : Set (Set ℕ))
    ⟨by simp, by simp [hz]⟩
  have hSe : S = ∅ := Set.subset_empty_iff.mp hS
  simp only [hSe, Set.ncard_empty] at hcard
  omega

/-- Any nonempty family supplies a one-petal sunflower. -/
theorem f_one_petal {n : ℕ} (hn : 0 < n) : f n 1 = 1 := by
  apply Nat.le_antisymm _ (f_pos hn Nat.one_pos)
  apply (f_le_iff_forces hn).2
  intro α F hF
  obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.ncard ≠ 0)
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton _,
    isSunflower_singleton _⟩

/-- Any two distinct sets form a two-petal sunflower. -/
theorem f_two_petals {n : ℕ} (hn : 0 < n) : f n 2 = 2 := by
  apply Nat.le_antisymm
  · apply (f_le_iff_forces hn).2
    intro α F hF
    have hpos : 0 < F.ncard := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      (Set.one_lt_ncard (Set.finite_of_ncard_pos hpos)).mp (by omega)
    refine ⟨{A, B}, by simp [Set.pair_subset_iff, hA, hB], Set.ncard_pair hAB,
      A ∩ B, ?_⟩
    intro C hC D hD hCD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact (hCD rfl).elim
    · rfl
    · exact Set.inter_comm _ _
    · exact (hCD rfl).elim
  · by_contra h
    have hle : f n 2 ≤ 1 := by omega
    let A : Set (Fin n) := Set.univ
    obtain ⟨S, hS, hcard, _⟩ := f_is_threshold hn {A}
      ⟨by simp [A], by simpa using hle⟩
    have hbound := Set.ncard_le_ncard hS (Set.finite_singleton A)
    simp [hcard] at hbound

/-- A family of singleton sets is already a sunflower. -/
theorem f_one_uniform (k : ℕ) : f 1 k = k := by
  apply Nat.le_antisymm
  · apply (f_le_iff_forces Nat.one_pos).2
    intro α F hF
    obtain ⟨S, hSF, hcard⟩ := Set.exists_subset_card_eq hF.2
    refine ⟨S, hSF, hcard, ∅, ?_⟩
    intro A hA B hB hAB
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hF.1 A (hSF hA))
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hF.1 B (hSF hB))
    have hab : a ≠ b := by
      intro hab
      exact hAB (hab ▸ rfl)
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hxa hxb
    exact hab (hxa.symm.trans hxb)
  · let F : Set (Set (Fin (f 1 k))) := Set.range (fun i => ({i} : Set (Fin (f 1 k))))
    have hcard : F.ncard = f 1 k := by
      rw [Set.ncard_range_of_injective Set.singleton_injective]
      simp
    obtain ⟨S, hSF, hScard, _⟩ := f_is_threshold Nat.one_pos F ⟨by
      rintro A ⟨i, rfl⟩
      exact Set.ncard_singleton _, hcard.ge⟩
    have hbound := Set.ncard_le_ncard hSF (Set.finite_range _)
    omega

/-- The claimed exponential form holds for zero, one, and two petals. -/
theorem bound_small_petals {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2) :
    f n k < (k + 1) ^ n := by
  have heq : f n k = k := by
    interval_cases k
    · exact f_zero_petals n
    · exact f_one_petal hn
    · exact f_two_petals hn
  rw [heq]
  exact (Nat.lt_succ_self k).trans_le (le_self_pow₀ (by omega) hn.ne')

/-- Uniformity one forces any proposed exponential base to exceed the petal count. -/
theorem constants_must_exceed_petals (c : ℕ → ℕ)
    (h : ∀ n k, 0 < n → f n k < (c k) ^ n) : ∀ k, k < c k := by
  intro k
  simpa only [f_one_uniform, pow_one] using h 1 k Nat.one_pos

/-- A threshold below `f` has a genuine finite counterfamily at positive rank. -/
theorem counterfamily_iff {n k m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    m < f n k ↔ ∃ (α : Type) (F : Set (Set α)),
      F.Finite ∧ (∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard ∧
        ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · intro h
    classical
    by_contra hno
    apply (not_le_of_gt h)
    apply (f_le_iff_forces hn).2
    intro α F hF
    by_contra hsun
    exact hno ⟨α, F, Set.finite_of_ncard_pos (hm.trans_le hF.2),
      hF.1, hF.2, hsun⟩
  · rintro ⟨α, F, _, hsize, hcard, hno⟩
    by_contra h
    apply hno
    exact f_is_threshold hn F ⟨hsize, (Nat.le_of_not_gt h).trans hcard⟩

/-- The threshold minus one is attained by a finite sunflower-free family. -/
theorem exists_extremal_counterfamily {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∃ (α : Type) (F : Set (Set α)),
      F.Finite ∧ (∀ A ∈ F, A.ncard = n) ∧ F.ncard + 1 = f n k ∧
        ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hfpos := f_pos hn hk
  by_cases hf : f n k = 1
  · refine ⟨ℕ, ∅, Set.finite_empty, by simp, by simpa using hf.symm, ?_⟩
    rintro ⟨S, hS, hcard, _⟩
    have hSe : S = ∅ := Set.subset_empty_iff.mp hS
    simp only [hSe, Set.ncard_empty] at hcard
    omega
  · have hpredpos : 0 < f n k - 1 := by omega
    have hpred : f n k - 1 < f n k := by omega
    obtain ⟨α, F, hfin, hsize, hcard, hno⟩ :=
      (counterfamily_iff hn hpredpos).mp hpred
    have hupper : F.ncard < f n k := by
      by_contra h
      exact hno (f_is_threshold hn F ⟨hsize, Nat.le_of_not_gt h⟩)
    exact ⟨α, F, hfin, hsize, by omega, hno⟩

/-- Choosing the bases separately for each petal count is equivalent to choosing a function. -/
theorem exponential_iff_pointwise :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k) ^ n) ↔
      ∀ k, ∃ C : ℕ, ∀ n, 0 < n → f n k < C ^ n := by
  constructor
  · rintro ⟨c, hc⟩ k
    exact ⟨c k, fun n hn => hc n k hn⟩
  · intro h
    classical
    choose c hc using h
    exact ⟨c, fun n k hn => hc k n hn⟩

/-- Failure of the conjectured bound must occur at one fixed petal count. -/
theorem not_exponential_iff_unbounded :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k) ^ n) ↔
      ∃ k, 3 ≤ k ∧ ∀ C : ℕ, ∃ n, 0 < n ∧ C ^ n ≤ f n k := by
  classical
  rw [exponential_iff_pointwise]
  push Not
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra h
    have hsmall : k ≤ 2 := by omega
    obtain ⟨n, hn, hbound⟩ := hk (k + 1)
    exact (not_lt_of_ge hbound) (bound_small_petals hn hsmall)
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- An equivalent disproof criterion using only finite uniform families. -/
theorem not_exponential_iff_counterfamilies :
    (¬ ∃ c : ℕ → ℕ, ∀ n k, 0 < n → f n k < (c k) ^ n) ↔
      ∃ k, 3 ≤ k ∧ ∀ C : ℕ, ∃ (n : ℕ) (α : Type) (F : Set (Set α)),
        0 < n ∧ F.Finite ∧ (∀ A ∈ F, A.ncard = n) ∧ C ^ n ≤ F.ncard ∧
          ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  constructor
  · intro h
    obtain ⟨k, hk, hbound⟩ := not_exponential_iff_unbounded.mp h
    refine ⟨k, hk, fun C => ?_⟩
    obtain ⟨n, hn, hlarge⟩ := hbound (C + 2)
    have hpow : (C + 1) ^ n < (C + 2) ^ n :=
      Nat.pow_lt_pow_left (by omega) hn.ne'
    have hpos : 0 < (C + 1) ^ n := pow_pos (by omega) _
    obtain ⟨α, F, hfin, hsize, hcard, hno⟩ :=
      (counterfamily_iff hn hpos).mp (hpow.trans_le hlarge)
    exact ⟨n, α, F, hn, hfin, hsize,
      (Nat.pow_le_pow_left (by omega : C ≤ C + 1) n).trans hcard, hno⟩
  · rintro ⟨k, hk, hfamilies⟩ ⟨c, hc⟩
    obtain ⟨n, α, F, hn, _, hsize, hcard, hno⟩ := hfamilies (c k)
    exact hno (f_is_threshold hn F ⟨hsize, (hc n k hn).le.trans hcard⟩)

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
