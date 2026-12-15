import Submission.FiniteReduction

/-!
# Exact cases and the zero-rank caveat

The threshold is exactly `k` when `k ≤ 2`, and also at rank one for every
`k`.  This file also records the rank-zero behaviour caused by `Set.ncard`
assigning zero to infinite sets, which motivates the positive-rank hypothesis
in the finite-ground reduction.

These cases do not prove or disprove the general Erdős 20 statement, which
remains unproved.
-/

namespace Erdos20Analysis

open Set

/-- Zero threshold works exactly when a zero-petal sunflower is requested. -/
theorem threshold_zero_iff {n k : ℕ} : Threshold n k 0 ↔ k = 0 := by
  constructor
  · intro h
    let F : Set (Set Unit) := ∅
    obtain ⟨S, hS, hcard, _⟩ := h F ⟨by simp [F], by simp [F]⟩
    have hSempty : S = ∅ := Set.subset_empty_iff.mp hS
    simpa [hSempty] using hcard.symm
  · rintro rfl α F _
    exact ⟨∅, Set.empty_subset _, by simp, isSunflower_empty⟩

theorem f_zero_petal (n : ℕ) : Erdos20.f n 0 = 0 := by
  have h : Threshold n 0 0 := threshold_zero_iff.mpr rfl
  apply Nat.eq_zero_of_le_zero
  rw [f_def]
  exact Nat.sInf_le h

theorem threshold_one_petal (n : ℕ) : Threshold n 1 1 := by
  intro α F hF
  have hFne : F.ncard ≠ 0 := by omega
  obtain ⟨A, hA⟩ := Set.nonempty_of_ncard_ne_zero hFne
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, by simp, isSunflower_singleton A⟩

theorem f_one_petal (n : ℕ) : Erdos20.f n 1 = 1 := by
  have hmem : Threshold n 1 (Erdos20.f n 1) := by
    rw [f_def]
    have hne : {m | Threshold n 1 m}.Nonempty := ⟨1, threshold_one_petal n⟩
    change sInf {m | Threshold n 1 m} ∈ {m | Threshold n 1 m}
    exact Nat.sInf_mem hne
  have hle : Erdos20.f n 1 ≤ 1 := by
    rw [f_def]
    exact Nat.sInf_le (threshold_one_petal n)
  have hne : Erdos20.f n 1 ≠ 0 := by
    intro hf
    have : Threshold n 1 0 := hf ▸ hmem
    have : (1 : ℕ) = 0 := threshold_zero_iff.mp this
    omega
  omega

theorem sunflower_of_ncard_two {α : Type*} {S : Set (Set α)} (h : S.ncard = 2) :
    IsSunflower S := by
  obtain ⟨A, B, hAB, rfl⟩ := Set.ncard_eq_two.mp h
  refine ⟨A ∩ B, ?_⟩
  intro X hX Y hY hXY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp_all [Set.inter_comm]

theorem threshold_two_petal (n : ℕ) : Threshold n 2 2 := by
  intro α F hF
  obtain ⟨S, hSF, hS⟩ := Set.exists_subset_card_eq hF.2
  exact ⟨S, hSF, hS, sunflower_of_ncard_two hS⟩

theorem threshold_ge_two {n m : ℕ} (h : Threshold n 2 m) : 2 ≤ m := by
  let A : Set (Fin n) := Set.univ
  let F : Set (Set (Fin n)) := {A}
  by_contra hm
  have hmunif : ∀ B ∈ F, B.ncard = n := by
    intro B hB
    have : B = A := Set.mem_singleton_iff.mp hB
    subst B
    simp [A]
  have hmF : m ≤ F.ncard := by simp [F]; omega
  obtain ⟨S, hSF, hScard, _⟩ := h F ⟨hmunif, hmF⟩
  have hle := Set.ncard_le_ncard hSF (Set.finite_singleton A)
  simp [F, hScard] at hle

theorem f_two_petal (n : ℕ) : Erdos20.f n 2 = 2 := by
  have hmem : Threshold n 2 (Erdos20.f n 2) := by
    rw [f_def]
    have hne : {m | Threshold n 2 m}.Nonempty := ⟨2, threshold_two_petal n⟩
    change sInf {m | Threshold n 2 m} ∈ {m | Threshold n 2 m}
    exact Nat.sInf_mem hne
  apply Nat.le_antisymm
  · rw [f_def]
    exact Nat.sInf_le (threshold_two_petal n)
  · exact threshold_ge_two hmem

/-- Every family of singletons is a sunflower with empty kernel. -/
theorem rank_one_sunflower {α : Type} {F : Set (Set α)}
    (hF : ∀ A ∈ F, A.ncard = 1) : IsSunflower F := by
  refine ⟨∅, ?_⟩
  intro A hA B hB hAB
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hF A hA)
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hF B hB)
  have hab : a ≠ b := fun h => hAB (congrArg (fun x => ({x} : Set α)) h)
  ext x
  simp [hab]

theorem threshold_rank_one (k : ℕ) : Threshold 1 k k := by
  intro α F hF
  obtain ⟨S, hSF, hS⟩ := Set.exists_subset_card_eq hF.2
  exact ⟨S, hSF, hS, rank_one_sunflower (fun A hA => hF.1 A (hSF hA))⟩

def singletonFamily (m : ℕ) : Set (Set ℕ) :=
  Set.range (fun i : Fin m => ({(i : ℕ)} : Set ℕ))

theorem singletonFamily_ncard (m : ℕ) : (singletonFamily m).ncard = m := by
  have hinj : Function.Injective (fun i : Fin m => ({(i : ℕ)} : Set ℕ)) := by
    intro i j hij
    apply Fin.ext
    exact Set.singleton_injective hij
  simpa [singletonFamily] using Set.ncard_range_of_injective hinj

theorem threshold_rank_one_ge {m k : ℕ} (ht : Threshold 1 k m) : k ≤ m := by
  let F := singletonFamily m
  have hcard : F.ncard = m := singletonFamily_ncard m
  have hfinite : F.Finite := Set.finite_range _
  have hunif : ∀ A ∈ F, A.ncard = 1 := by
    rintro A ⟨i, rfl⟩
    exact Set.ncard_singleton _
  obtain ⟨S, hSF, hS, _⟩ := ht F ⟨hunif, by rw [hcard]⟩
  have hle := Set.ncard_le_ncard hSF hfinite
  rwa [hS, hcard] at hle

theorem f_rank_one (k : ℕ) : Erdos20.f 1 k = k := by
  have hmem : Threshold 1 k (Erdos20.f 1 k) := by
    rw [f_def]
    have hne : {m | Threshold 1 k m}.Nonempty := ⟨k, threshold_rank_one k⟩
    change sInf {m | Threshold 1 k m} ∈ {m | Threshold 1 k m}
    exact Nat.sInf_mem hne
  apply Nat.le_antisymm
  · rw [f_def]
    exact Nat.sInf_le (threshold_rank_one k)
  · exact threshold_rank_one_ge hmem

/-- The target admits explicit constants for zero, one, or two petals. -/
theorem f_eq_k_of_le_two (n k : ℕ) (hk : k ≤ 2) : Erdos20.f n k = k := by
  interval_cases k <;> simp [f_zero_petal, f_one_petal, f_two_petal]

theorem exponential_for_k_le_two (n k : ℕ) (hn : 0 < n) (hk : k ≤ 2) :
    Erdos20.f n k < (k + 1) ^ n := by
  rw [f_eq_k_of_le_two n k hk]
  exact (Nat.lt_succ_self k).trans_le (Nat.le_pow hn)

/-- For positive k the junk value 0 occurs precisely when the set of valid
    thresholds is empty. -/
theorem f_eq_zero_iff_no_threshold {n k : ℕ} (hk : 0 < k) :
    Erdos20.f n k = 0 ↔ ∀ m, ¬ Threshold n k m := by
  rw [f_def, Nat.sInf_eq_zero]
  have hnot : ¬ Threshold n k 0 := by
    intro h
    have := threshold_zero_iff.mp h
    omega
  simp only [Set.mem_ofPred_eq, hnot, false_or]
  constructor
  · intro h m hm
    have : m ∈ ({x | Threshold n k x} : Set ℕ) := hm
    rw [h] at this
    exact this
  · intro h
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact h m

/-- A finite family of arbitrarily many distinct infinite tails of ℕ. -/
def tailFamily (m : ℕ) : Set (Set ℕ) :=
  Set.range (fun i : Fin m => Set.Ici (i : ℕ))

theorem tailFamily_ncard (m : ℕ) : (tailFamily m).ncard = m := by
  have hinj : Function.Injective (fun i : Fin m => Set.Ici (i : ℕ)) := by
    intro i j hij
    apply Fin.ext
    exact Set.Ici_injective hij
  simpa [tailFamily] using Set.ncard_range_of_injective hinj

theorem tailFamily_uniform_zero (m : ℕ) :
    ∀ A ∈ tailFamily m, A.ncard = 0 := by
  rintro A ⟨i, rfl⟩
  exact (Set.Ici_infinite (i : ℕ)).ncard

theorem tailFamily_subset_range (m : ℕ) : tailFamily m ⊆ Set.range (Set.Ici : ℕ → Set ℕ) := by
  rintro A ⟨i, rfl⟩
  exact ⟨i, rfl⟩

/-- Three distinct tails have unequal pairwise intersections, so any sunflower
    inside an arbitrary family of tails has at most two members. -/
theorem sunflower_tails_card_le_two {S : Set (Set ℕ)}
    (hS : S ⊆ Set.range (Set.Ici : ℕ → Set ℕ)) (hsun : IsSunflower S) :
    S.ncard ≤ 2 := by
  by_contra h
  have hlt : 2 < S.ncard := Nat.lt_of_not_ge h
  have hfinite : S.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ := (Set.two_lt_ncard_iff hfinite).mp hlt
  obtain ⟨i, rfl⟩ := hS hA
  obtain ⟨j, rfl⟩ := hS hB
  obtain ⟨l, rfl⟩ := hS hC
  have hij : i ≠ j := fun h => hAB (congrArg Set.Ici h)
  have hil : i ≠ l := fun h => hAC (congrArg Set.Ici h)
  have hjl : j ≠ l := fun h => hBC (congrArg Set.Ici h)
  obtain ⟨K, hK⟩ := hsun
  have h1 : max i j = max i l := by
    apply Set.Ici_injective
    simpa only [Set.Ici_inter_Ici] using (hK hA hB hAB).trans (hK hA hC hAC).symm
  have h2 : max i j = max j l := by
    apply Set.Ici_injective
    simpa only [Set.Ici_inter_Ici] using (hK hA hB hAB).trans (hK hB hC hBC).symm
  omega

theorem no_zero_rank_threshold {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : ¬ Threshold 0 k m := by
  intro ht
  let F := tailFamily m
  have hFc : F.ncard = m := tailFamily_ncard m
  have hFu : ∀ A ∈ F, A.ncard = 0 := tailFamily_uniform_zero m
  obtain ⟨S, hSF, hSk, hsun⟩ := ht F ⟨hFu, by rw [hFc]⟩
  have hSrange := hSF.trans (tailFamily_subset_range m)
  have hle := sunflower_tails_card_le_two hSrange hsun
  omega

theorem f_zero_rank_ge_three {k : ℕ} (hk : 3 ≤ k) : Erdos20.f 0 k = 0 := by
  rw [f_def, Nat.sInf_eq_zero]
  right
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact no_zero_rank_threshold hk m

end Erdos20Analysis
