import Submission.FiniteSunflower
import Submission.ExactCases

/-!
# Positive-rank lower bound and remaining finite cases

Explicit uniform families give `k ≤ Erdos20.f n k` for positive rank.
Combined with the exact small-petal cases, the finite-ground reformulation
needs bounds only for petal counts at least three.  The zero-rank
counterexample is also recorded.

The resulting equivalence is a reduction, not a proof or disproof of the
still-unproved Erdős 20 statement.
-/

namespace Erdos20LowerBound

open Set

/-- The same n-point core with a distinct extra point. -/
def petal (n i : ℕ) : Set (Fin n ⊕ ℕ) :=
  (↑(insert (Sum.inr i) (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ ℕ))) : Set _)

theorem petal_ncard (n i : ℕ) : (petal n i).ncard = n + 1 := by
  classical
  change (↑(insert (Sum.inr i)
    (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ ℕ))) : Set (Fin n ⊕ ℕ)).ncard = n + 1
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_iff.mpr Sum.inl_injective.injOn]
  simp

theorem petal_injective (n : ℕ) : Function.Injective (petal n) := by
  intro i j hij
  have hi : Sum.inr i ∈ petal n i := by simp [petal]
  rw [hij] at hi
  simpa [petal] using hi

def family (n m : ℕ) : Set (Set (Fin n ⊕ ℕ)) :=
  Set.range (fun i : Fin m => petal n (i : ℕ))

theorem family_ncard (n m : ℕ) : (family n m).ncard = m := by
  have hinj : Function.Injective (fun i : Fin m => petal n (i : ℕ)) := by
    intro i j h
    exact Fin.ext (petal_injective n h)
  simpa [family] using Set.ncard_range_of_injective hinj

theorem threshold_ge_k {n k m : ℕ} (ht : Erdos20Analysis.Threshold (n + 1) k m) : k ≤ m := by
  let F := family n m
  have hcard : F.ncard = m := family_ncard n m
  have hfinite : F.Finite := Set.finite_range _
  have hunif : ∀ A ∈ F, A.ncard = n + 1 := by
    rintro A ⟨i, rfl⟩
    exact petal_ncard n i
  obtain ⟨S, hSF, hS, _⟩ := ht F ⟨hunif, by rw [hcard]⟩
  have hle := Set.ncard_le_ncard hSF hfinite
  rwa [hS, hcard] at hle

theorem k_le_f (n k : ℕ) (hn : 0 < n) : k ≤ Erdos20.f n k := by
  cases n with
  | zero => omega
  | succ n =>
    exact threshold_ge_k (Erdos20FiniteLemma.f_is_threshold (n + 1) k (by omega))

/-- The n=1 case alone forces any putative natural constant c_k to exceed k. -/
theorem constant_exceeds_petal_count (c : ℕ → ℕ)
    (hc : ∀ n k, 0 < n → Erdos20.f n k < (c k) ^ n) :
    ∀ k, k < c k := by
  intro k
  simpa [Erdos20Analysis.f_rank_one] using hc 1 k (by decide)

/-- At rank zero a finite-ground restriction gives a false sense of safety:
    threshold 2 works there, but fails for infinite petals on ℕ. -/
theorem zero_rank_finite_reduction_fails (k : ℕ) (hk : 3 ≤ k) :
    Erdos20Analysis.FiniteThreshold 0 k 2 ∧ ¬ Erdos20Analysis.Threshold 0 k 2 := by
  constructor
  · simpa [Erdos20FiniteLemma.erdosRadoBound] using
      Erdos20FiniteLemma.finite_threshold_bound 0 k
  · exact Erdos20Analysis.no_zero_rank_threshold hk 2

/-- After removing trivial petal counts, the target is exactly the finite
    sunflower conjecture for each k ≥ 3. -/
theorem target_iff_hard_finite_cases :
    (∃ c : ℕ → ℕ, ∀ n k, 0 < n → Erdos20.f n k < (c k) ^ n) ↔
    (∀ k, 3 ≤ k → ∃ b : ℕ, 0 < b ∧ ∀ n, 0 < n →
      Erdos20Analysis.FiniteThreshold n k (b ^ n)) := by
  constructor
  · intro h
    obtain ⟨b, hbpos, hb⟩ := Erdos20FiniteLemma.target_iff_finite_sunflower_conjecture.mp h
    intro k hk
    exact ⟨b k, hbpos k, fun n hn => hb n k hn⟩
  · intro h
    classical
    let b : ℕ → ℕ := fun k => if hk : 3 ≤ k then Classical.choose (h k hk) else k + 1
    have hbpos : ∀ k, 0 < b k := by
      intro k
      by_cases hk : 3 ≤ k
      · simpa [b, hk] using (Classical.choose_spec (h k hk)).1
      · simp [b, hk]
    have hb : ∀ n k, 0 < n → Erdos20Analysis.FiniteThreshold n k ((b k) ^ n) := by
      intro n k hn
      by_cases hk : 3 ≤ k
      · simpa [b, hk] using (Classical.choose_spec (h k hk)).2 n hn
      · have hkle : k ≤ 2 := by omega
        have hle : Erdos20.f n k ≤ (k + 1) ^ n :=
          (Erdos20Analysis.exponential_for_k_le_two n k hn hkle).le
        have ht : Erdos20Analysis.Threshold n k ((k + 1) ^ n) :=
          (Erdos20FiniteLemma.threshold_iff_ge_f n k ((k + 1) ^ n) hn).2 hle
        simpa [b, hk] using Erdos20Analysis.threshold_implies_finite ht
    exact Erdos20FiniteLemma.target_iff_finite_sunflower_conjecture.mpr ⟨b, hbpos, hb⟩

end Erdos20LowerBound
