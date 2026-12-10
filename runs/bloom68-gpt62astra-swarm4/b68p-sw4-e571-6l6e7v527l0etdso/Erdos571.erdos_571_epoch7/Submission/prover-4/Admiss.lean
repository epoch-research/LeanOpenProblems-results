import Submission.HeavyPack
import Submission.PathCount

/-! # Truncating a path family by endpoint multiplicity -/

namespace E571

variable {V : Type*}

open Classical in
/-- A length-one frame is determined by its two endpoints. -/
theorem fib_one_le (A : Finset (PFrame V 1)) (x y : V) : (fib A x y).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp₀, hp₁⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hq₀, hq₁⟩ := Finset.mem_filter.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

open Classical in
/-- A bound on a segment fiber, in particular a suffix fiber, passes to any subfamily. -/
theorem fib_seg_le_of_subset {j F a l : ℕ} {hh : a + l ≤ j} {A B : Finset (PFrame V j)}
    (hBA : B ⊆ A) {x y : V} (hb : (fib (A.image (seg a l hh)) x y).card ≤ F) :
    (fib (B.image (seg a l hh)) x y).card ≤ F := by
  classical
  apply le_trans _ hb
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image hBA))

open Classical in
/-- Retain precisely the paths whose endpoint fiber has size at most the packing threshold.
Every discarded path has rich endpoints, and its family's suffix fibers remain bounded. -/
theorem truncate_paths {G : SimpleGraph V} {j F M : ℕ} (hj : 2 ≤ j) (A : Finset (PFrame V j))
    (hsp : ∀ p ∈ A, IsSP G p)
    (hseg : ∀ a l, ∀ (hh : a + l ≤ j), 0 < l → l < j → ∀ x y,
      (fib (A.image (seg a l hh)) x y).card ≤ F) :
    ∃ T : Finset (PFrame V j), T ⊆ A ∧ (∀ x y, (fib T x y).card ≤ (j + 1)^2 * F^2 * M) ∧
      (∀ p ∈ A \ T, IsSP G p ∧ RichPair G j M (p 0) (p (Fin.last j))) ∧
      (∀ x y, (fib ((A \ T).image (seg 1 (j - 1) (by omega))) x y).card ≤ F) := by
  classical
  let K := (j + 1)^2 * F^2 * M
  let T := A.filter (fun p => (fib A (p 0) (p (Fin.last j))).card ≤ K)
  have hTA : T ⊆ A := Finset.filter_subset _ _
  refine ⟨T, hTA, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : (fib T x y).Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨hpT, hx, hy⟩ := Finset.mem_filter.mp hp
      have hK := (Finset.mem_filter.mp hpT).2
      calc
        (fib T x y).card ≤ (fib A x y).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hTA)
        _ ≤ K := by simpa only [hx, hy] using hK
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · intro p hp
    obtain ⟨hpA, hpT⟩ := Finset.mem_sdiff.mp hp
    let B := fib A (p 0) (p (Fin.last j))
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hlarge : K < B.card := lt_of_not_ge (fun h => hpT (Finset.mem_filter.mpr ⟨hpA, h⟩))
    refine ⟨hsp p hpA, richPair_of_card_gt (F := F) hj B ?_ ?_ ?_ hlarge⟩
    · intro q hq
      obtain ⟨hqA, hx, hy⟩ := Finset.mem_filter.mp hq
      exact ⟨hsp q hqA, hx, hy⟩
    · intro l h₀ hl v
      exact fib_seg_le_of_subset hBA (hseg 0 l (by omega) h₀ hl _ v)
    · intro l h₀ hl v
      exact fib_seg_le_of_subset hBA (hseg l (j - l) (by omega) (by omega) (by omega) v _)
  · intro x y
    exact fib_seg_le_of_subset Finset.sdiff_subset
      (hseg 1 (j - 1) (by omega) (by omega) (by omega) x y)

end E571
