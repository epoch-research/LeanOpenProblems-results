import Submission.UpperGeometry

/-!
# A polygon certificate purely in terms of ordered determinant signs

The labels here are in *boundary order*, not necessarily in increasing order of any
projection. At vertex `i`, the chord joining its two cyclic neighbors separates `i`
strictly from every non-neighbor, with the neighbors on the chord itself.
-/

open EuclideanGeometry Erdos107.Lower

namespace Erdos107.Upper

/-- Linear part of the affine functional `turn a b`. -/
noncomputable def chordNormal (a b : ℝ²) : ℝ² →ₗ[ℝ] ℝ :=
  (b 0 - a 0) • coord 1 - (b 1 - a 1) • coord 0

lemma chordNormal_sub (a b p q : ℝ²) :
    chordNormal a b q - chordNormal a b p = turn a b q - turn a b p := by
  unfold turn
  change ((b 0 - a 0) * q 1 - (b 1 - a 1) * q 0) - ((b 0 - a 0) * p 1 - (b 1 - a 1) * p 0) = _
  ring

private def Cyclic {n : ℕ} (i j k : Fin n) := i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

private lemma neighbors {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ a b, Cyclic a i b ∧ ∀ j, j ≠ i → j ≠ a → j ≠ b → Cyclic a b j := by
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n-1, by omega⟩
  by_cases hi : i.val = 0
  · refine ⟨last, ⟨1, by omega⟩, ?_, ?_⟩
    · right; left; change i.val < 1 ∧ 1 < n-1; omega
    · intro j hj hja hjb
      right; left; change 1 < j.val ∧ j.val < n-1
      simp only [ne_eq, Fin.ext_iff, last] at hj hja hjb
      omega
  by_cases hl : i.val = n-1
  · refine ⟨⟨n-2, by omega⟩, first, ?_, ?_⟩
    · right; right; change 0 < n-2 ∧ n-2 < i.val; omega
    · intro j hj hja hjb
      right; left; change 0 < j.val ∧ j.val < n-2
      simp only [ne_eq, Fin.ext_iff, first] at hj hja hjb
      omega
  · refine ⟨⟨i.val-1, by omega⟩, ⟨i.val+1, by omega⟩, ?_, ?_⟩
    · left; change i.val-1 < i.val ∧ i.val < i.val+1; omega
    · intro j hj hja hjb
      unfold Cyclic
      simp only [Fin.lt_def]
      simp only [ne_eq, Fin.ext_iff] at hj hja hjb
      omega

/-- Strictly one-signed determinants in the given cyclic ordering expose every label.
Take `σ = 1` for counterclockwise or `σ = -1` for clockwise. -/
theorem exposes_of_ordered_turns {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²) {σ : ℝ}
    (ht : ∀ ⦃i j k⦄, i < j → j < k → 0 < σ * turn (p i) (p j) (p k)) (i : Fin n) :
    ∃ f : ℝ² →ₗ[ℝ] ℝ, ∀ j ≠ i, f (p i) < f (p j) := by
  have cyc {u v w : Fin n} (h : Cyclic u v w) : 0 < σ * turn (p u) (p v) (p w) := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact ht a b
    · rw [← turn_rotate]; exact ht a b
    · rw [turn_rotate (p w)]; exact ht a b
  obtain ⟨a, b, hab, hab'⟩ := neighbors hn i
  have hi : σ * turn (p a) (p b) (p i) < 0 := by
    rw [turn_swap, mul_neg, neg_lt_zero]; exact cyc hab
  refine ⟨σ • chordNormal (p a) (p b), ?_⟩
  intro j hj
  have hother : 0 ≤ σ * turn (p a) (p b) (p j) := by
    rcases eq_or_ne j a with rfl | hja
    · simp [turn]
    rcases eq_or_ne j b with rfl | hjb
    · simp [turn, mul_comm]
    exact (cyc (hab' j hj hja hjb)).le
  change σ * chordNormal (p a) (p b) (p i) < σ * chordNormal (p a) (p b) (p j)
  have h := congrArg (σ * ·) (chordNormal_sub (p a) (p b) (p i) (p j))
  linarith only [hi, hother, h]

/-- Signs alone suffice: the labels need not be known injective or monotone in `x`,
and no condition is needed on the rest of `pts`. -/
theorem hasConvexNGon_of_ordered_turns {n : ℕ} (hn : 3 ≤ n) {pts : Set ℝ²} (p : Fin n → ℝ²)
    (hp : ∀ i, p i ∈ pts) {σ : ℝ}
    (ht : ∀ ⦃i j k⦄, i < j → j < k → 0 < σ * turn (p i) (p j) (p k)) : HasConvexNGon n pts := by
  classical
  have sep := exposes_of_ordered_turns hn p ht
  have hinj : Function.Injective p := by
    intro i j he
    obtain ⟨f, h⟩ := sep i
    by_contra hne
    exact (h j (Ne.symm hne)).ne (congrArg f he)
  refine ⟨Finset.univ.image p, by simp [Finset.card_image_of_injective _ hinj], ?_, ?_⟩
  · intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp j
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨f, h⟩ := sep i
    apply notMem_convexHull_of_exposes (f := f)
    intro z hz hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact h j (fun e => hne (congrArg p e))

end Erdos107.Upper
