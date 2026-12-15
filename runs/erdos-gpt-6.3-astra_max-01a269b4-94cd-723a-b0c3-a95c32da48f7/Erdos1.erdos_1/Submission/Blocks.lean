import Submission.Walk

/-!
# Combining the trees

Use block diagonal sums, with successive heights 2, 4, 8, .... The last active
block dominates the sum of all earlier heights. Thus we can rule out all
nonzero ternary vectors by appending just one row. Meanwhile the determinants
multiply, so we can save an arbitrarily large factor.
-/

open Matrix

namespace Erdos1

private lemma det_step {d e x y : ℤ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (h : (k + 3 : ℤ) * x ≤ 3 * d) (g : 4 * y ≤ 3 * e) :
    (↑(k + 1) + 3 : ℤ) * (x * y) ≤ 3 * (d * e) := by
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right h hy
  have h₂ := mul_le_mul_of_nonneg_left g hd
  have h₃ : (0 : ℤ) ≤ k * (x * y) := mul_nonneg (Int.natCast_nonneg k) (mul_nonneg hx hy)
  linarith

private lemma blocks (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (w : I → ℤ),
      A.det ≠ 0 ∧ (k + 3 : ℤ) * |A.det| ≤ 3 * 2 ^ Fintype.card I ∧
      (∀ i, |w i| ≤ 1) ∧
      ∀ x : I → ℤ, (∀ i, |(A *ᵥ x) i| ≤ 1) →
        |w ⬝ᵥ (A *ᵥ x)| ≤ 2 ^ (k + 1) - 2 ∧ (x ≠ 0 → 2 ≤ |w ⬝ᵥ (A *ᵥ x)|) := by
  induction k with
  | zero =>
    refine ⟨Empty, inferInstance, inferInstance, 1, 0, by simp, by simp, by simp, ?_⟩
    intro x _
    have e : x = 0 := Subsingleton.elim _ _
    simp [e]
  | succ k ih =>
    obtain ⟨I, _, _, A, w, ha, hda, hw, hA⟩ := ih
    obtain ⟨J, _, _, B, v, hb, hdb, hv, hB⟩ :=
      Tree.exists_block (2 ^ (k + 1)) (by positivity)
    refine ⟨I ⊕ J, inferInstance, inferInstance, fromBlocks A 0 0 B, Sum.elim w v, ?_, ?_, ?_, ?_⟩
    · rw [det_fromBlocks_zero₂₁]
      exact mul_ne_zero ha hb
    · rw [det_fromBlocks_zero₂₁, abs_mul, Fintype.card_sum, pow_add]
      exact det_step (abs_nonneg _) (abs_nonneg _) (by positivity) hda hdb
    · rintro (i | j)
      · exact hw i
      · exact hv j
    · intro x hx
      simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at hx ⊢
      rw [sumElim_dotProduct_sumElim, pow_succ _ (k + 1)]
      let l := x ∘ Sum.inl (β := J)
      let r := x ∘ Sum.inr (α := I)
      obtain ⟨hl, hn⟩ := hA l (fun i => hx (.inl i))
      change |w ⬝ᵥ (A *ᵥ l) + v ⬝ᵥ (B *ᵥ r)| ≤ _ ∧
        (x ≠ 0 → 2 ≤ |w ⬝ᵥ (A *ᵥ l) + v ⬝ᵥ (B *ᵥ r)|)
      by_cases hr : r = 0
      · rw [hr, mulVec_zero, dotProduct_zero, add_zero]
        refine ⟨by linarith [abs_nonneg (w ⬝ᵥ (A *ᵥ l))], ?_⟩
        intro hx'
        apply hn
        intro hz
        apply hx'
        ext i
        cases i with
        | inl i => exact congrFun hz i
        | inr i => exact congrFun hr i
      · have he := hB r hr (fun j => hx (.inr j))
        have e := abs_sub (w ⬝ᵥ (A *ᵥ l) + v ⬝ᵥ (B *ᵥ r)) (w ⬝ᵥ (A *ᵥ l))
        rw [add_sub_cancel_left] at e
        exact ⟨by linarith [abs_add_le (w ⬝ᵥ (A *ᵥ l)) (v ⬝ᵥ (B *ᵥ r))], fun _ => by linarith⟩

/-- The augmented lattice contains no nonzero vector of sup norm ≤ 1. -/
def Avoids {I : Type} [Fintype I] (A : Matrix I I ℤ) (w : I → ℤ) : Prop :=
  ∀ x : I → ℤ, (∀ i, |(A *ᵥ x) i| ≤ 1) → |w ⬝ᵥ (A *ᵥ x)| ≤ 1 → x = 0

theorem small_lattice (r : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (w : I → ℤ),
      A.det ≠ 0 ∧ (r : ℤ) * |A.det| ≤ 2 ^ Fintype.card I ∧ (∀ i, |w i| ≤ 1) ∧ Avoids A w := by
  obtain ⟨I, f, d, A, w, ha, hd, hw, hs⟩ := blocks (3 * r)
  refine ⟨I, f, d, A, w, ha, ?_, hw, ?_⟩
  · push_cast at hd
    linarith [abs_nonneg A.det]
  · intro x hx h
    by_contra hn
    exact (show (1 : ℤ) < 2 by decide).not_ge (le_trans (hs x hx |>.2 hn) h)

end Erdos1
