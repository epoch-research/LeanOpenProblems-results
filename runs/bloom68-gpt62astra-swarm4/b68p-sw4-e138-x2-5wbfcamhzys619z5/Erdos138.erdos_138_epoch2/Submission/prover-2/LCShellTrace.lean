import Submission.LCShellGeometry

/-! # Three-value compression for integer quadratic traces

The trace values, not coefficients, are bounded. Bounded natural words that agree
with a real quadratic are uniquely determined by at most three coordinates.
-/

namespace LogCut

open Finset

/-- Every true quadratic word taking values in `{0,…,B}` is in a dictionary
of size `(B+1)^3`, regardless of its length and the real coefficients. -/
theorem shellNatQuadraticDictionary (k B : ℕ) :
    ∃ S : Finset (Fin k → ℕ), S.card ≤ (B+1)^3 ∧
      ∀ w : Fin k → ℕ, (∀ t, w t ≤ B) →
      (∃ a b c : ℝ, ∀ t, (w t : ℝ) = a + (t.val : ℝ)*b + (t.val : ℝ)^2*c) → w ∈ S := by
  classical
  let box (l : ℕ) := Fintype.piFinset (fun _ : Fin l => range (B+1))
  let quadratic (w : Fin k → ℕ) := ∃ a b c : ℝ, ∀ t : Fin k,
    (w t : ℝ) = a + (t.val : ℝ)*b + (t.val : ℝ)^2*c
  let S := (box k).filter quadratic
  have hbox (l : ℕ) : (box l).card = (B+1)^l := by simp [box]
  have hS (w : Fin k → ℕ) (hw : ∀ t, w t ≤ B) (hq : quadratic w) : w ∈ S :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (by have := hw i; omega), hq⟩
  refine ⟨S,?_,hS⟩
  by_cases hk : 3 ≤ k
  · let idx (i : Fin 3) : Fin k := ⟨i.val,i.isLt.trans_le hk⟩
    let f (w : Fin k → ℕ) (i : Fin 3) := w (idx i)
    rw [← hbox 3]
    apply card_le_card_of_injOn f
    · intro w hw
      exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (mem_filter.mp hw).1 (idx i)
    intro u hu v hv huv
    obtain ⟨a,b,c,hu'⟩ := (mem_filter.mp hu).2
    obtain ⟨a',b',c',hv'⟩ := (mem_filter.mp hv).2
    have h (i : Fin 3) : a+(i.val : ℝ)*b+(i.val : ℝ)^2*c = a'+(i.val : ℝ)*b'+(i.val : ℝ)^2*c' :=
      (hu' (idx i)).symm.trans ((congrArg Nat.cast (congrFun huv i)).trans (hv' (idx i)))
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    norm_num at h0 h1 h2
    obtain ⟨rfl,rfl,rfl⟩ : a=a' ∧ b=b' ∧ c=c' := by constructor <;> [linarith; constructor <;> linarith]
    exact funext fun t => Nat.cast_injective (R := ℝ) ((hu' t).trans (hv' t).symm)
  · calc S.card ≤ (box k).card := card_filter_le ..
         _ = (B+1)^k := hbox k
         _ ≤ (B+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)

/-- The energy of an affine vector-valued path is quadratic, with no hypothesis
on the dimension or on the coefficients. -/
theorem shellScore_quadratic {D : ℕ} (x y : Fin D → ℝ) :
    ∃ a b c : ℝ, ∀ t : ℝ, shellScore (fun j => x j + t*y j) = a+t*b+t^2*c := by
  refine ⟨∑ j, (x j)^2, ∑ j, 2*x j*y j, ∑ j, (y j)^2, ?_⟩
  intro t
  have he (j : Fin D) : (x j+t*y j)^2 = (x j)^2 + t*(2*x j*y j) + t^2*(y j)^2 := by ring
  simp only [shellScore, he, sum_add_distrib, ← mul_sum]

/-- Pointwise pairing of words in two finite dictionaries. -/
theorem shellPairDictionary {ι α β : Type*} (X : Finset (ι → α)) (Y : Finset (ι → β)) :
    ∃ S : Finset (ι → α × β), S.card ≤ X.card*Y.card ∧
      ∀ f ∈ X, ∀ g ∈ Y, (fun i => (f i,g i)) ∈ S := by
  classical
  let dec (p : (ι → α) × (ι → β)) (i : ι) := (p.1 i,p.2 i)
  refine ⟨(X ×ˢ Y).image dec,card_image_le.trans (card_product ..).le,?_⟩
  exact fun f hf g hg => mem_image.mpr ⟨(f,g),mem_product.mpr ⟨hf,hg⟩,rfl⟩

end LogCut
