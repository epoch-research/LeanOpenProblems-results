import Submission.E713.WordInternal
import Submission.E713.WordCross

/-! # Comparing closing colors and squaring the common word

Both comparisons use an independent reference start `s`. Replacing `a` by
`C a` preserves the product law conditional on the roots, since `C` is a
permutation. The two comparisons themselves need not be independent.
-/
namespace E713.Word
open SimpleGraph Round Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D : Steiner V}

def Agree (p : Paired V) := Good G D (p.1,p.2.1) ∧ Good G D (p.1,p.2.2) ∧
    terminal D (walk D p.1 p.2.1) = terminal D (walk D p.1 p.2.2)

/-- The two-start estimate (W), with the restricted end of cross collisions
charged in both orders. -/
lemma compare_bound (hs : Cert G D) (hf : J.Free G) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    prob (fun p ↦ ¬ Agree (G := G) (D := D) p) ≤ 8*((D.holes : ℝ)/size V^2) + 896*((1+(d:ℝ))/size V) := by
  let I (p : Paired V) := ¬ Good G D (p.1,p.2.1)
  let B := Blocked (G := G) (D := D)
  have hI : prob I ≤ 4*((D.holes : ℝ)/size V^2) + 256*((1+(d:ℝ))/size V) :=
    (first_marginal (fun p ↦ ¬ Good G D p)).le.trans (path_bound hs hd)
  have hB : prob B ≤ 192*((1+(d:ℝ))/size V) := blocked_bound hs hd
  have hit (p : Paired V) (hh : ¬ Agree (G := G) (D := D) p) :
      (I p ∨ I (swapStarts p)) ∨ (B p ∨ B (swapStarts p)) := by
    by_cases ha : Good G D (p.1,p.2.1); swap; exact Or.inl (Or.inl ha)
    by_cases hb : Good G D (p.1,p.2.2); swap; exact Or.inl (Or.inr hb)
    have ne := fun he ↦ hh ⟨ha,hb,he⟩
    rcases distinct_clash G D hs hf ha.1 hb.1 (ha.2.trans hb.2.symm) ne with h|h
    · exact Or.inr (Or.inl ⟨hb.1.1,h⟩)
    · exact Or.inr (Or.inr ⟨ha.1.1,h⟩)
  apply (prob_mono hit).trans ((prob_or ..).trans ((add_le_add (prob_or ..) (prob_or ..)).trans _))
  rw [prob_equiv swapStarts I, prob_equiv swapStarts B]; linarith only [hI,hB]

/-- Advance just the first start, leaving the independent reference fixed. -/
def advance : Paired V ≃ Paired V where
  toFun p := (p.1, word D p.1 p.2.1, p.2.2)
  invFun p := (p.1, (word D p.1).symm p.2.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

lemma square_of_agree {h : Roots V} {a s : V} (h₁ : Agree (G := G) (D := D) (h,a,s))
    (h₂ : Agree (G := G) (D := D) (h,word D h a,s)) : word D h (word D h a) = a := by
  have ha := terminal_step D h₁.1.1.1
  have hb := terminal_step D h₂.1.1.1
  rw [h₁.2.2] at ha; rw [h₂.2.2] at hb
  exact hb.symm.trans ((congrArg (D.row (terminal D (walk D h s))) ha.symm).trans (D.row_twice _ _))

theorem square_bound (hs : Cert G D) (hf : J.Free G) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    prob (fun p : Sample V ↦ word D p.1 (word D p.1 p.2) ≠ p.2) ≤
      16*((D.holes : ℝ)/size V^2) + 1792*((1+(d:ℝ))/size V) := by
  let B (p : Paired V) := ¬ Agree (G := G) (D := D) p
  have cap : prob B ≤ _ := compare_bound hs hf hd
  rw [← first_marginal (fun p : Sample V ↦ word D p.1 (word D p.1 p.2) ≠ p.2)]
  apply (prob_mono (Q := fun p ↦ B p ∨ B (advance (D := D) p)) ?_).trans ((prob_or ..).trans _)
  · intro p ne; by_contra! hn; exact ne (square_of_agree (not_not.mp hn.1) (not_not.mp hn.2))
  · rw [prob_equiv (advance (D := D)) B]; linarith only [cap]

end
end E713.Word
