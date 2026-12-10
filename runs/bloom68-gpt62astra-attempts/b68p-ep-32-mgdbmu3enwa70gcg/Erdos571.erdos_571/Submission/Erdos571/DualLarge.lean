import Submission.Erdos571.DualLargeRouting

/-! # The large-moment branch of direct-pole transfer

`large_branch` uses `s` private vertices on each central route (edge length
`s+1`). The constant is uniform in the host, with no degree, density,
connectivity or nonemptiness hypothesis. -/
namespace E571Work.Dual
noncomputable section
open scoped Classical
variable {U E : Type} [Fintype U] [Fintype E]

/-- Two for the side restriction, then the ordered role-pair and packing
union bounds. The two spare roles allow frames of any size. -/
def Large.threshold (U E : Type) [Fintype U] [Fintype E] (s b : ℕ) : ℝ :=
  2 * ((Fintype.card (U ⊕ Bool) : ℝ)^2 * (1 + (Large.packSize U E s b : ℝ)^2))

lemma Large.threshold_pos (s b : ℕ) : 0 < Large.threshold U E s b := by
  have hm : 0 < Fintype.card (U ⊕ Bool) := Fintype.card_pos_iff.mpr ⟨.inr true⟩
  unfold Large.threshold; positivity

/-- Explicit-threshold version. In fact the palette need not be finite. -/
theorem fit_dual_of_large (F : Frame U E) {s b B : ℕ} (hs : 1 ≤ s)
    {V M : Type} [Fintype V] (H : Host V M) (hb : Bounded H b B) (hf : WalkFormula H)
    (hw : Large.threshold U E s b * TotalBad H (s+1) < W H (s+1)) : Fit (dual F s) H := by
  obtain ⟨P,Q,p,hP,hm,hc⟩ := Large.select_poles H (U ⊕ Bool) s (Large.packSize U E s b) hf hw
  obtain ⟨S⟩ := Large.skeleton_of_halves F H hs p hP hm hc
  exact Large.fit_of_skeleton hb S

/-- Large cyclic moment relative to the total incompatible-pair count forces
a clean, side-preserving realization of the dual. -/
theorem large_branch (F : Frame U E) (s : ℕ) (hs : 1 ≤ s) (b B : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {V M : Type} [Fintype V] [Fintype M] (H : Host V M),
      Bounded H b B → WalkFormula H → R * TotalBad H (s+1) < W H (s+1) → Fit (dual F s) H := by
  refine ⟨Large.threshold U E s b, Large.threshold_pos s b, ?_⟩
  intro V M _ _ H hb hf hw
  exact fit_dual_of_large F hs H hb hf hw

end
end E571Work.Dual
