import Submission.Proof.Work.RQERankLocus
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.SecantRealRank

/-! # Uniform real projection dictionaries for linear sections

The real quantifiers range over the *points*. The finite input-set code and
the hyperplane normal are both free parameters in one integer formula. Thus
the output format can be chosen before either the support or its section.
-/

namespace Erdos1083.SecantRealData

open RQE RealRank MvPolynomial

noncomputable section
universe u v

variable (N : Type*) [Fintype N] (b : ℕ)



private def sections (v : (Slots N b ⊕ N) ⊕ N → ℝ) : Prop :=
  v ∘ Sum.inr ∈ fiberSet (universal N b) (fun i => v (.inl (.inl i))) ∩
    hyperplane (fun i => v (.inl (.inr i)))

private theorem semialgebraic_sections : Semialgebraic (Int.castRingHom ℝ) (sections N b) := by
  let g := Int.castRingHom ℝ
  apply Semialgebraic.and
  · let sel : Slots N b ⊕ N → (Slots N b ⊕ N) ⊕ N := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    apply ((semialgebraic_universal N b).reindex g sel).congr g
    intro v
    apply iff_of_eq (congrArg (universal N b) ?_)
    funext i; cases i <;> rfl
  · apply (Semialgebraic.poly_eq g (∑ i : N,
      (X (.inl (.inr i)) * X (.inr i) : MvPolynomial ((Slots N b ⊕ N) ⊕ N) ℤ)) 0).congr g
    intro v
    change (eval₂Hom g v (∑ i : N, _) = eval₂Hom g v 0) ↔ (∑ i : N, v (.inl (.inr i)) * v (.inr i)) = 0
    simp only [map_sum, map_zero, map_mul, eval₂Hom_X']







theorem uniform_section_format :
    ∃ D : ℕ, ∀ (K : Type u) [CommRing K] (h : K →+* ℝ) (Y : Set (N → ℝ)), HasFormat h Y b →
      ∀ (F : Type v) [CommRing F] (f : K →+* F) (g : F →+* ℝ), g.comp f = h →
      ∀ (a : N → F) (J : Finset N),
        HasFormat g (project ((↑) : J → N) (Y ∩ hyperplane (g ∘ a))) D := by
  classical
  let h₀ := Int.castRingHom ℝ
  choose d hd using fun J : Finset N =>
    ((semialgebraic_sections N b).coordinateImage h₀ ((↑) : J → N)).uniform_fiberDictionary h₀
  refine ⟨Finset.univ.sup d,fun K _ h Y hY F _ f g hgf a J => ?_⟩
  obtain ⟨c,hc⟩ := (hasFormat_iff_exists_code h Y b).mp hY
  let params := Sum.elim (f ∘ c) a
  obtain ⟨T,hT⟩ := hd J F (Int.castRingHom F) g (RingHom.ext_int ..) params
  change IsBoundedDictionary g (project ((↑) : J → N)
    (fiberSet (universal N b) (fun i => g (f (c i))) ∩ hyperplane (g ∘ a))) (d J) T at hT
  rw [show (fun i => g (f (c i))) = h ∘ c from funext fun i => RingHom.congr_fun hgf (c i), hc] at hT
  have hle := Finset.le_sup (f := d) (Finset.mem_univ J)
  exact ⟨T,⟨hT.card_le.trans hle,fun p hp => (hT.degree_le p hp).trans hle,hT.controls⟩⟩

end
end Erdos1083.SecantRealData
