import Submission.Erdos571.DualLiftFit

/-! # Dense bounded-load cut forces the direct-pole dual (end of §3)

The loss in thinning windows is independent of the host and of `d`.
The old robust bound is used only on the two retained terminal classes.
No lower bound on the minimum degree, connectivity assumption, or rich
path supply is needed in this step. -/
namespace E571Work.Dual
open Finset
noncomputable section
open scoped Classical

/-- Robust old `Fit` to physical dual `Fit` through a dense cut. The stated
range `0 ≤ δ < 1` needs only its lower bound here. -/
theorem fit_dual_of_cut {U E : Type} [Finite U] (F : Frame U E) {δ : ℝ}
    (hδ : 0 ≤ δ) (hF : Robust F δ) (s b B L : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V M : Type} [Fintype V] [Fintype M] (H : Host V M) {d : ℝ},
      Bounded H b B → 1 ≤ d → (∀ v, (H.G.degree v : ℝ) ≤ K*d) →
      ∀ (P Q : V) (X : Finset (Window V s)), Cut H P Q L X →
        C*d^(1+δ) < X.card → Fit (dual F s) H := by
  let _ := Fintype.ofFinite U
  obtain ⟨A,hA,force⟩ := hF (s+(s+1)*b) L
  let D : ℝ := Lift.loss s b B L
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Lift.loss_pos s b B L
  have hK' : 0 < 2*K := by linarith
  let C := D*A*(2*K)^(1+δ)
  refine ⟨C,mul_pos (mul_pos hD hA) (Real.rpow_pos_of_pos hK' _),?_⟩
  intro V M _ _ H d hb hd hdeg P Q X hX hdense
  have hd' : 0 < d := by linarith
  obtain ⟨Y,hsub,hcount,hi,⟨S⟩⟩ := Lift.prepare hb hX
  have hY := Lift.cut_mono hX hsub
  have hmass : (X.card : ℝ) ≤ D*Y.card := by dsimp only [D]; exact_mod_cast hcount
  have big : A*((2*K)*d)^(1+δ) < Y.card := by
    apply (mul_lt_mul_iff_right₀ hD).mp
    calc D*(A*((2*K)*d)^(1+δ)) = C*d^(1+δ) := by rw [Real.mul_rpow hK'.le hd'.le]; dsimp only [C]; ring
         _ < _ := hdense
         _ ≤ _ := hmass
  have posY : 0 < (Y.card : ℝ) := (mul_pos hA (Real.rpow_pos_of_pos (mul_pos hK' hd') _)).trans big
  have order : (Fintype.card (Lift.Term Y) : ℝ) ≤ (2*K)*d := by
    have h : (Fintype.card (Lift.Term Y) : ℝ) ≤ (H.G.degree P : ℝ) + H.G.degree Q := by
      exact_mod_cast Lift.shadow_order Y hY
    linarith [hdeg P,hdeg Q]
  have edges : (Y.card : ℝ) ≤ Nat.card (Lift.shadow Y H).G.edgeSet := by exact_mod_cast Lift.shadow_edges Y H hi
  apply Lift.fit_of_shadow F hY (card_pos.mp (by exact_mod_cast posY)) S
  apply force _ (Lift.shadow_bounded Y hb hY)
  exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) order (by linarith)) hA.le).trans_lt big).trans_le edges

end
end E571Work.Dual
