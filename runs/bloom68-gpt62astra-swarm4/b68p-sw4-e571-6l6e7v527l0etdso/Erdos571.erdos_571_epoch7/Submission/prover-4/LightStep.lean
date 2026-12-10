import Submission.LightExtract
import Submission.CleanPaths
import Submission.HeavyGadget
/-! # The near-regular host trace lemma for a two-apex subdivision -/
namespace E571
open Classical in
theorem light_step_count (k m K : ℕ) (hk : 0 < k) (hK : 0 < K) :
    ∃ L A : ℕ, 0 < A ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (δ : ℕ), L ≤ δ → (∀v, δ ≤ G.degree v ∧ G.degree v ≤ K*δ) →
      ¬ Nonempty (Routed G k (fun (_ _ : Fin m) => True)) →
      ∃ (S T : Finset V) (B : ↥S → ↥T → Prop), S.card ≤ K*δ ∧ T.card ≤ K*δ ∧ Nonempty (Routed G k B) ∧
        δ^(k+2) ≤ A * Fintype.card V * Fintype.card {z : ↥S × ↥T // B z.1 z.2} := by
  classical
  obtain ⟨F,D0,hs⟩ := clean_paths k m (lossDen k K) (heavy_gadget k m)
  refine ⟨max D0 (2*(k+3)), traceCost k F, by dsimp [traceCost]; positivity, ?_⟩
  intro V _ _ G _ δ hδ hd hno
  obtain ⟨C,hC,hl,hf⟩ := hs G (K*δ) ((le_max_left _ _).trans (hδ.trans (Nat.le_mul_of_pos_left _ hK))) (fun v => (hd v).2) hno
  exact light_extract G k δ K F hk hK ((le_max_right _ _).trans hδ) hd C hC hl
    (fun a l h0 hk' h x y => hf a l h h0 hk' x y)
end E571
