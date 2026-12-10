import Submission.FrameBase
import Submission.SubdivGood
import Submission.RationalStep

/-! # Realization of rational exponents from the subdivision upper bound

`UpperTransform` is the only input left open: it propagates upper bounds for
all positive powers across one anchored subdivision. The lower bound then
selects the power at which the two bounds give the claimed exponent.
-/

namespace Erdos571
open Asymptotics Filter Fintype SimpleGraph

/-- Every positive power satisfies the upper bound at the frame's own exponent. -/
def Frame.Upper {R U E : Type} [Fintype U] [Fintype E] (P : Frame R U E) : Prop :=
  ∀ t : ℕ, 0 < t →
    (fun n : ℕ ↦ (extremalNumber n (P.power (Fin t)) : ℝ)) =O[atTop]
      (fun n ↦ (n : ℝ) ^ (2 - (card U : ℝ) / card E))

/-- The upper-bound implication to be supplied by the heavy/light theorem. -/
def UpperTransform : Prop :=
  ∀ {R U E : Type} [Fintype R] [Fintype U] [Fintype E] (P : Frame R U E),
    P.Good → 0 < card U → card U ≤ card E → P.Upper → ∀ l : ℕ, (P.subdiv l).Upper

/-- A witness for the arithmetic induction, indexed by its actual nonroot and edge counts. -/
private inductive HasUpperFrame : ℕ → ℕ → Prop where
  | mk {R U E : Type} [Fintype R] [Fintype U] [Fintype E] (P : Frame R U E)
      (good : P.Good) (pos : 0 < card U) (le_edges : card U ≤ card E) (upper : P.Upper) :
      HasUpperFrame (card U) (card E)

private theorem hasUpperFrame_base : HasUpperFrame 2 2 := by
  have upper : Frame.base.Upper := by
    intro t ht
    simpa only [card_bool, Fintype.card_fin, Nat.cast_ofNat] using Frame.base_power_upper t ht
  simpa only [card_bool, Fintype.card_fin] using
    HasUpperFrame.mk Frame.base Frame.base_good (by simp) (by simp) upper

private theorem hasUpperFrame_step (h : UpperTransform) (a b l : ℕ) (hF : HasUpperFrame a b) :
    HasUpperFrame (a + l * b) (a + (l + 1) * b) := by
  cases hF with
  | @mk R U E _ _ _ P hg ha hab upper =>
    have hU : card (Frame.NewU U E l) = card U + l * card E := by
      simp [Frame.NewU, Nat.mul_comm]
    have hE : card (Frame.NewE U E l) = card U + (l + 1) * card E := by
      simp [Frame.NewE, Nat.mul_comm]
    rw [← hU, ← hE]
    refine .mk (P.subdiv l) (hg.subdiv l) ?_ ?_ (h P hg ha hab upper l)
    · rw [hU]
      exact Nat.add_pos_left ha _
    · rw [hU, hE, Nat.succ_mul]
      omega

/-- Closure of frame upper bounds under subdivision suffices for Erdős 571. -/
theorem realization_of_transform (h : UpperTransform) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  obtain ⟨a, b, _, _, hF, hα⟩ := rational_exponent_induction HasUpperFrame hasUpperFrame_base
    (hasUpperFrame_step h) α h₁ h₂
  cases hF with
  | mk P hg ha hab upper =>
    obtain ⟨t, ht, lower⟩ := hg.exists_power_lower ha hab
    let H := P.power (Fin t)
    let e := H.overFinIso rfl
    refine ⟨_, H.overFin rfl, Colorable.of_hom e.symm.toHom (hg.power_isBipartite _), ?_⟩
    simpa only [hα, ← extremalNumber_congr_right e] using (upper t ht).antisymm lower

end Erdos571
