import Submission.Upper.NegligibilityCongruence
import Submission.Upper.NegligibilityStep

/-!
# Unconditional negligibility of the universal two-apex subdivisions

At each length the completion constants are chosen before the new threshold.
A finite threshold-extension induction fixes all smaller values and retains
their estimates. No negligibility or length-completion oracle is assumed.
-/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper
open Finset Function SimpleGraph

/-- Construct thresholds through any finite initial interval. -/
theorem universal_thresholds (ell m K T : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (b : ℕ) (hb : b ≤ ell) :
    ∃ (C : ℕ → ℕ) (d₀ : ℕ), 1 ≤ C 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → (∀ v, G.degree v ≤ K * d) → (universalGraph ell m).Free G →
        ∀ j, 2 ≤ j → j ≤ b → T * heavyCount G C j ≤ n * d ^ j := by
  classical
  induction b with
  | zero =>
    refine ⟨fun _ => 1, 0, le_rfl, ?_⟩
    intro n G _ d hd hdeg hfree j hj hjb
    omega
  | succ b ih =>
    obtain ⟨C, d₀, hC, hbound⟩ := ih (by omega)
    by_cases hj : 2 ≤ b + 1
    · obtain ⟨Q, d₁, step⟩ := heavy_length_bound K T (C b + 1) (b + 1) ell m
        hK hT (by omega) hj hb hm
      let L := (b * FPath.collisionConstant C (b + 1)) * (Q - 1) + 1
      let D := Function.update C (b + 1) L
      have hfix (i : ℕ) (hi : i < b + 1) : D i = C i := by
        simp only [D, Function.update_of_ne (show i ≠ b + 1 by omega)]
      have hD : 1 ≤ D 1 := by rw [hfix 1 (by omega)]; exact hC
      refine ⟨D, max d₀ d₁, hD, ?_⟩
      intro n G _ d hd hdeg hfree j hj2 hjb
      by_cases hlast : j = b + 1
      · subst j
        apply step D ?_ ?_ n G d ((le_max_right _ _).trans hd) hdeg hfree
        · simpa only [Nat.add_sub_cancel, hfix b (by omega)] using Nat.le_succ (C b)
        · rw [FPath.collisionConstant_congr (b + 1) hfix]
          simp only [D, Function.update_self, Nat.add_sub_cancel]
          exact Nat.le_succ _
      · have hjb' : j ≤ b := by omega
        rw [heavyCount_congr G j (fun i hi => hfix i (by omega))]
        exact hbound n G d ((le_max_left _ _).trans hd) hdeg hfree j hj2 hjb'
    · refine ⟨C, d₀, hC, ?_⟩
      intro n G _ d hd hdeg hfree j hj2 hjb
      omega

/-- Every positive-size universal graph has negligible heavy paths at every
relevant length. This includes `ell=0,1`, where the condition is vacuous. -/
theorem universalGraph_pathNegligible (ell m : ℕ) (hm : 1 ≤ m) :
    PathNegligible (universalGraph ell m) ell := by
  intro K T hK hT
  obtain ⟨C, d₀, hC, hbound⟩ := universal_thresholds ell m K T hm hK hT ell le_rfl
  exact ⟨C, d₀, hC, fun n G _ d hd hdeg hfree =>
    hbound n G d hd (fun v => (hdeg v).2) hfree⟩

/-- Excluding a subgraph excludes every graph containing it. Consequently
negligibility passes from the larger universal target to the smaller target. -/
theorem PathNegligible.of_isContained {V W : Type*} {F : SimpleGraph V}
    {H : SimpleGraph W} {ell : ℕ} (hH : PathNegligible H ell) (hFH : F ⊑ H) :
    PathNegligible F ell := by
  intro K T hK hT
  obtain ⟨C, d₀, hC, hbound⟩ := hH K T hK hT
  refine ⟨C, d₀, hC, ?_⟩
  intro n G _ d hd hdeg hfree
  exact hbound n G d hd hdeg (fun hHG => hfree (hFH.trans hHG))

/-- Ready-to-use negligibility for any actual subgraph of a universal target. -/
theorem pathNegligible_of_universal {V : Type*} (F : SimpleGraph V)
    (ell m : ℕ) (hm : 1 ≤ m) (hF : F ⊑ universalGraph ell m) : PathNegligible F ell :=
  (universalGraph_pathNegligible ell m hm).of_isContained hF

end Erdos571.Upper
