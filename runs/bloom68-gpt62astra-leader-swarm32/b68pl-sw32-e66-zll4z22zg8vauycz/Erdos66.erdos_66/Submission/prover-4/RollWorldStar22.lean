import Submission.RollWorldBudget30
import Submission.RollActual20
import Submission.RollStarOcc22

/-! # All star budgets hold in one scheduled world

At `v`, every non-tiny potentially contributing old epoch lies within two windows of `v`.
Thus *its* tag alphabet and the new endpoint's alphabet obey the budget from the *same*
current round. Both roots of the interaction are charged against the smaller literal
prefix, before transferring to the uniform cutoff for the probability bound.
-/
namespace Erdos66.Roll.World9
open Filter Real Finset Star22
variable {C : ℕ} {pmin : ℕ → ℕ}

/-- No assumptions on the realization other than the two nested, enforceable budgets.
This controls all near and midremote graphs, all keep predicates, both orientations,
and every finite mask testing universe. -/
theorem star_stage22 (w : World9 C pmin) (hs : w.sat (Star22.stageGood Star22.routeCap))
    (ht : w.sat (Budget30.stageGood C)) : ∀ᶠ v in atTop, StarStage w.M v (w.G.width v) := by
  have hnum := Schedule20.mid_star_inputs w.rates
  apply eventual_stage w.M _ w.G.round w.rates.mono
    (Eventually.of_forall (fun _ _ _ h => occupancy_of_le w.M w.rates.mono h.1)) _
    (Eventually.of_forall (fun v => (by exact (by decide : 0 < 2).trans_le (w.G.W.two_le (w.G.round v)))))
    (hnum.mono (fun _ h => h.1)) (hnum.mono (fun _ h => h.2.1)) hs
  filter_upwards [hnum, w.layout.eq_width, w.tag_remote30 ht] with v hnum hd ht
  intro r s hreach
  rcases hreach with ⟨hrs,hsv,hvs,hlow⟩
  have hrv := hrs.trans hsv
  obtain ⟨hsmall,hmargin,hindex⟩ := hnum.2.2 r s hrs hsv hvs hlow
  rw [hd] at hmargin hindex
  have htag {u : ℕ} (hu : u ≤ v) (hlo : v-2*w.G.width v-1 ≤ u) :
      (tags w.M u:ℝ) ≤ exp (log (w.M.N v) / (200*((w.G.width v:ℝ)+2)^10)) := by
    apply (le_exp_log _).trans (exp_le_exp.mpr ?_)
    simpa only [tags, Budget30.tagCap, Budget30.depthPenalty,
      Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using ht u hlo hu
  refine ⟨?_,?_,?_,hsmall,hmargin,htag hrv hindex,htag hsv (hindex.trans hrs)⟩
  · rw [w.layout.left_eq]; change s-(s-w.G.width s) ≤ w.G.width v
    have := w.G.width_mono hsv; omega
  · rw [w.k_eq]; exact pow_le_pow_right₀ (by decide) ((w.G.round_mono hsv).trans (Nat.le_succ _))
  · intro c hc
    rw [w.layout.b_eq]
    change 2^(w.G.round c+1) ≤ 2^(w.G.round v+2)
    have := w.G.round_mono ((mem_Ico.mp hc).2.le.trans hsv)
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Single enforceable property for joining with the remaining law and geometry estimates. -/
theorem stars_enforceable22 (C : ℕ) (pmin : ℕ → ℕ) :
    Enforceable (World9.sat (C:=C) (pmin:=pmin)) (fun w => ∀ᶠ v in atTop, StarStage w.M v (w.G.width v)) :=
  ⟨fun d j x => Star22.stageGood Star22.routeCap d j x ∧ Budget30.stageGood C d j x,
    Test.admissible_and (Star22.stageGood_slow _) (Budget30.stageGood_admissible C),
    fun w hw => w.star_stage22 (w.sat_mono (fun _ _ _ h => h.1) hw)
      (w.sat_mono (fun _ _ _ h => h.2) hw)⟩

end Erdos66.Roll.World9
