import Submission.E571.ConstructGlue
import Submission.E571.ConstructLayout

/-! Layout forcing gives the usual extremal upper bound for powers of the marked substitution. -/
namespace E571.Construct
open SimpleGraph

/-- The copy is an ordinary injective graph homomorphism; it need not be induced. -/
theorem subst_power_contained {R : Rooted} {k t : ℕ} {V : Type} {G : SimpleGraph V}
    (L : Layout (R.power t) k G) : ((subst R k).power t).graph ⊑ G :=
  (powerIso R k t).isContained.trans ⟨layoutCopy L⟩

theorem subst_power_upper {R : Rooted} {k t : ℕ} {s : ℝ}
    (hf : LayoutForces (R.power t) k s) : ((subst R k).power t).Upper s := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun n => ?_⟩
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))).2
  intro G _ hFree
  by_contra! hG
  obtain ⟨L⟩ := h (Fin n) G hG
  exact hFree (subst_power_contained L)

end E571.Construct
