import Submission.TuranCone.Upper
import Submission.TuranCone.Pattern
import Submission.TuranTheta.Upper

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Verified seed: powers of the endpoint-rooted `(m+2)`-edge path. -/
namespace TuranCone
open SimpleGraph TuranLower TuranTheta Filter Asymptotics

def pathSide (m : ℕ) (v : BaseVert 2 (m+1)) : Bool := finTwoEquiv ⟨pos m v % 2, by omega⟩

theorem path_proper (m h : ℕ) : Proper (theta m h) (paint (pathSide m)) := by
  intro u v huv heq
  obtain ⟨j,e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := theta_adj_elim huv <;>
    simp only [paint_place, pathSide, finTwoEquiv.injective.eq_iff, Fin.mk.injEq,
      pos_label m _ (by omega : (e:ℕ) ≤ m+2), pos_label m _ (by omega : (e:ℕ)+1 ≤ m+2)] at heq <;> omega

/-- Every vertex can be reached along one arm from the first shared endpoint. -/
theorem path_preconnected (m h : ℕ) (hh : 0 < h) : (theta m h).Preconnected := by
  have arm (j : Fin h) (i : ℕ) (hi : i ≤ m+2) :
      (theta m h).Reachable (.inl 0) (place j (label m i)) := by
    induction i with
    | zero => simp [label, place]
    | succ i ih => exact (ih (by omega)).trans (((rootedPath m).power_adj j ⟨i,by omega⟩).reachable)
  have allv (v : PowerVert 2 (m+1) h) : (theta m h).Reachable (.inl 0) v := by
    rcases v with (z|⟨j,i⟩)
    · fin_cases z
      · exact .rfl
      · simpa [label, place] using arm ⟨0,hh⟩ (m+2) (by omega)
    · simpa [label, place, show i.val+1 < m+2 by omega] using arm j (i.val+1) (by omega)
  exact fun u v ↦ (allv u).symm.trans (allv v)

/-- The path seed upper bound is imported as an ordinary extremal-number
theorem, then expressed using the edge/nonroot ratio. -/
theorem path_upper (m h : ℕ) (hh : 2 ≤ h) : Upper (theta m h) (((m:ℝ)+2)/(m+1)) := by
  have eq : 2-1/(((m:ℝ)+2)/(m+1)) = 1+1/((m+2 : ℕ):ℝ) := by push_cast; field_simp; ring
  refine isBigO_iff.mpr ⟨upperConst m h, eventually_atTop.mpr ⟨1,fun n hn ↦ ?_⟩⟩
  simpa only [eq, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)] using
    theta_upper m h hh n hn

end TuranCone
