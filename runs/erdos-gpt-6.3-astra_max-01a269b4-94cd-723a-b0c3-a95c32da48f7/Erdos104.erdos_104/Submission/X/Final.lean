import Submission.X.Pole
import Submission.X.Top
import Submission.Z.Start
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

/-- In the common-orientation case the first obstruction to straightening
occurs at scale `qr(q²+r²)` in the corrected picture. -/
theorem skinny (hτ : 0 < τ) (hs : Sane h z) (ht : a.T = some t) (hm : ¬Mixed t) : False := by
  have hq := small_q z ht
  have hp := bent_correct hq
  obtain ⟨b⟩ := blend z
  have hzero : Tendsto (scale z) z.U (𝓝 0) := by
    simpa only [zero_mul] using (gap_zero z).mul ((hq.pow 2).add (z.tiny.pow 2))
  refine exclude_source hτ hs ⟨bent z,scale z,tune a.s b.Q b.J b.R,scalePos z,hzero,hp,
    allowed _ _ b,regular b,?_⟩
  intro l hl
  obtain ⟨f,_⟩ := touch_at hτ hs hl.active 0
  obtain ⟨d⟩ := Flex.row ht hm f
  by_cases hd : den a.s l.m = 0
  · exact Pole.steep_develop hτ hs hl.active d hp hd _ _
  · exact top_develop hp b d hd

lemma impossible (ht : 0 < τ) (hs : Sane h z) : False := by
  cases he : a.T with
  | none => exact Ve.ordinary ht hs he
  | some t =>
    by_cases h : Mixed t
    · exact Ve.mixed ht hs he h
    exact skinny ht hs he h

/-- The regular incidence theorem. There is no fixed positive density
of distinct transverse triple points with all pair projections injective. -/
theorem no_dense : ¬ A.Dense (fun _ _ => True) := by
  intro hd
  obtain ⟨a,ha⟩ := M.stages hd
  obtain ⟨τ,ht,⟨Y⟩⟩ := Z.start ha
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := I.sane ht Y
  exact impossible ht hs
end Erdos104.Flex
