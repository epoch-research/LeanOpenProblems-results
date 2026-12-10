import Submission.OppSource
import Submission.OppRoster

/-! # Removing the universal row bundle at the true fixed-frame interface -/
namespace Erdos104.OppRoster
open OppSource FixedSpokes Finset
attribute [local instance] Classical.decEq Classical.propDecidable
universe i a b c f g

/-- All choices of frame, antipodal lifts, mask, and even valued field may be made
*after* the cutoff, since they are local fields of the universal input datum. -/
theorem quota_of_uniform {k:ℕ} {tV tG:ℕ→ℕ} {tS:ℕ→ℕ→ℕ}
    (H:∀j:ℕ,∃N:ℕ,∀(D:Datum.{i,a,b,c,f,g} k tV tG tS) (n:ℕ),N≤n → D.width D.root≤n → j*D.root.card≤n^2) :
    Quota.{i,a,b,c,f,g} k tV tG tS := by
  intro j; obtain ⟨N,hN⟩ := H j
  refine ⟨N,?_⟩
  intro I A B C F Γ _ _ _ v _ M a b c x y z q r o w hu marks qi ab bc ca tests n hn hw
  let P : ParabolicScale.Family I A B C F := ⟨a,b,c,x,y,z,q⟩
  let D : Datum.{i,a,b,c,f,g} k tV tG tS :=
    { I := I, A := A, B := B, C := C, F := F, Γ := Γ, v := v, P := P, root := M,
      r:=r,o:=o,y:=w,unit:=hu,marks:= by
        intro e he; obtain ⟨ha,hb,hc,hr,hz,hw,hY,hZ⟩ := marks e he
        exact ⟨ha,hb,hc,hr,hz,hw,hY,hZ⟩
      qinj:=qi,capAB:=ab,capBC:=bc,capCA:=ca,budget:=⟨tests.lines,tests.group⟩,
      scalar:= fun T h U i ro m hm w' ↦ tests.scalar T h U i ro m hm (by
        simpa only [P,PolarScores.width,max_left_comm,max_assoc,max_comm] using w') }
  exact hN D n hn hw

end Erdos104.OppRoster
