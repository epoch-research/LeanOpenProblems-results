import Submission.FixedTerminal
import Submission.FixedCrossed
import Submission.FixedAligned
import Submission.OppGeometry

/-! # All fixed-median configurations are sparse under the ordinary static-role quota -/
namespace Erdos104.FixedQuota
open Finset FixedSpokes
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
universe u g i a b c τ
variable {ι:Type τ} (r:ι→Fiber.{u,g,i,a,b,c})

/-- The ordinary snapshot is on the true flags of every source row and need
not identify its coordinates with the valued coordinates. Uniformity is
simultaneous over all fields/mark/label types appearing in the family. -/
theorem fixed_static [∀t,IsAlgClosed (r t).F] [∀t,CharZero (Residue (r t).v)]
    (static:RationalQuota.Static ℝ) {k:ℕ} (hk:0<k) (rows:∀t,(r t).P.At (r t).v k) (ph:Placements r)
    (iy:∀t,Set.InjOn (r t).P.y ((r t).P.E.image (r t).P.b))
    (iz:∀t,Set.InjOn (r t).P.z ((r t).P.E.image (r t).P.c))
    (sep:∀t,∀e∈(r t).P.E,(r t).P.y ((r t).P.b e)≠(r t).P.z ((r t).P.c e)) : Estimate r := by
  have aligned := aligned_split r (k:=k) (fun t=>⟨(rows t).1,(rows t).2.1,(rows t).2.2.1⟩) iy iz
  have phys : TerminalPhysical r k := ⟨ph,fun t=>⟨(rows t).2.1,(rows t).2.2.1⟩⟩
  exact terminal_dispatch r hk rows sep aligned (crossed_law r static hk rows ph)
    (tagged_law r static ph) (scalar_law r static phys) (OppRoster.geometry.{i,a,b,c,u,g} hk)

end
end Erdos104.FixedQuota
