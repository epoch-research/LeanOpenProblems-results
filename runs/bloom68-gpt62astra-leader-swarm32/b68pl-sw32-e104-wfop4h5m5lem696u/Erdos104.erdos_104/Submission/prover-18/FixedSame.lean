import Submission.FixedQuota
import Submission.PolarQuota

/-! # Positive-root sparsity on the original family

The same-root predicate of the finite fixed-median trichotomy gives a
single genuine normalized frame and fixed residues. Pass the hereditary
transverse and additive bounds to the opposite-pivot extraction in that
very frame. -/
namespace Erdos104.FixedQuota
open Finset PolarScores FixedScores FixedSpokes StarLock PreparedAlternative
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
universe u g i a b c τ
variable {ι:Type τ} (r:ι→Fiber.{u,g,i,a,b,c})

theorem same_law [∀t,IsAlgClosed (r t).F] [∀t,CharZero (Residue (r t).v)] {k:ℕ} (hk:0<k)
    (rows:∀t,(r t).P.At (r t).v k)
    (sep:∀t,∀e∈(r t).P.E,(r t).P.y ((r t).P.b e)≠(r t).P.z ((r t).P.c e))
    (cross:Law r (fun t=>(r t).P.Crossed (r t).v))
    (group:Law r (fun t M=> Tags (r t).Γ M (r t).P.a (r t).P.b (r t).P.c)) :
    Law r (fun t=>(r t).P.Same (r t).v) := by
  classical
  choose tV hV using cross
  choose tG hG using group
  intro j; refine ⟨PolarQuota.sameSize k j tV tG,?_⟩
  intro t M sub n hn hw hm
  let P:=(r t).P
  let v:=(r t).v
  have width_eq (U:Finset (r t).I) : TagLock.width U P.a P.b P.c=P.w U := by simp only [TagLock.width,Row.w,width,max_left_comm,max_comm]
  obtain ⟨s,o,w,hs,hN,hA,χ,p,hp⟩ := hm
  let X:=P.coords s o w
  let X' : ParabolicScale.Family (r t).I (r t).A (r t).B (r t).C (r t).F := ⟨P.a,P.b,P.c,X.x,X.y,X.z,X.q⟩
  have budget : YieldQuota.Budget v M P.a P.b P.c tV tG := by
    constructor
    · intro ℓ U hUM tr m hwm wU
      exact hV ℓ t U (hUM.trans sub) m hwm ((width_eq U) ▸ wU) tr
    · intro ℓ U hUM tg m hwm wU
      exact hG ℓ t U (hUM.trans sub) m hwm ((width_eq U) ▸ wU) tg
  obtain ⟨bc,ca,ba,inj,-⟩ := rows t
  have hinj := Row.frame_injective hs o w
  exact PolarQuota.normalized_same v X' M χ p hk tV tG budget hn ((width_eq M).symm ▸ hw)
    (cap_reverse (cap_restrict ba sub)) (cap_reverse (cap_restrict bc sub)) (cap_reverse (cap_restrict ca sub))
    (hinj.injOn.comp (inj.mono sub) (Set.mapsTo_univ ..)) hN hp (fun e he=>⟨(hA e he).1,fun hh=>sep t e (sub he) (hinj hh)⟩)

end
end Erdos104.FixedQuota
