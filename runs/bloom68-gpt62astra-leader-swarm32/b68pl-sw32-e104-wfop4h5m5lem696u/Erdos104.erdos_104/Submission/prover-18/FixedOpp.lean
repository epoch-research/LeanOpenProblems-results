import Submission.FixedQuota
import Submission.OppRoster

/-! # Opposite-pole cutoff on the original fixed-median family -/
namespace Erdos104.FixedQuota
open Finset FixedSpokes PolarScores FixedScores
attribute [local instance] Classical.decEq Classical.propDecidable
noncomputable section
universe u g i a b c t

variable {ι : Type t} (r : ι → Fiber.{u,g,i,a,b,c})

/-- Switch between the user's sorted width and the opposite-pole slot order. -/
theorem Row.opposite_width {F I A B C : Type*} (P : Row F I A B C) (S : Finset I) :
    width S P.a P.b P.c = P.w S := by
  simp only [Row.w,width,max_comm,max_left_comm]

/-- The earlier scalar, line and group cutoffs are fixed for the entire
family first. Then each marked subset chooses its own frame and pole lifts.
Only the original root pair and center caps are used. -/
theorem opposite_of_quota {k : ℕ}
    [∀ t, IsAlgClosed (r t).F] [∀ t, CharZero (Residue (r t).v)]
    (caps : ∀ t, let P := (r t).P
      Cap P.E P.b P.c k ∧ Cap P.E P.c P.a k ∧ Cap P.E P.b P.a k ∧ Set.InjOn P.q ↑P.E)
    (line : Law r (fun t => (r t).P.Crossed (r t).v))
    (group : Law r (fun t S => OppRoster.Tags (r t).P.a (r t).P.b (r t).P.c S (r t).Γ))
    (scalar : ∀ T, Law r (fun t => (r t).P.Scalar (r t).v T))
    (h : ∀ tV tG tS, OppRoster.Quota.{i,a,b,c,u,g} k tV tG tS) :
    Law r (fun t => (r t).P.Opposite (r t).v) := by
  classical
  choose tV V using line
  choose tG G using group
  choose tS R using scalar
  intro j
  obtain ⟨N,H⟩ := h tV tG tS j
  refine ⟨N, ?_⟩
  intro t M hM n hn hw hMopp
  let P := (r t).P
  obtain ⟨s,o₀,w₀,hs,r₀,o,w,hr,ho⟩ := hMopp
  let P' := P.coords s o₀ w₀
  obtain ⟨bc,ca,ba,inj⟩ := caps t
  have tests : OppRoster.Tests (r t).v P.a P.b P.c M tV tG tS := by
    constructor
    · intro j' S hS hL m hm hwS
      exact V j' t S (hS.trans hM) m hm ((P.opposite_width S).ge.trans hwS) hL
    · intro j' S hS hT m hm hwS
      exact G j' t S (hS.trans hM) m hm ((P.opposite_width S).ge.trans hwS) hT
    · intro T j' S hS hSc m hm hwS
      exact R T j' t S (hS.trans hM) m hm ((P.opposite_width S).ge.trans hwS) hSc
  have framed : Set.InjOn P'.q ↑M := (Row.frame_injective hs o₀ w₀).injOn.comp
    (inj.mono (coe_subset.mpr hM)) (Set.mapsTo_univ ..)
  exact H (r t).v M P.a P.b P.c P'.x P'.y P'.z P'.q r₀ o w hr ho framed
    (cap_reverse (cap_restrict ba hM)) (cap_restrict bc hM) (cap_restrict ca hM) tests n hn
    ((P.opposite_width M).le.trans hw)

end
end Erdos104.FixedQuota
