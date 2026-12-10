import Submission.FixedSame
import Submission.FixedOpp

/-! # Assembly of the two signed fixed-median branches -/
namespace Erdos104.FixedQuota
open Finset FixedSpokes PolarScores
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
universe u g i a b c τ
variable {ι:Type τ} (r:ι→Fiber.{u,g,i,a,b,c})

/-- Uniform estimate before the original fixed-median row and its loose
width bound. The rows themselves may carry varying fields and role types. -/
abbrev Estimate := ∀j:ℕ, ∃N:ℕ,∀t:ι,∀n≥N,(r t).P.w (r t).P.E≤n → j*(r t).P.E.card≤n^2

theorem terminal_dispatch [∀t,IsAlgClosed (r t).F] [∀t,CharZero (Residue (r t).v)] {k:ℕ} (hk:0<k)
    (rows:∀t,(r t).P.At (r t).v k)
    (sep:∀t,∀e∈(r t).P.E,(r t).P.y ((r t).P.b e)≠(r t).P.z ((r t).P.c e))
    (sitecut:Split r (fun t=>(r t).P.Aligned (r t).v) (fun t=>(r t).P.Same (r t).v) (fun T t=>(r t).P.Scalar (r t).v T))
    (cross:Law r (fun t=>(r t).P.Crossed (r t).v))
    (group:Law r (fun t M=>PreparedAlternative.Tags (r t).Γ M (r t).P.a (r t).P.b (r t).P.c))
    (scalar:∀T,Law r (fun t=>(r t).P.Scalar (r t).v T))
    (geom:∀tV tG tS, OppRoster.Quota.{i,a,b,c,u,g} k tV tG tS) : Estimate r := by
  have same := same_law r hk rows sep cross group
  have opp := opposite_of_quota r (k:=k) (fun t=>⟨(rows t).1,(rows t).2.1,(rows t).2.2.1,(rows t).2.2.2.1⟩)
    cross group scalar geom
  intro j
  obtain ⟨N,H⟩ := fixed_sparse r hk sitecut same scalar cross opp j
  exact ⟨N,fun t n hn hw=>H t n hn hw (rows t)⟩

end
end Erdos104.FixedQuota
