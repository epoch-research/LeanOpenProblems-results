import Submission.DemandBasic

/-! Ordered connector endpoints for one- and two-path routing requests. -/
open SimpleGraph Finset
namespace Erdos184.Highmin.Req
variable {V ι : Type*} {G : SimpleGraph V}
open scoped Classical

def a : Req G → V
  | .single p => p.s
  | .double p _ => p.s

def b : Req G → V
  | .single p => p.t
  | .double _ q => q.s

def e : Req G → V
  | .single p => p.s
  | .double p _ => p.t

def f : Req G → V
  | .single p => p.s
  | .double _ q => q.t

theorem ends_eq (r : Req G) : r.ends = {r.a,r.b,r.e,r.f} := by
  cases r <;> ext v <;> simp [ends,Stroke.ends,a,b,e,f,or_comm,or_assoc,or_left_comm]

theorem hosts_eq {c : V → ι} {r : Req G} (hr : r.ok c) : c r.a = c r.b ∧ c r.e = c r.f := by
  cases r with
  | single p => exact ⟨hr,rfl⟩
  | double p q => exact ⟨hr.1,hr.2.1⟩

end Erdos184.Highmin.Req
