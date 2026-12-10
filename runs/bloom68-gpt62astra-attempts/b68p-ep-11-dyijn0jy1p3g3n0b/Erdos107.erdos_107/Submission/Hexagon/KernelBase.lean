import Submission.Hexagon.Clauses

/-! Small logical interface used by the optional kernel-only LRUP proof compiler.
No reflection axiom here: the model is arbitrary and input rows are proved sound. -/
set_option autoImplicit true

open Std.Sat EuclideanGeometry
namespace Hexshort.Kernel

structure Model where
  val : Nat → Bool
  rows : ∀ key : List ℤ, (L.clause (row key)).eval val = true

def Pos (s : Model) (i : Nat) := s.val i = true
def Neg (s : Model) (i : Nat) := ¬ Pos s i

theorem force (s : Model) (i : Nat) : (Neg s i → False) → Pos s i := Classical.not_not.mp

def Deny (s : Model) : CNF.Clause ℕ → Prop
  | [] => False
  | (i,b)::c => (if b then Neg s i else Pos s i) → Deny s c

private theorem deny_of_eval (s : Model) (c : CNF.Clause ℕ) (h : c.eval s.val = true) : Deny s c := by
  induction c with
  | nil => simp at h
  | cons l c ih =>
    rcases l with ⟨i,b⟩
    intro wrong
    apply ih
    cases b <;> cases hx : s.val i <;> simp_all [Pos, Neg]

theorem input (s : Model) (key : List ℤ) : Deny s (L.clause (row key)) := deny_of_eval s _ (s.rows key)

/-- Converts any refutation of the Boolean model interface into the Euclidean statement. -/
theorem good17_of_refute (refute : Model → False) (P : Finset ℝ²) (hc : P.card = 17)
    (hg : NonTrilinear (P : Set ℝ²)) : HasConvexNGon 6 P := by
  by_contra bad
  obtain ⟨v,hm,norm,nz⟩ := normal_enumerate (N:=16) hc hg
  let g : Data (P : Set ℝ²) := ⟨v,hm,norm,nz,bad⟩
  exact refute ⟨g.μ,fun key => (L.eval_clause ..).mpr (row_good g key)⟩

end Hexshort.Kernel
