import Submission.E713.PortReady
namespace E713.Port
set_option backward.isDefEq.respectTransparency false in
inductive Hub | H | V | S | T | A | B | C | D deriving DecidableEq,Fintype
set_option backward.isDefEq.respectTransparency false in
inductive Root | l | r1 | r2 | c1 | c2 | u | v deriving DecidableEq,Fintype

def flagBool : Hub → Root → Bool
| .H, .l | .H, .r1 | .H, .r2 | .V, .l | .V, .c1 | .V, .c2
| .S, .l | .S, .u | .T, .l | .T, .v | .A, .r1 | .A, .c1 | .A, .u
| .B, .r1 | .B, .c2 | .B, .v | .C, .r2 | .C, .c1 | .C, .v | .D, .r2 | .D, .c2 | .D, .u => true
| _, _ => false
abbrev IsFlag (h : Hub) (L : Root) : Prop := flagBool h L = true
abbrev Flag := {p : Hub × Root // IsFlag p.1 p.2}
set_option backward.isDefEq.respectTransparency false in
inductive Pin | z | a | b | c | i (t : Fin 6) | j (t : Fin 6) deriving DecidableEq, Fintype
set_option backward.isDefEq.respectTransparency false in
inductive PortV | hub (h : Hub) | root (L : Root) | pin (f : Flag) (s : Pin) deriving DecidableEq, Fintype
variable {V : Type*}
structure JLayout (U : SimpleGraph V) where
  lab : Hub ⊕ Root → V
  inj : Function.Injective lab
  inc : ∀ h L, IsFlag h L → U.Adj (lab (.inl h)) (lab (.inr L))
inductive PortArc : PortV → PortV → Prop
| rz (f : Flag) : PortArc (.root f.val.2) (.pin f .z)
| za (f : Flag) : PortArc (.pin f .z) (.pin f .a)
| zb (f : Flag) : PortArc (.pin f .z) (.pin f .b)
| ha (f : Flag) : PortArc (.hub f.val.1) (.pin f .a)
| hb (f : Flag) : PortArc (.hub f.val.1) (.pin f .b)
| ac (f : Flag) : PortArc (.pin f .a) (.pin f .c)
| bi (f : Flag) (t : Fin 6) : PortArc (.pin f .b) (.pin f (.i t))
| ij (f : Flag) (t : Fin 6) : PortArc (.pin f (.i t)) (.pin f (.j t))
| jc (f : Flag) (t : Fin 6) : PortArc (.pin f (.j t)) (.pin f .c)

def F : SimpleGraph PortV := SimpleGraph.fromRel PortArc

theorem PortArc.ne {x y : PortV} (arc : PortArc x y) : x ≠ y := by
  rintro rfl
  cases arc

theorem PortArc.adj {x y : PortV} (arc : PortArc x y) : F.Adj x y := ⟨arc.ne, Or.inl arc⟩
end E713.Port
