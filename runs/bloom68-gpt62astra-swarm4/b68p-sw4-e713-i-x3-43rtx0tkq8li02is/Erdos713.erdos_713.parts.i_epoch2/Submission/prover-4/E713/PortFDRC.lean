import Submission.E713.PortF
import Submission.E713.PortDRCCopy

/-! # The DRC bound for the literal port graph

Keep the hub, root, and flag labels unchanged. Only the six constructors of `Pin`
need to be relabeled to put the canonical graph inside the generic DRC pattern.
-/

namespace E713.Port
open SimpleGraph

private def pinSlot : Pin → DRCSlot
  | .z => .z | .a => .a | .b => .b | .c => .c | .i t => .i t | .j t => .j t

private theorem pinSlot_injective : Function.Injective pinSlot := by
  intro s t he
  cases s <;> cases t <;> simp_all [pinSlot]

private def portNode : PortV → DRCNode Hub Root Flag
  | .hub h => drcHub h
  | .root r => drcRoot r
  | .pin f s => drcPin f (pinSlot s)

private theorem portNode_injective : Function.Injective portNode := by
  intro u v he
  cases u <;> cases v <;>
    simp_all [portNode, drcHub, drcRoot, drcPin, pinSlot_injective.eq_iff]

private theorem portNode_rule {u v : PortV} (e : PortArc u v) :
    DRCRule (fun f : Flag => f.val.1) (fun f : Flag => f.val.2) (portNode u) (portNode v) := by
  cases e with
  | rz f => exact .xz f
  | za f => exact .za f
  | zb f => exact .zb f
  | ha f => exact .ya f
  | hb f => exact .yb f
  | ac f => exact .ac f
  | bi f t => exact .bi f t
  | ij f t => exact .ij f t
  | jc f t => exact .jc f t

/-- The generic pattern with the actual flag projections contains a copy of `F`. -/
theorem F_isContained_drcFlagGraph :
    F ⊑ drcFlagGraph (fun f : Flag => f.val.1) (fun f : Flag => f.val.2) := by
  refine ⟨⟨⟨portNode, ?_⟩, portNode_injective⟩⟩
  intro u v he
  exact ⟨fun eq => he.1 (portNode_injective eq), he.2.imp portNode_rule portNode_rule⟩

/-- The three required root labels per hub; pad the two degree-two rows by repeating `l`. -/
private def portRoots : Hub → Fin 3 → Root
  | .H => ![.l, .r1, .r2]
  | .V => ![.l, .c1, .c2]
  | .S => ![.l, .u, .l]
  | .T => ![.l, .v, .l]
  | .A => ![.r1, .c1, .u]
  | .B => ![.r1, .c2, .v]
  | .C => ![.r2, .c1, .v]
  | .D => ![.r2, .c2, .u]

/-- Every finite host omitting the canonical port graph satisfies the uniform DRC bound. -/
theorem arcCount_le_of_free {V : Type*} [Fintype V] (G : SimpleGraph V) (h : F.Free G) :
    (arcCount G : ℝ) ≤ 16 * (Fintype.card V : ℝ)^(5/3 : ℝ) :=
  arcCount_le_of_drcFlagGraph_free (fun f : Flag => f.val.1) (fun f : Flag => f.val.2)
    (by decide) (by decide) (by decide) portRoots (by decide) G
    (fun hc => h (F_isContained_drcFlagGraph.trans hc))

end E713.Port
