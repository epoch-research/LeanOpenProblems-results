import Submission.Cu.Shapes
import Submission.Cu.MotionCube
import Submission.Cu.MotionSpan

/-! Translating the dependencies of a diagram into three cyclic webs. -/

noncomputable section
namespace Erdos104.Cu

variable {K : Type} [Field K] [CharZero K]

namespace Motion

variable {p a b c u v w : Pt K} {k X Z V : Subfield K} {D F G : Dr K}

/-- Differentiating one incidence equates the two normal velocities. -/
theorem normal (hi : onC a p) (F : Dr K) : vel p a (act F a) = vel p a (act F p) := by
  unfold onC at hi
  have e := congrArg F hi
  rw [F.leibniz, map_sub, map_sub, smul_eq_mul, smul_eq_mul, F.map_one_eq_zero] at e
  simp only [vel, act]
  linear_combination -e

/-- The dependency of the three normals eliminates the motion of the vertex. -/
theorem relation (cell : Cell p a b c) (F : Dr K) :
    deltaN p b c * vel p a (act F a) + deltaN p c a * vel p b (act F b) +
      deltaN p a b * vel p c (act F c) = 0 := by
  rw [normal cell.ia, normal cell.ib, normal cell.ic]
  unfold deltaN vel
  ring

theorem fixed (h : kill X F) (ha : contained a X) : vel p a (act F a) = 0 := by
  simp [vel, act, h _ ha.1, h _ ha.2]

variable {d : Diagram K}

/-- The first lift fixes `b`, the second fixes `a`, and they agree on `c`.
Thus the common third velocity with reversed sign balances the other two. -/
theorem Lifts.balanced (h : Lifts d D F G) :
    balance d.p d.a d.b d.c (act F d.a) (act G d.b) (-(act F d.c)) := by
  have f := relation d.cell F
  have g := relation d.cell G
  have e : act G d.c = act F d.c :=
    Prod.ext (h.same _ d.mc.1).symm (h.same _ d.mc.2).symm
  rw [fixed h.fy d.mb, mul_zero, add_zero] at f
  rw [fixed h.gx d.ma, mul_zero, zero_add, e] at g
  have hn : vel d.p d.c (-(act F d.c)) = -vel d.p d.c (act F d.c) := by
    simp only [vel, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_add]
  unfold balance
  rw [hn, mul_neg]
  exact ⟨(eq_neg_of_add_eq_zero_left f).trans (eq_neg_of_add_eq_zero_left g).symm,
    eq_neg_of_add_eq_zero_left g⟩

theorem variations (d : Diagram K) (hd : kill d.k D) (hz : respects d.Z D) :
    ∃ F G : Dr K, Lifts d D F G ∧
      contained (act F d.a) (axis d.Z d.X) ∧ contained (act G d.b) (axis d.Z d.Y) ∧
      contained (-(act F d.c)) (axis d.Z d.U) ∧
      balance d.p d.a d.b d.c (act F d.a) (act G d.b) (-(act F d.c)) := by
  obtain ⟨F, G, h⟩ := lift_pair d hd
  have fz : respects d.Z F := fun x hx ↦ (h.fz x hx).symm ▸ hz x hx
  have gz : respects d.Z G := fun x hx ↦ (h.gz x hx).symm ▸ hz x hx
  have hc := act_mem d.cube.uz fz h.ft d.mc
  exact ⟨F, G, h, act_mem d.cube.xz fz h.fv d.ma, act_mem d.cube.yz gz h.gw d.mb,
    ⟨(axis d.Z d.U).neg_mem hc.1, (axis d.Z d.U).neg_mem hc.2⟩, h.balanced⟩

/-- First splice to fix `V` without changing the motion on `X`, then test against
`Z`-preserving motions. Their lifts fixing `V` are unique on `X`. -/
theorem transfer [IsAlgClosed Z] (tri : Tri X Z V)
    (sep : Separate k X V ∧ Separate k Z V) (ha : contained a X) {r s : K}
    (test : ∀ D : Dr K, kill k D → respects Z D →
      ∃ F : Dr K, agrees Z F D ∧ kill V F ∧ r * F a.1 + s * F a.2 = 0)
    (D : Dr K) (hd : kill Z D) : r * D a.1 + s * D a.2 = 0 := by
  have hk : kill k D := fun z hz ↦ hd z (sep.2.1 hz)
  obtain ⟨P, px, pv⟩ := sep.1.2.2 D 0 hk (fun _ _ ↦ rfl)
  rw [← px _ ha.1, ← px _ ha.2]
  refine span_test sep.2 ?_ P (fun v hv ↦ pv v hv)
  intro G gv gz
  obtain ⟨F, fz, fv, hF⟩ := test G (fun v hv ↦ gv v (sep.2.2.1 hv)) gz
  have eq : agrees V F G := fun v hv ↦ (fv v hv).trans (gv v hv).symm
  rwa [← extend_agree fz eq _ (first tri ha.1), ← extend_agree fz eq _ (first tri ha.2)]

omit [CharZero K] in
theorem cyclic (h : balance p a b c u v w) : balance p b c a v w u :=
  ⟨h.2, (h.1.trans h.2).symm⟩

end Motion

open Motion in
theorem diagram_web [IsAlgClosed K] [Uncountable K] (d : Diagram K) : ∃ A B C : Subfield K,
    Web d.Z A B C d.p d.a d.b d.c ∧ Web d.Z B C A d.p d.b d.c d.a ∧
    Web d.Z C A B d.p d.c d.a d.b := by
  let : IsAlgClosed d.Z := d.closed
  have sep := vertical d
  have hu := third d.cube.xy
  have ga := extend_generic sep (expand left d.ma) d.ga
  have gb := extend_generic sep (expand right d.mb) d.gb
  have gc := extend_generic sep (expand hu d.mc) d.gc
  have ab := extend_sep sep (horizontal d) left right
  have bc := extend_sep sep d.cube.xy'.2 right hu
  have ca := extend_sep sep (Motion.flip d.cube.xy'.1) hu left
  refine ⟨axis d.Z d.X, axis d.Z d.Y, axis d.Z d.U,
    ⟨ga, gb, gc, expand right d.ma, expand right d.mb, expand right d.mc, ab, bc, ca, ?_⟩,
    ⟨gb, gc, ga, expand right d.mb, expand right d.mc, expand right d.ma, bc, ca, ab, ?_⟩,
    ⟨gc, ga, gb, expand right d.mc, expand right d.ma, expand right d.mb, ca, ab, bc, ?_⟩⟩
  · intro r s test
    refine transfer d.cube.xz d.cube.xz' d.ma ?_
    intro D hd hz
    obtain ⟨F, G, h, u, v, w, e⟩ := variations d hd hz
    exact ⟨F, h.fz, h.fv, test _ _ _ u v w e⟩
  · intro r s test
    refine transfer d.cube.yz d.cube.yz' d.mb ?_
    intro D hd hz
    obtain ⟨F, G, h, u, v, w, e⟩ := variations d hd hz
    exact ⟨G, h.gz, h.gw, test _ _ _ v w u (cyclic e)⟩
  · intro r s test
    refine transfer d.cube.uz d.cube.uz' d.mc ?_
    intro D hd hz
    obtain ⟨F, G, h, u, v, w, e⟩ := variations d hd hz
    refine ⟨F, h.fz, h.ft, ?_⟩
    simpa only [act, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, neg_eq_zero] using
      test _ _ _ w u v (cyclic (cyclic e))

end Erdos104.Cu
