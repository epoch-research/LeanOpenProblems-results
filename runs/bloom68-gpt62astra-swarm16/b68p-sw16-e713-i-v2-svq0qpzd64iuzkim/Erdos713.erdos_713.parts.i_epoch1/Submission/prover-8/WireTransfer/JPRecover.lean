import Submission.WireTransfer.JPInputs
import Submission.WireTransfer.Projection

/-! # Actual macro inputs force one common projection footprint

The six true output stars give the seven true rays from `V`, including `VZ`.
We use uniqueness only after exhibiting both of the candidate flags and
distinct arguments. In particular the formulas work on partial planes.
-/

namespace Erdos713.WT.JP

open WGeo

variable {P : Type*} [Fintype P] {q : ℕ}

/-- The terminal definedness check, in the sampling order (join, then meet).
The totalized lookups from `WT.Projection` are used only with these flags. -/
def TerminalDefined (G : Plane P q) (F : Frame G.I) (U : P) : Prop :=
  let h := G.projJoin U (F.pt 6)
  let tip := G.projMeet (F.ln 6) h
  G.I U h ∧ G.I (F.pt 6) h ∧ G.I tip h ∧ G.I tip (F.ln 6)

/-- Turn the successful canonical terminal lookups into actual flags. -/
noncomputable def lookupOfDefined (G : Plane P q) (F : Frame G.I) (U : P)
    (ht : TerminalDefined G F U) : Lookup F U where
  h := G.projJoin U (F.pt 6)
  tip := G.projMeet (F.ln 6) (G.projJoin U (F.pt 6))
  U_h := ht.1
  Z_h := ht.2.1
  tip_h := ht.2.2.1
  tip_g := ht.2.2.2

/-- Seven raw ordered free inputs from a sampled frame and three labels. Only
the terminal lookup needs a definedness proof; true inputs are unconditional. -/
noncomputable def inputs (G : Plane P q) (F : Frame G.I) (r U V : P)
    (ht : TerminalDefined G F U) : Fin 7 → Input G.I :=
  Fin.lastCases ((lookupOfDefined G F U ht).input r V) (secInput F r U V)

@[simp] theorem inputs_sec (G : Plane P q) (F : Frame G.I) (r U V : P)
    (ht : TerminalDefined G F U) (s : Fin 6) :
    inputs G F r U V ht s.castSucc = secInput F r U V s := Fin.lastCases_castSucc ..

@[simp] theorem inputs_terminal (G : Plane P q) (F : Frame G.I) (r U V : P)
    (ht : TerminalDefined G F U) :
    inputs G F r U V ht (Fin.last 6) = (lookupOfDefined G F U ht).input r V := Fin.lastCases_last ..

namespace Family

variable {G : Plane P q} {F : Frame G.I} {r U V : P} {T : Lookup F U} (K : Family F r U V T)

/-- Build the entire footprint *after* receiving six long and one short good
realization. We do not have to assume that a compatible `ProjData` exists. -/
def data : ProjData F r U V where
  axis := K.axis
  ray := K.ray
  out := K.out
  x := K.x
  p0 := K.term.d.C.leaf none
  tip := T.tip
  u_axis := K.term_reads.U_axis
  v_axis := K.term_reads.V_axis
  u_ray := K.ray_U
  pt_ray := K.ray_pt
  v_out := K.out_V
  pt_out := K.out_pt
  x_r := K.x_row
  x_axis := K.x_axis
  x_ray := K.x_ray
  p0_g := K.term_reads.zero_row
  p0_axis := K.term.cb.link none
  tip_g := T.tip_g
  tip_h := by
    have eh := G.line_unique (K.U_ne_pt 6) T.U_h T.Z_h (K.ray_U 6) (K.ray_pt 6)
    exact eh ▸ T.tip_h

variable (D : ProjData F r U V)

include K in
theorem lookup_h : T.h = D.ray 6 := G.line_unique (K.U_ne_pt 6) T.U_h T.Z_h (D.u_ray 6) (D.pt_ray 6)

include K in
theorem lookup_tip : T.tip = D.tip :=
  G.meet_unique (fun e : F.ln 6 = T.h => G.false_terminal F (e ▸ T.Z_h)) T.tip_g T.tip_h
    D.tip_g (K.lookup_h D ▸ D.tip_h)

include K in
theorem terminal_defined : TerminalDefined G F U := by
  have eh := G.projJoin_eq (K.U_ne_pt 6) T.U_h T.Z_h
  have et := G.projMeet_eq (fun e : F.ln 6 = T.h => G.false_terminal F (e ▸ T.Z_h)) T.tip_g T.tip_h
  simpa only [TerminalDefined, eh, et] using And.intro T.U_h ⟨T.Z_h, T.tip_h, T.tip_g⟩

/-- The axes agree across all six secants. -/
theorem sec_axis (s : Fin 6) : (K.sec s).B.leaf none = D.axis :=
  (K.sec_reads s).read_axis D.u_axis D.v_axis

theorem term_axis : K.term.B.leaf none = D.axis := K.term_reads.read_axis D.u_axis D.v_axis

theorem sec_M (s : Fin 6) (i : Track) : (K.sec s).d.M.leaf i = D.uLine (i.map (secIndex s)) := by
  rcases i with _ | i
  · exact (K.sec s).axis.trans (K.sec_axis D s)
  · exact (K.sec_reads s).read_ray i (D.u_ray _) (D.pt_ray _)

/-- Crucially the terminal fourth ray is also `UZ`: its actual third marked
point is `T.tip`, but `U,T.tip` both lie on the already determined `UZ`. -/
theorem term_M (i : Track) : K.term.d.M.leaf i = D.uLine (i.map diag) := by
  rcases i with _ | i
  · exact K.term.axis.trans (K.term_axis D)
  · apply K.term_reads.read_ray i (D.u_ray (diag i))
    by_cases hi : i = 2
    · subst i; change G.I T.tip (D.ray 6); exact K.lookup_h D ▸ T.tip_h
    · rw [T.pt_eq_of_ne hi]; exact D.pt_ray _

/-- Every point on the left, including `x₀`, is the *same* meet on every
true occurrence of its track. -/
theorem sec_A (s : Fin 6) : ⇑(K.sec s).d.A.lab = D.left ∘ liftSlot (secIndex s) := by
  funext k; rcases k with _ | i
  · exact (K.sec_reads s).start
  · exact (K.sec_reads s).read_x i (K.sec_M D s i) (D.x_r _) (D.x_uLine _)

theorem sec_B (s : Fin 6) : ⇑(K.sec s).B.lab = D.right ∘ liftSlot (secIndex s) := by
  funext k; rcases k with _ | (_ | i)
  · exact (K.sec_reads s).finish
  · exact K.sec_axis D s
  · exact (K.sec_reads s).read_out i (D.v_out _) (D.pt_out _)

/-- In a true macro the intermediate retained star lives on its own secant,
with marked point `axis ∩ secant`, followed by that secant's ordered triple. -/
noncomputable def secRow (D : ProjData F r U V) (s : Fin 6) : Pos → P
  | none => F.ln (secLine s)
  | some none => G.projMeet (F.ln (secLine s)) D.axis
  | some (some i) => F.pt (secIndex s i)

theorem sec_C (s : Fin 6) : ⇑(K.sec s).d.C.lab = secRow D s := by
  funext k; rcases k with _ | (_ | i)
  · exact (K.sec_reads s).row
  · have ea := K.sec_axis D s
    exact (G.projMeet_eq (ea ▸ (K.sec_reads s).row_ne_axis) (K.sec_reads s).zero_row
      (ea ▸ (K.sec s).cb.link none)).symm
  · exact (K.sec_reads s).point i

/-- The entire incoming terminal star, *including its Z slot*, is the true
restriction of the common left star. -/
theorem term_A : ⇑K.term.d.A.lab = D.left ∘ liftSlot diag := by
  funext k; rcases k with _ | i
  · exact K.term_reads.start
  · exact K.term_reads.read_x i (K.term_M D i) (D.x_r _) (D.x_uLine _)

theorem term_C : ⇑K.term.d.C.lab = D.terminal := by
  funext k; rcases k with _ | (_ | i)
  · exact K.term_reads.row
  · exact K.term_reads.read_zero (K.term_axis D) D.p0_g D.p0_axis
  · rw [show K.term.d.C.lab (some (some i)) = T.pt i from K.term_reads.point i]
    fin_cases i <;> first | rfl | exact K.lookup_tip D

/-- The right star at the terminal has its center and its *first three*
tracks identified. We explicitly exclude the marked point of index `2`. -/
theorem term_B_kept (k : Pos) (hk : k ≠ some (some 2)) :
    K.term.B.lab k = D.right (liftSlot diag k) := by
  rcases k with _ | (_ | i)
  · exact K.term_reads.finish
  · exact K.term_axis D
  · apply K.term_reads.read_out i (D.v_out _)
    rw [T.pt_eq_of_ne (show i ≠ 2 from fun h => hk (h ▸ rfl))]
    exact D.pt_out _

/-- The canonical footprint is in fact the only possible one once the
macros and the two honest terminal lookups exist, even before genericity. -/
theorem data_unique : K.data = D := by
  have er (i : Fin 7) : K.ray i = D.ray i := by
    simpa only [ray, pick_index] using
      (K.sec_reads (pickSec i)).read_ray (pickLeaf i) (D.u_ray (secIndex _ _)) (D.pt_ray _)
  have eo (i : Fin 7) : K.out i = D.out i := by
    simpa only [out, pick_index] using
      (K.sec_reads (pickSec i)).read_out (pickLeaf i) (D.v_out (secIndex _ _)) (D.pt_out _)
  apply ProjData.ext (K.term_axis D) (funext er) (funext eo)
  · funext i; rcases i with _ | i
    · exact congrFun (K.term_A D) (some none)
    · change (K.sec (pickSec i)).d.A.lab (some (some (pickLeaf i))) = D.x (some i)
      simpa only [Function.comp_apply, liftSlot, Option.map_some, ProjData.left, Option.elim_some,
        pick_index] using congrFun (K.sec_A D (pickSec i)) (some (some (pickLeaf i)))
  · exact congrFun (K.term_C D) (some none)
  · exact K.lookup_tip D

end Family

end Erdos713.WT.JP
