import Submission.WireTransfer.GeoBase
import Submission.WireTransfer.JPIndex

/-! # The six true inputs and the terminal input of a projected frame

A realization remembers the actual macros, not just that the free inputs lie
in a range. All equalities below therefore apply to the chosen good macros.
-/

namespace Erdos713.WT.JP

open WGeo

variable {P : Type*} {R : P → P → Prop}

/-- Input on an actual frame secant, with corners first and diagonal third. -/
def secInput (F : Frame R) (r U V : P) (s : Fin 6) : Input R where
  g := F.ln (secLine s)
  pt := fun i => F.pt (secIndex s i)
  inc := fun i => F.inc _ _ (sec_flag s i)
  U := U
  V := V
  r := r

/-- Input on `XY`: the third position is the selected meet `tip`, not `Z`. -/
def Lookup.input {F : Frame R} {U : P} (T : Lookup F U) (r V : P) : Input R where
  g := F.ln 6
  pt := T.pt
  inc := T.pt_inc
  U := U
  V := V
  r := r

/-- Seven actual realizations with a common frame and three sampled labels. -/
structure Family (F : Frame R) (r U V : P) (T : Lookup F U) where
  sec : Fin 6 → Macro R
  term : Macro R
  sec_input : ∀ s, (sec s).input = secInput F r U V s
  term_input : term.input = T.input r V

namespace Family

/-- Retain arbitrary further properties of the *same* seven realizations
(e.g. long robustness on the six true macros, double robustness on terminal). -/
theorem exists_of_inputs {F : Frame R} {r U V : P} {T : Lookup F U}
    (long : Fin 6 → Macro R → Prop) (short : Macro R → Prop)
    (hs : ∀ s, ∃ m, m.input = secInput F r U V s ∧ long s m)
    (ht : ∃ m, m.input = T.input r V ∧ short m) :
    ∃ K : Family F r U V T, (∀ s, long s (K.sec s)) ∧ short K.term := by
  choose m hm hl using hs
  obtain ⟨t, et, hshort⟩ := ht
  exact ⟨⟨m, t, hm, et⟩, hl, hshort⟩

end Family

/-- A transparent view of an input equation on the five non-proof components. -/
structure Reads (m : Macro R) (g : P) (p : Fin 3 → P) (r U V : P) : Prop where
  row : m.d.C.c = g
  point : ∀ i, m.d.C.leaf (some i) = p i
  start : m.d.A.c = r
  mid : m.d.M.c = U
  finish : m.B.c = V

namespace Reads

variable {m : Macro R} {g r U V : P} {p : Fin 3 → P} (e : Reads m g p r U V)

theorem of_input {a : Input R} (h : m.input = a) : Reads m a.g a.pt a.r a.U a.V where
  row := congrArg Input.g h
  point := fun i => congrFun (congrArg Input.pt h) i
  start := congrArg Input.r h
  mid := congrArg Input.U h
  finish := congrArg Input.V h

include e

theorem U_axis : R U (m.B.leaf none) := by
  rw [← e.mid, ← m.axis]; exact m.d.M.flag none

theorem V_axis : R V (m.B.leaf none) := by
  rw [← e.finish]; exact m.B.flag none

theorem U_ne_V : U ≠ V := by rw [← e.mid, ← e.finish]; exact m.uv

theorem U_ray (i : Fin 3) : R U (m.d.M.leaf (some i)) := by
  rw [← e.mid]; exact m.d.M.flag (some i)

theorem point_ray (i : Fin 3) : R (p i) (m.d.M.leaf (some i)) := by
  rw [← e.point i]; exact m.d.cm.link (some i)

theorem U_ne_point (i : Fin 3) : U ≠ p i := by
  rw [← e.mid, ← e.point i]; exact (m.d.cm.apart (some (some i)) none).symm

theorem V_out (i : Fin 3) : R V (m.B.leaf (some i)) := by
  rw [← e.finish]; exact m.B.flag (some i)

theorem point_out (i : Fin 3) : R (p i) (m.B.leaf (some i)) := by
  rw [← e.point i]; exact m.cb.link (some i)

theorem V_ne_point (i : Fin 3) : V ≠ p i := by
  rw [← e.finish, ← e.point i]; exact (m.cb.apart (some (some i)) none).symm

theorem x_row (i : Track) : R (m.d.A.leaf i) r := by
  rw [← e.start]; exact m.d.A.flag i

theorem row_ne_ray (i : Track) : r ≠ m.d.M.leaf i := by
  rw [← e.start]; exact m.d.am.apart none (some i)

theorem zero_row : R (m.d.C.leaf none) g := by rw [← e.row]; exact m.d.C.flag none

theorem row_ne_axis : g ≠ m.B.leaf none := by rw [← e.row]; exact m.cb.apart none (some none)

end Reads

namespace Family

variable {F : Frame R} {r U V : P} {T : Lookup F U} (K : Family F r U V T)

theorem sec_reads (s : Fin 6) :
    Reads (K.sec s) (F.ln (secLine s)) (fun i => F.pt (secIndex s i)) r U V :=
  Reads.of_input (K.sec_input s)

theorem term_reads : Reads K.term (F.ln 6) T.pt r U V := Reads.of_input K.term_input

/-- Common axis, chosen from an *actual macro*, hence defined. -/
def axis : P := K.term.B.leaf none

/-- The representative ray through the `i`th true frame point from `U`. -/
def ray (i : Fin 7) : P := (K.sec (pickSec i)).d.M.leaf (some (pickLeaf i))

/-- The representative *true* ray from `V`; in particular at `6` this is
`VZ`, not `V tip`. -/
def out (i : Fin 7) : P := (K.sec (pickSec i)).B.leaf (some (pickLeaf i))

/-- Seven representatives of the left named slots, plus their marked baseline. -/
def x : Option (Fin 7) → P
  | none => K.term.d.A.leaf none
  | some i => (K.sec (pickSec i)).d.A.leaf (some (pickLeaf i))

theorem ray_U (i : Fin 7) : R U (K.ray i) := (K.sec_reads _).U_ray _

theorem ray_pt (i : Fin 7) : R (F.pt i) (K.ray i) := by
  simpa only [pick_index, ray] using (K.sec_reads (pickSec i)).point_ray (pickLeaf i)

include K in
theorem U_ne_pt (i : Fin 7) : U ≠ F.pt i := by
  simpa only [pick_index] using (K.sec_reads (pickSec i)).U_ne_point (pickLeaf i)

theorem out_V (i : Fin 7) : R V (K.out i) := (K.sec_reads _).V_out _

theorem out_pt (i : Fin 7) : R (F.pt i) (K.out i) := by
  simpa only [pick_index, out] using (K.sec_reads (pickSec i)).point_out (pickLeaf i)

theorem x_row (i : Option (Fin 7)) : R (K.x i) r := by
  cases i with
  | none => exact K.term_reads.x_row none
  | some i => exact (K.sec_reads (pickSec i)).x_row (some (pickLeaf i))

theorem x_axis : R (K.x none) K.axis := by
  change R (K.term.d.A.leaf none) (K.term.B.leaf none)
  rw [← K.term.axis]; exact K.term.d.am.link none

theorem x_ray (i : Fin 7) : R (K.x (some i)) (K.ray i) := (K.sec _).d.am.link _

end Family

/- Lookup uniqueness read directly from a good realization
No genericity and no global existence of joins/meets is used in these lemmas. -/

namespace Reads

variable [Fintype P] {q : ℕ} {G : Plane P q} {m : Macro G.I} {g r U V : P} {p : Fin 3 → P}
  (e : Reads m g p r U V)

include e

theorem read_axis {l : P} (hU : G.I U l) (hV : G.I V l) : m.B.leaf none = l :=
  G.line_unique e.U_ne_V e.U_axis e.V_axis hU hV

theorem read_ray (i : Fin 3) {l : P} (hU : G.I U l) (hp : G.I (p i) l) :
    m.d.M.leaf (some i) = l := G.line_unique (e.U_ne_point i) (e.U_ray i) (e.point_ray i) hU hp

theorem read_out (i : Fin 3) {l : P} (hV : G.I V l) (hp : G.I (p i) l) :
    m.B.leaf (some i) = l := G.line_unique (e.V_ne_point i) (e.V_out i) (e.point_out i) hV hp

theorem read_x (i : Track) {z l : P} (er : m.d.M.leaf i = l)
    (hr : G.I z r) (hl : G.I z l) : m.d.A.leaf i = z :=
  G.meet_unique (e.row_ne_ray i) (e.x_row i) (m.d.am.link i) hr (er ▸ hl)

theorem read_zero {z l : P} (el : m.B.leaf none = l) (hg : G.I z g) (hl : G.I z l) :
    m.d.C.leaf none = z :=
  G.meet_unique e.row_ne_axis e.zero_row (m.cb.link none) hg (el ▸ hl)

end Reads

end Erdos713.WT.JP
