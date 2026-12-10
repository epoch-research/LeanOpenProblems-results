import Submission.NonFano.NFChartEncoding

/-! # The robust pencil chart of a frame anchor

A defined entry is witnessed entirely by real lines, with the relevant
point joins and line meets unique in the ambient graph. Rows, columns and
symbols use the same padded alphabet, but column cancellation is claimed
only for the entries with such witnesses.
-/

namespace NonFano.Geo.FrameChart
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {D : ℕ}

/-- A witnessed cell. The row, column, and symbol are three non-diagonal
lines meeting at `P`. Any two of them determine `P` uniquely, and each is
the unique join of `P` with its pencil center. -/
@[ext] structure Corner (a : Anchor G) where
  R : V
  C : V
  T : V
  P : V
  rowJoin : UniqueAt G a.x P R
  colJoin : UniqueAt G a.y P C
  symJoin : UniqueAt G a.z P T
  meetRC : UniqueAt G R C P
  meetRT : UniqueAt G R T P
  meetCT : UniqueAt G C T P
  off_diag : R ≠ a.1 ∧ C ≠ a.1 ∧ T ≠ a.1

namespace Corner
variable {a : Anchor G}

def row (w : Corner a) (E : Pencils G D) := E.code a.x w.R
def col (w : Corner a) (E : Pencils G D) := E.code a.y w.C
def sym (w : Corner a) (E : Pencils G D) := E.code a.z w.T

private lemma sameR (E : Pencils G D) {u v : Corner a} (h : u.row E = v.row E) : u.R = v.R :=
  E.inj u.rowJoin.left v.rowJoin.left h
private lemma sameC (E : Pencils G D) {u v : Corner a} (h : u.col E = v.col E) : u.C = v.C :=
  E.inj u.colJoin.left v.colJoin.left h
private lemma sameT (E : Pencils G D) {u v : Corner a} (h : u.sym E = v.sym E) : u.T = v.T :=
  E.inj u.symJoin.left v.symJoin.left h

lemma eq_of_row_col (E : Pencils G D) {u v : Corner a}
    (hr : u.row E = v.row E) (hc : u.col E = v.col E) : u = v := by
  have er := sameR E hr
  have ec := sameC E hc
  have ep := u.meetRC.output_eq v.meetRC er ec
  exact Corner.ext er ec (u.symJoin.output_eq v.symJoin rfl ep) ep

lemma eq_of_row_sym (E : Pencils G D) {u v : Corner a}
    (hr : u.row E = v.row E) (ht : u.sym E = v.sym E) : u = v := by
  have er := sameR E hr
  have et := sameT E ht
  have ep := u.meetRT.output_eq v.meetRT er et
  exact Corner.ext er (u.colJoin.output_eq v.colJoin rfl ep) et ep

lemma eq_of_col_sym (E : Pencils G D) {u v : Corner a}
    (hc : u.col E = v.col E) (ht : u.sym E = v.sym E) : u = v := by
  have ec := sameC E hc
  have et := sameT E ht
  have ep := u.meetCT.output_eq v.meetCT ec et
  exact Corner.ext (u.rowJoin.output_eq v.rowJoin rfl ep) ec et ep

end Corner

/-- Column and symbol are each injective on the witnesses of a fixed row.
Extend that pair of injections to a permutation of `Fin D`. -/
private lemma extend_row (E : Pencils G D) (a : Anchor G) (r : Fin D) :
    ∃ σ : Equiv.Perm (Fin D), ∀ w : Corner a, w.row E = r → σ (w.col E) = w.sym E := by
  let I := {w : Corner a // w.row E = r}
  have hi : Function.Injective (fun w : I => w.val.col E) := fun u v h =>
    Subtype.ext (Corner.eq_of_row_col E (u.property.trans v.property.symm) h)
  have hj : Function.Injective (fun w : I => w.val.sym E) := fun u v h =>
    Subtype.ext (Corner.eq_of_row_sym E (u.property.trans v.property.symm) h)
  let : Finite I := Finite.of_injective _ hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hi hj
  exact ⟨σ,fun w hw => hσ ⟨w,hw⟩⟩

private noncomputable def complete (E : Pencils G D) (a : Anchor G) (r : Fin D) :=
  (extend_row E a r).choose

private lemma complete_at (E : Pencils G D) {a : Anchor G} (w : Corner a) :
    complete E a (w.row E) (w.col E) = w.sym E :=
  (extend_row E a (w.row E)).choose_spec w rfl

/-- The padded chart, retaining exactly the witnessed cells as `defined`.
The extension is made separately for each row, not as a Latin completion. -/
noncomputable def chart (E : Pencils G D) (a : Anchor G) : Chart D where
  perm := complete E a
  defined r c := ∃ w : Corner a, w.row E = r ∧ w.col E = c
  col := by
    rintro r s c ⟨u,rfl,huc⟩ ⟨v,rfl,hvc⟩ he
    have hc := huc.trans hvc.symm
    have ht : u.sym E = v.sym E := by
      rw [← complete_at E u, ← complete_at E v, huc, hvc]
      exact he
    exact congrArg (fun w : Corner a => w.row E) (Corner.eq_of_col_sym E hc ht)

lemma chart_at (E : Pencils G D) {a : Anchor G} (w : Corner a) :
    (chart E a).defined (w.row E) (w.col E) ∧
    (chart E a).perm (w.row E) (w.col E) = w.sym E :=
  ⟨⟨w,rfl,rfl⟩,complete_at E w⟩

/-- Whenever the Fano indices prescribe a side triple through a base, all
six uniqueness tests and the diagonal exclusion for a chart entry pass. -/
def Frame.corner (q : Frame G) (i : Fin 7) (r c t : Fin 6)
    (hx : 4 ≠ i ∧ 4 ∈ fanoRow r.castSucc ∧ i ∈ fanoRow r.castSucc := by decide)
    (hy : 5 ≠ i ∧ 5 ∈ fanoRow c.castSucc ∧ i ∈ fanoRow c.castSucc := by decide)
    (hz : 6 ≠ i ∧ 6 ∈ fanoRow t.castSucc ∧ i ∈ fanoRow t.castSucc := by decide)
    (hs : r ≠ c ∧ r ≠ t ∧ c ≠ t := by decide) : Corner q.anchor where
  R := q.l r.castSucc
  C := q.l c.castSucc
  T := q.l t.castSucc
  P := q.p i
  rowJoin := q.good.joinAt 4 i _ hx
  colJoin := q.good.joinAt 5 i _ hy
  symJoin := q.good.joinAt 6 i _ hz
  meetRC := q.good.meetAt r c i ⟨hs.1,hx.2.2,hy.2.2⟩
  meetRT := q.good.meetAt r t i ⟨hs.2.1,hx.2.2,hz.2.2⟩
  meetCT := q.good.meetAt c t i ⟨hs.2.2,hy.2.2,hz.2.2⟩
  off_diag := ⟨q.good.2.1.ne (Fin.castSucc_ne_last r), q.good.2.1.ne (Fin.castSucc_ne_last c),
    q.good.2.1.ne (Fin.castSucc_ne_last t)⟩

private lemma rect_of_cross {T : Chart D} {r s c c' : Fin D}
    (h₁ : T.perm r c = T.perm s c') (h₂ : T.perm r c' = T.perm s c) : T.rect r s c := by
  change (T.perm s).symm (T.perm r ((T.perm s).symm (T.perm r c))) = c
  rw [h₁, Equiv.symm_apply_apply, h₂, Equiv.symm_apply_apply]

/-- The four base points supply the four originally defined entries, with
`AD,BC` the two symbols and `BD` the other column. -/
lemma frame_passes (E : Pencils G D) (q : Frame G) :
    let u := q.triple E
    let T := chart E q.anchor
    T.defined u.1 u.2.2 ∧ T.rect u.1 u.2.1 u.2.2 := by
  have hA := chart_at E (q.corner 0 0 2 4)
  have hB := chart_at E (q.corner 1 0 3 5)
  have hC := chart_at E (q.corner 2 1 2 5)
  have hD := chart_at E (q.corner 3 1 3 4)
  exact ⟨hA.1, rect_of_cross (c' := E.code (q.p 5) (q.l 3))
    (hA.2.trans hD.2.symm) (hB.2.trans hC.2.symm)⟩

end NonFano.Geo.FrameChart
