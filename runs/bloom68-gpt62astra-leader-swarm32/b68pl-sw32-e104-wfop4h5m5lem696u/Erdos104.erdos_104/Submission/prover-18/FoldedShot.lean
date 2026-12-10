import Submission.SnapshotCore
import Submission.FoldGeometry
import Submission.MarkedTiles
import Submission.RealizedTiles

/-! The folded alternative of `Shot.calibrated` on the original ordinary placement.
Row labels are precisely `↥T`; the three site types are the global color classes in
cyclic order starting at the owner. Neither rows nor their site labels are copied.
-/

namespace Erdos104.FoldedShot
open Finset SnapshotCore MarkedTiles
noncomputable section

/-- The same pair-to-vector coordinates used by `Shot.fold_data`. -/
abbrev pairToVec := SnapshotCore.plane

/-- Role `r` consists of the original labels of color `v+r` in `Fin 3`. In particular
it has its ordinary subtype `Fintype` when the original site type is finite. -/
abbrev Role {I : Type*} (col : I → Fin 3) (v r : Fin 3) := {i : I // col i = v+r}

variable {E I : Type*}

private theorem role_eq {col : I → Fin 3} {v r t : Fin 3} {i : Role col v r} {j : Role col v t}
    (h : i.val = j.val) : r = t :=
  add_left_cancel (i.prop.symm.trans ((congrArg col h).trans j.prop))

/-- Restrict centers to `T` and read the actual marked slots in cyclic order. -/
def frame (s : Shot E I) (col : I → Fin 3) (v : Fin 3) (T : Finset E)
    (hc : ∀ e ∈ T, ∀ j, col (s.idx e j) = j) : Frame ℝ T (Role col v) where
  center := ⟨fun e => s.o e.val, s.oi.comp Subtype.val_injective⟩
  site := fun _ => ⟨fun i => s.p i.val, s.pi.comp Subtype.val_injective⟩
  mark := fun e r => ⟨s.idx e.val (v+r), hc e.val e.prop (v+r)⟩

section Placement
variable (s : Shot E I) {col : I → Fin 3} {v : Fin 3} {T : Finset E}
  (hc : ∀ e ∈ T, ∀ j, col (s.idx e j) = j)

@[simp] lemma frame_center (e : T) : (frame s col v T hc).center e = s.o e.val := rfl
@[simp] lemma frame_site (r : Fin 3) (i : Role col v r) :
    (frame s col v T hc).site r i = s.p i.val := rfl
@[simp] lemma frame_mark_val (e : T) (r : Fin 3) :
    ((frame s col v T hc).mark e r).val = s.idx e.val (v+r) := rfl

end Placement

/-- Coordinates of the indicated flag of a frame. -/
abbrev atMark {X : Type*} {A : Fin 3 → Type*} (F : Frame ℝ X A) (e : X) (r : Fin 3) :=
  pairToVec (F.site r (F.mark e r))

/-- Extend the actual ghosts to a *proper* ghost at every owner, including inactive
owners. The fallback can never fire on a marked owner (`ghost_at`). -/
def ghost (s : Shot E I) (g : I → ℝ × ℝ) {col : I → Fin 3} {v : Fin 3}
    (i : Role col v 0) : FoldGeometry.V ℝ := by
  classical
  exact pairToVec (if g i.val = s.p i.val then ((s.p i.val).1+1, (s.p i.val).2) else g i.val)

lemma owner_ne_ghost (s : Shot E I) (g : I → ℝ × ℝ) {col : I → Fin 3} {v : Fin 3}
    (i : Role col v 0) : pairToVec (s.p i.val) ≠ ghost s g i := by
  classical
  unfold ghost
  apply plane_injective.ne
  split_ifs with h
  · intro he
    have hx := congrArg Prod.fst he
    dsimp at hx
    linarith
  · exact Ne.symm h

lemma ghost_at (s : Shot E I) (g : I → ℝ × ℝ) {col : I → Fin 3} {v : Fin 3} {T : Finset E}
    (hc : ∀ e ∈ T, ∀ j, col (s.idx e j) = j) (e : T) (hf : s.foldedFlag g v e.val) :
    ghost s g ((frame s col v T hc).mark e 0) = pairToVec (g (s.idx e.val v)) := by
  classical
  simp only [ghost, frame, add_zero, if_neg (hf.2.1 v)]

/-- At a retained row, even the literal (unmodified) original owner ghost works. -/
lemma fold_at (s : Shot E I) (g : I → ℝ × ℝ) {col : I → Fin 3} {v : Fin 3} {T : Finset E}
    (hc : ∀ e ∈ T, ∀ j, col (s.idx e j) = j) (e : T) (hf : s.foldedFlag g v e.val) :
    let F := frame s col v T hc
    FoldGeometry.Fold (atMark F e 0) (pairToVec (g (s.idx e.val v))) (atMark F e 1) (atMark F e 2) := by
  simp only [atMark, frame_site, frame_mark_val, add_zero]
  exact ⟨s.fold_data g v e.val hf⟩

/-- A pair fiber in the `satisfying` convention of `Marks.BlockCount`. It embeds in
the genuine two-circle hit set, so the bound counts centers, not just label triples. -/
theorem pair_cap (s : Shot E I) {col : I → Fin 3} {v : Fin 3} {T : Finset E}
    (hc : ∀ e ∈ T, ∀ j, col (s.idx e j) = j) (r t : Fin 3) (hrt : r ≠ t)
    (i : Role col v r) (j : Role col v t) :
    let F := frame s col v T hc
    (BlockTiles.satisfying fun e => F.mark e r = i ∧ F.mark e t = j).card ≤ 2 := by
  classical
  let Q := univ.filter fun e : T => CircleJacobian.norm2 (s.p i.val - s.o e.val) = 1 ∧
    CircleJacobian.norm2 (s.p j.val - s.o e.val) = 1
  refine (card_le_card (t := Q) ?_).trans
    (hit_pair_cap (fun e : T => s.o e.val) (s.oi.comp Subtype.val_injective) s.p s.pi
      i.val j.val (fun h => hrt (role_eq h)))
  intro e he
  obtain ⟨hi, hj⟩ := (BlockTiles.mem_satisfying ..).mp he
  have hi' : s.idx e.val (v+r) = i.val := congrArg Subtype.val hi
  have hj' : s.idx e.val (v+t) = j.val := congrArg Subtype.val hj
  exact mem_filter.mpr ⟨mem_univ _, hi' ▸ s.hit e.val (v+r), hj' ▸ s.hit e.val (v+t)⟩

/-- Named conclusions for a finite ordinary frame with owner, left, right in roles
`0,1,2`. `left` and `right` have exactly the noncoincidence order used with `Fold`. -/
structure Facts {X : Type*} {A : Fin 3 → Type*} [Fintype X] [∀ r, Fintype (A r)]
    (F : Frame ℝ X A) (g : A 0 → FoldGeometry.V ℝ) (n : ℕ) : Prop where
  size : ∀ r, Fintype.card (A r) ≤ n
  roles : ∀ r t (i : A r) (j : A t), F.site r i = F.site t j → r = t
  units : ∀ e r, StaticGerms.UnitPair (F.center e) (F.site r (F.mark e r))
  owner_ne : ∀ i, pairToVec (F.site 0 i) ≠ g i
  folded : ∀ e, FoldGeometry.Fold (atMark F e 0) (g (F.mark e 0)) (atMark F e 1) (atMark F e 2)
  left : ∀ e, atMark F e 0 ≠ atMark F e 1 ∧ g (F.mark e 0) ≠ atMark F e 1
  right : ∀ e, atMark F e 0 ≠ atMark F e 2 ∧ g (F.mark e 0) ≠ atMark F e 2
  cap : ∀ r t, r ≠ t → ∀ (i : A r) (j : A t),
    (BlockTiles.satisfying fun e => F.mark e r = i ∧ F.mark e t = j).card ≤ 2

/-- Direct registration of the pointwise payload of the calibrated folded branch.
There is no `Fintype E` premise: the retained native row IDs already form a finset.
In particular `Fintype.card ↥T = T.card` by `Fintype.card_coe`, with no density loss. -/
theorem register [Fintype I] (s : Shot E I) (g : I → ℝ × ℝ) (col : I → Fin 3)
    (v : Fin 3) (T : Finset E)
    (H : ∀ e ∈ T, s.foldedFlag g v e ∧ ∀ j, col (s.idx e j) = j) :
    Facts (frame s col v T (fun e he => (H e he).2)) (ghost s g) (Fintype.card I) := by
  let hc := fun e he => (H e he).2
  let F := frame s col v T hc
  have sep (r t : Fin 3) (i : Role col v r) (j : Role col v t) (h : F.site r i = F.site t j) :
      r = t := role_eq (s.pi h)
  have sepMark (e : T) {r t : Fin 3} (h : r ≠ t) : atMark F e r ≠ atMark F e t :=
    plane_injective.ne (fun he => h (sep r t _ _ he))
  have gAt (e : T) := ghost_at s g hc e (H e.val e.prop).1
  have gSep (e : T) (r : Fin 3) : ghost s g (F.mark e 0) ≠ atMark F e r := by
    rw [gAt e]; exact plane_injective.ne ((H e.val e.prop).1.2.1 (v+r))
  refine ⟨fun _ => Fintype.card_le_of_injective _ Subtype.val_injective, sep, ?_,
    owner_ne_ghost s g, ?_, fun e => ⟨sepMark e (by decide), gSep e 1⟩,
    fun e => ⟨sepMark e (by decide), gSep e 2⟩, pair_cap s hc⟩
  · intro e r
    have hit := s.hit e.val (v+r)
    dsimp [F,frame,StaticGerms.UnitPair,CircleJacobian.norm2] at hit ⊢
    linear_combination hit
  · intro e
    rw [gAt e]
    exact fold_at s g hc e (H e.val e.prop).1

end
end Erdos104.FoldedShot
