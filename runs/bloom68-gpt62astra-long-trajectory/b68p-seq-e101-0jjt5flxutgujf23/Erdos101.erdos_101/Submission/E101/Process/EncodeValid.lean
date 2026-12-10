import Submission.E101.Process.EncodeBasic

/-! # Reading validity and capped lifts from the finite code

The one-sided inequalities (mesh separation, port gap, nonwitness guard)
are in the coordinates of the *shifted* lab. The strict finite guard can
be weakened to `≤` for passage to a limit. `ExactPatchLift` realizes an
arbitrary finite set of live cells in **one** capped drawing, with no
unused names, not by independent choices of drawings for different flags.
-/
namespace E101.Process
open Finset
open scoped Classical
noncomputable section

variable {gap c B : ℝ} (S : Restart.Sample gap c B) (g : Cell)

theorem root_same_refl_iff (i : Flag) : (rootCode S g).same i i = true ↔
    (rootCode S g).live i.1 = true := by
  rw [root_same_iff, root_live_iff]
  exact ⟨fun ⟨r,_,h,_,_⟩ => ⟨r,h⟩, fun ⟨r,h⟩ => ⟨r,r,h,h,rfl⟩⟩

theorem root_same_symm (i j : Flag) : (rootCode S g).same i j = (rootCode S g).same j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [root_same_iff]
  exact ⟨fun ⟨r,s,hr,hs,e⟩ => ⟨s,r,hs,hr,e.symm⟩, fun ⟨r,s,hr,hs,e⟩ => ⟨s,r,hs,hr,e.symm⟩⟩

theorem root_same_trans {i j k : Flag} (hij : (rootCode S g).same i j = true)
    (hjk : (rootCode S g).same j k = true) : (rootCode S g).same i k = true := by
  obtain ⟨r,s,hr,hs,e⟩ := (root_same_iff S g i j).1 hij
  obtain ⟨s',t,hs',ht,e'⟩ := (root_same_iff S g j k).1 hjk
  rw [siteCell_injective S (hs'.trans hs.symm)] at e'
  exact (root_same_iff S g i k).2 ⟨r,t,hr,ht,e.trans e'⟩

/-- A positive equality bit implies *both* flags are used, and equality
of the complete metric wire reading, in the current lab. -/
theorem root_same_data {i j : Flag} (h : (rootCode S g).same i j = true) :
    (rootCode S g).live i.1 = true ∧ (rootCode S g).live j.1 = true ∧
    (rootCode S g).vel i = (rootCode S g).vel j ∧ (rootCode S g).off i = (rootCode S g).off j := by
  obtain ⟨r,s,hr,hs,e⟩ := (root_same_iff S g i j).1 h
  exact ⟨(root_live_iff S g i.1).2 ⟨r,hr⟩, (root_live_iff S g j.1).2 ⟨s,hs⟩,
    by rw [root_vel_of_cell S g i hr, root_vel_of_cell S g j hs, e],
    by rw [root_off_of_cell S g i hr, root_off_of_cell S g j hs, e]⟩

theorem root_same_at_live (p : Cell) (hp : (rootCode S g).live p = true) (k l : Role) :
    (rootCode S g).same (p,k) (p,l) = true ↔ k = l := by
  obtain ⟨r, hr⟩ := (root_live_iff S g p).1 hp
  exact (root_same_of_cells S g _ _ hr hr).trans (S.D.slot r).injective.eq_iff

theorem root_separated {p q : Cell} (hp : (rootCode S g).live p = true)
    (hq : (rootCode S g).live q = true) (ne : p ≠ q) :
    1 ≤ dist ((rootCode S g).pos p) ((rootCode S g).pos q) := by
  obtain ⟨r,hr⟩ := (root_live_iff S g p).1 hp
  obtain ⟨s,hs⟩ := (root_live_iff S g q).1 hq
  rw [root_pos_of_cell S g p hr, root_pos_of_cell S g q hs, dist_sub_right]
  apply S.good.separated
  rintro rfl; exact ne (add_left_cancel (hr.symm.trans hs))

theorem root_cross_vel {i j : Flag} (hi : (rootCode S g).live i.1 = true)
    (hj : (rootCode S g).live j.1 = true) (ord : i.2 < j.2) :
    (rootCode S g).vel i + gap ≤ (rootCode S g).vel j := by
  obtain ⟨r,hr⟩ := (root_live_iff S g i.1).1 hi
  obtain ⟨s,hs⟩ := (root_live_iff S g j.1).1 hj
  rw [root_vel_of_cell S g i hr, root_vel_of_cell S g j hs]
  let T := S.good.ports.some
  exact (add_le_add (T.hits r (mem_univ r) i.2).2 (le_refl gap)).trans
    ((T.gaps _ _ ord).trans (T.hits s (mem_univ s) j.2).1)

theorem root_role_of_same (hg : 0 < gap) {i j : Flag} (h : (rootCode S g).same i j = true) :
    i.2 = j.2 := by
  obtain ⟨hi,hj,eq,_⟩ := root_same_data S g h
  by_contra ne
  rcases lt_or_gt_of_ne ne with ord | ord
  · linarith only [root_cross_vel S g hi hj ord, eq, hg]
  · linarith only [root_cross_vel S g hj hi ord, eq, hg]

/-- The true signed vertical residual is invariant under a common shift.
All four negative bits at a live site guard against this used wire. -/
theorem root_nonwitness {p : Cell} {i : Flag} (hp : (rootCode S g).live p = true)
    (hi : (rootCode S g).live i.1 = true) (other : ∀ k : Role, (rootCode S g).same (p,k) i = false) :
    1 < |((rootCode S g).pos p).2 - (rootCode S g).vel i * ((rootCode S g).pos p).1 -
      (rootCode S g).off i| := by
  obtain ⟨r,hr⟩ := (root_live_iff S g p).1 hp
  obtain ⟨s,hs⟩ := (root_live_iff S g i.1).1 hi
  have guard := S.good.shield.guard r (mem_univ _) (S.D.slot s i.2) (mem_univ _) (by
    intro k e
    have bit := (root_same_of_cells S g (p,k) i hr hs).2 e
    simp [other k] at bit)
  rw [root_pos_of_cell S g p hr, root_vel_of_cell S g i hs, root_off_of_cell S g i hs]
  convert guard using 2
  dsimp only [Prod.snd_sub, Prod.fst_sub, FourDiagram.residual, rootOff]; ring

/-- A joint exact metric lift of the specified live cells. The row type is
literally `P` and *every* name in `W` occurs in a slot. `D.cap` is global:
it bounds concurrency even at points other than the specified sites. -/
structure ExactPatchLift (x : Code) (P : Finset Cell) where
  W : Type
  [finW : Fintype W]
  D : FourDiagram W P
  used : ∀ w, ∃ (p : P) (k : Role), D.slot p k = w
  pos_eq : ∀ p : P, D.pos p = x.pos p
  vel_eq : ∀ (p : P) (k : Role), D.vel (D.slot p k) = x.vel (p,k)
  off_eq : ∀ (p : P) (k : Role), D.off (D.slot p k) = x.off (p,k)
  same_iff : ∀ (p q : P) (k l : Role), x.same (p,k) (q,l) = true ↔ D.slot p k = D.slot q l

attribute [instance] ExactPatchLift.finW

private def pullRows {W R A : Type*} [Fintype W] (D : FourDiagram W R) (f : A ↪ R) :
    FourDiagram W A where
  __ := D
  pos p := D.pos (f p)
  slot p := D.slot (f p)
  pos_inj := D.pos_inj.comp f.injective
  on_wire p := D.on_wire (f p)

/-- Exact lift of *any* finite list of selected cells (take the live filter
of an arbitrary window). This also witnesses metric liftability with any
positive error tolerance, simultaneously for the positions, velocities,
intercepts, and all Boolean equalities. -/
def root_patchLift (P : Finset Cell) (hP : ∀ p ∈ P, (rootCode S g).live p = true) :
    ExactPatchLift (rootCode S g) P := by
  have existsRow (p : P) := (root_live_iff S g p).1 (hP _ p.property)
  let row (p : P) := (existsRow p).choose
  have addr (p : P) : siteCell S (row p) = g + p.val := (existsRow p).choose_spec
  let T := S.D.recenterScale ((g.1 : ℝ), (g.2 : ℝ)) 1 zero_lt_one
  let A := univ.image row
  let U := T.witnessWires A
  let E := T.crop U A (fun r hr k => FourDiagram.mem_witnessWires.2 ⟨r,hr,k,rfl⟩)
  let f : P ↪ A := ⟨fun p => ⟨row p, mem_image_of_mem _ (mem_univ p)⟩, by
    intro p q e
    apply Subtype.ext; apply add_left_cancel (a := g)
    rw [← addr p, ← addr q, show row p = row q from congrArg Subtype.val e]⟩
  refine { W := U, D := pullRows E f, used := ?_, pos_eq := ?_, vel_eq := ?_, off_eq := ?_, same_iff := ?_ }
  · intro w
    obtain ⟨r,hr,k,hw⟩ := FourDiagram.mem_witnessWires.1 w.property
    obtain ⟨p,_,rfl⟩ := mem_image.1 hr
    exact ⟨p,k,Subtype.ext hw⟩
  · intro p
    rw [root_pos_of_cell S g p (addr p)]
    change (1:ℝ) • _ = _; exact one_smul _ _
  · intro p k
    exact (root_vel_of_cell S g (p,k) (addr p)).symm
  · intro p k
    rw [root_off_of_cell S g (p,k) (addr p)]
    change 1 * (S.D.vel (S.D.slot (row p) k) * (g.1 : ℝ) + S.D.off (S.D.slot (row p) k) - g.2) = _
    unfold rootOff; ring
  · intro p q k l
    rw [root_same_of_cells S g (p,k) (q,l) (addr p) (addr q)]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

/-- No assumption on the finite observation window: realize precisely the
cells marked live there. -/
def root_windowLift (P : Finset Cell) :
    ExactPatchLift (rootCode S g) (P.filter (fun p => (rootCode S g).live p = true)) :=
  root_patchLift S g _ fun _ hp => (mem_filter.1 hp).2

end
end E101.Process
