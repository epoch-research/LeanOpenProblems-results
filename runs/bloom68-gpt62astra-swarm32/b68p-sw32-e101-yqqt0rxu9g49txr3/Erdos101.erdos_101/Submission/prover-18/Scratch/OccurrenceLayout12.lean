import Submission.Scratch.OccurrenceStrict12

/-! # Strict f558 layout of real events and named line incidences
Only seat zero at the current class representative is genuine. The line roster is exactly
the union of the four parent names of all actual event rows. The spatial event code directly
enumerates cells; different events have distinct physical sites. -/
noncomputable section
open Set Function MeasureTheory Classical
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid.Physical
variable {M : ℝ≥0} {N : Type*} {d : N → Stencil M} {h : ℝ}

@[irreducible] def seat : (Occ × ℕ) ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
@[irreducible] def site : Cell ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
def issue (a : Occ) : ℕ := seat (a,0)
def readLine (n : ℕ) : Occ := (seat.symm n).1
@[simp] theorem readLine_issue (a : Occ) : readLine (issue a) = a := by simp [readLine,issue]
theorem issue_injective : Injective issue := fun _ _ H => congrArg Prod.fst (seat.injective H)

def roster (d : N → Stencil M) (h : ℝ) (x : Space M) : Set ℕ := seat.symm ⁻¹' Pad.active (L d h x)

theorem roster_mem {x : Space M} {n : ℕ} : n ∈ roster d h x ↔ readLine n ∈ L d h x ∧ (seat.symm n).2 = 0 := Iff.rfl
@[simp] theorem issue_mem {x : Space M} {a : Occ} : issue a ∈ roster d h x ↔ a ∈ L d h x := by simp [roster,Pad.active,issue]
theorem live_recover {x : Space M} {n : ℕ} (hn : n ∈ roster d h x) : issue (readLine n) = n := by
  change seat _ = _; apply seat.eq_symm_apply.mp; exact Prod.ext rfl (roster_mem.mp hn).2.symm

def layout (d : N → Stencil M) {h : ℝ} (hh : 0 < h) : Ordinary29.Layout (Space M) where
  line := roster d h
  event x := site.symm ⁻¹' E d h x
  m x i := (graph h x (readLine i)).1
  b x i := (graph h x (readLine i)).2
  u _ _ := 0
  slot _ i := (readLine i).2
  pos x e := point h x (site.symm e)
  edge x e k := issue (edge x (site.symm e) k)
  hline i := (measurableSet_L d h (readLine i)).inter (MeasurableSet.const _)
  hevent i := measurableSet_E d h (site.symm i)
  hm _ := (measurable_graph _ _).fst
  hb _ := (measurable_graph _ _).snd
  hu _ := measurable_const
  hslot _ := measurable_const
  hpos _ := measurable_point _ _
  hedge e k := (measurable_of_countable issue).comp (measurable_edge (site.symm e) k)
  live x e he k := issue_mem.mpr ⟨he.1,site.symm e,k,he.2,rfl⟩
  finiteLines x B := by
    by_cases hg : Good d h x
    · exact ((hg.2 B).image issue).subset (fun n hn => ⟨readLine n,⟨(roster_mem.mp hn.1).1.2,hn.2⟩,live_recover hn.1⟩)
    · exact Set.finite_empty.subset (fun _ hn => (hg (roster_mem.mp hn.1).1.1).elim)
  finiteEvents x R := ((box h R).finite_toSet.image site).subset (fun e he => ⟨site.symm e,point_box hh x _ he.2.1 he.2.2,site.apply_symm_apply _⟩)

theorem roster_iff_used (hh : 0 < h) (x : Space M) (i : ℕ) :
    i ∈ (layout d hh).line x ↔ ∃ e ∈ (layout d hh).event x, ∃ k, (layout d hh).edge x e k = i := by
  constructor
  · intro hi; obtain ⟨hg,c,k,hc,hp⟩ := (roster_mem.mp hi).1
    refine ⟨site c, by change site.symm (site c) ∈ E d h x; simpa using (show c ∈ E d h x from ⟨hg,hc⟩),k,?_⟩
    change issue (edge x (site.symm (site c)) k) = i; rw [Equiv.symm_apply_apply]; exact (congrArg issue hp).trans (live_recover hi)
  · rintro ⟨e,he,k,rfl⟩; exact (layout d hh).live x e he k

/-- Old-to-new event reindex, also at inactive cells. -/
def cellPerm (h : ℝ) (v : Plane) (x : Space M) : Equiv.Perm Cell where
  toFun c := c - Phase.carry h v x.1
  invFun := eventBack h v x
  left_inv _ := sub_add_cancel ..
  right_inv _ := add_sub_cancel_right ..

def eventPerm (h : ℝ) (v : Plane) (x : Space M) : Equiv.Perm ℕ := site.symm.trans ((cellPerm h v x).trans site)

theorem eventPerm_val (h : ℝ) (v : Plane) (x : Space M) (i : ℕ) : eventPerm h v x i = site (site.symm i - Phase.carry h v x.1) := rfl

theorem eventPerm_add (hh : h ≠ 0) (v w : Plane) (x : Space M) (i : ℕ) : eventPerm h (v+w) x i = eventPerm h v (move h w x) (eventPerm h w x i) := by
  simp only [eventPerm_val,Equiv.symm_apply_apply]; apply congrArg site
  change site.symm i - Phase.carry h (v+w) x.1 = site.symm i - Phase.carry h w x.1 - Phase.carry h v (Phase.rot h w x.1)
  rw [←Phase.carry_add hh]; abel

def eventNames (d : N → Stencil M) {h : ℝ} (hh : 0 < h) : letI := action M hh.ne'; Ordinary29.NameMove (Γ := Plane) (layout d hh).event := by
  letI := action M hh.ne'
  refine ⟨eventPerm h,?_,?_,eventPerm_add hh.ne',?_⟩
  · intro i; exact (measurable_of_countable (fun z : Cell => site (site.symm i - z))).comp ((Phase.measurable_carry h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  · intro x i; simp only [eventPerm_val,Phase.carry_zero,sub_zero,Equiv.apply_symm_apply]
  · intro v x i
    change site.symm (eventPerm h v x i) ∈ E d h (move h v x) ↔ site.symm i ∈ E d h x
    simp only [eventPerm_val,Equiv.symm_apply_apply,E,mem_ofPred_eq,good_move_iff hh.ne',event_move_iff,eventBack,sub_add_cancel]

def linePerm (d : N → Stencil M) {h : ℝ} (hh : h ≠ 0) (v : Plane) (x : Space M) : Equiv.Perm ℕ :=
  seat.symm.trans ((Pad.extend (partialRename (d := d) hh v x)).trans seat)

private theorem pad_id {I : Type*} {A B : Set I} (e : A ≃ B) (hb : B=A) (he : ∀ a, (e a).val = a.val) (p : I × ℕ) : Pad.extend e p = p := by
  subst B; have H : e = Equiv.refl _ := Equiv.ext fun a => Subtype.ext (he a)
  rw [H,Pad.extend_refl]
private theorem pad_comp {I : Type*} {A B C D : Set I} (e : A ≃ B) (f : B ≃ C) (g : A ≃ D)
    (hd : D=C) (he : ∀ a, (g a).val = (f (e a)).val) (p : I × ℕ) : Pad.extend g p = Pad.extend f (Pad.extend e p) := by
  subst D; have H : g = e.trans f := Equiv.ext fun a => Subtype.ext (he a)
  rw [H,Pad.extend_trans]

theorem linePerm_val (d : N → Stencil M) (hh : h ≠ 0) (v : Plane) (x : Space M) (i : ℕ) :
    linePerm d hh v x i = seat (Pad.extend (partialRename (d := d) hh v x) (seat.symm i)) := rfl

theorem linePerm_add (hh : h ≠ 0) (d : N → Stencil M) (v w : Plane) (x : Space M) (i : ℕ) :
    linePerm d hh (v+w) x i = linePerm d hh v (move h w x) (linePerm d hh w x i) := by
  simp only [linePerm_val,Equiv.symm_apply_apply]; apply congrArg seat
  exact pad_comp _ _ _ (congrArg (L d h) (move_add hh v w x).symm) (fun a => forth_add hh v w a.prop) _

def lineNames (d : N → Stencil M) {h : ℝ} (hh : 0 < h) : letI := action M hh.ne'; Ordinary29.NameMove (Γ := Plane) (layout d hh).line := by
  letI := action M hh.ne'
  refine ⟨linePerm d hh.ne',?_,?_,linePerm_add hh.ne' d,?_⟩
  · intro i; apply (measurable_of_countable seat).comp
    exact Pad.measurable_extend (fun z : Plane × Space M => L d h z.2) (fun z => L d h (move h z.1 z.2))
      (fun z => partialRename hh.ne' z.1 z.2) (fun z a => forth h z.1 z.2 a) (fun _ _ _ => rfl)
      (fun a => measurable_snd (measurableSet_L d h a)) (fun a => measurable_move h (measurableSet_L d h a)) (measurable_forth h) (seat.symm i)
  · intro x i; rw [linePerm_val,pad_id (partialRename (d := d) hh.ne' 0 x) (congrArg (L d h) (move_zero h x)) (fun a => forth_zero hh.ne' a.prop),Equiv.apply_symm_apply]
  · intro v x i; change seat.symm (linePerm d hh.ne' v x i) ∈ Pad.active (L d h (move h v x)) ↔ _
    rw [linePerm_val,Equiv.symm_apply_apply]; exact Pad.extend_active _ _

theorem linePerm_issue (hh : h ≠ 0) (v : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) :
    linePerm d hh v x (issue a) = issue (forth h v x a) := by simp [linePerm,issue,Pad.extend_zero _ ha]

theorem readLine_move (hh : h ≠ 0) (v : Plane) {x : Space M} {i : ℕ} (hi : i ∈ roster d h x) :
    readLine (linePerm d hh v x i) = forth h v x (readLine i) := by
  conv_lhs => rw [←live_recover hi,linePerm_issue hh v (roster_mem.mp hi).1,readLine_issue]

end Erdos101.OccurrenceGrid.Physical
