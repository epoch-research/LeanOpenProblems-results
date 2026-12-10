import Submission.Scratch.OccurrenceExtract12
import Submission.Scratch.OccurrencePad12

/-! # Strict total measurable name changes for the physical register
Outside a strictly translation-invariant conull Borel set both active masks are empty.
No exceptional set depends on a requested real translation. -/
noncomputable section
open Set Function MeasureTheory Classical
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid.Physical
variable {M : ℝ≥0} {N : Type*} {d : N → Stencil M} {h : ℝ}

@[instance_reducible] def action (M : ℝ≥0) {h : ℝ} (hh : h ≠ 0) : AddAction Plane (Space M) where
  vadd := move h
  zero_vadd := move_zero h
  add_vadd g v x := (move_add hh g v x).symm

def Good (d : N → Stencil M) (h : ℝ) (x : Space M) : Prop := x.2.1 ∈ hull h d ∧ ∀ B : ℝ, (slab h B x).Finite

theorem measurableSet_good (d : N → Stencil M) (h : ℝ) : MeasurableSet {x | Good d h x} := by
  have H (x : Space M) : (∀ B : ℝ, (slab h B x).Finite) ↔ ∀ n : ℕ, slabCount h n x < ∞ := by
    constructor
    · exact fun H n => Measure.count_apply_lt_top.mpr (H n)
    · intro H B; exact (Measure.count_apply_lt_top.mp (H ⌈B⌉₊)).subset fun _ hi => ⟨hi.1,hi.2.trans (Nat.le_ceil _)⟩
  simp only [Good,H,Set.ofPred_and,Set.ofPred_forall]
  exact ((measurable_fst.comp measurable_snd) isClosed_closure.measurableSet).inter (MeasurableSet.iInter fun _ => measurableSet_lt (measurable_slabCount _ _) measurable_const)

theorem good_ae {C : ℝ} {μ : Measure (Space M)} (r : Result d h C μ) : ∀ᵐ x ∂μ, Good d h x := r.hull_ae.and r.finite_lines

theorem abs_slope (h : ℝ) (x : Space M) (a : Occ) : |(graph h x a).1| ≤ M := abs_le.mpr ((x.2.1.1 a.1).2.2 a.2).prop

theorem good_move (hh : h ≠ 0) (v : Plane) {x : Space M} (hx : Good d h x) : Good d h (move h v x) := by
  refine ⟨shift_mem_hull hx.1 _,?_⟩
  intro B; let e := lineEquivalence h v x (equivalence_hull hx.1)
  let F := slab h (B+M*|v.1|+|v.2|) x
  have hf : F.Finite := hx.2 _
  have sub : lineBack h v x '' slab h B (move h v x) ⊆ F := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨(e ⟨a,ha.1⟩).prop,?_⟩
    let l := graph h x (lineBack h v x a)
    have Hv := ha.2; change |(graph h (move h v x) a).2| ≤ B at Hv
    rw [graph_move hh v hx.1 ha.1] at Hv
    change |l.2+l.1*v.1-v.2| ≤ B at Hv
    calc |l.2| = |(l.2+l.1*v.1-v.2) - l.1*v.1 + v.2| := by ring_nf
         _ ≤ |l.2+l.1*v.1-v.2| + |l.1*v.1| + |v.2| := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
         _ ≤ _ := by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right (show |l.1| ≤ M from abs_slope _ _ _) (abs_nonneg v.1)]
  exact (hf.subset sub).of_finite_image (fun a ha b hb H => congrArg Subtype.val (e.injective (show e ⟨a,ha.1⟩ = e ⟨b,hb.1⟩ from Subtype.ext H)))

theorem good_move_iff (hh : h ≠ 0) (v : Plane) (x : Space M) : Good d h (move h v x) ↔ Good d h x :=
  ⟨fun hx => by simpa only [move_add hh,neg_add_cancel,move_zero] using good_move hh (-v) hx,good_move hh v⟩

def L (d : N → Stencil M) (h : ℝ) (x : Space M) : Set Occ := {a | Good d h x ∧ line h x a}
def E (d : N → Stencil M) (h : ℝ) (x : Space M) : Set Cell := {c | Good d h x ∧ event h x c}

theorem measurableSet_L (d : N → Stencil M) (h : ℝ) (a : Occ) : MeasurableSet {x | a ∈ L d h x} := (measurableSet_good d h).inter (measurableSet_line _ _)
theorem measurableSet_E (d : N → Stencil M) (h : ℝ) (a : Cell) : MeasurableSet {x | a ∈ E d h x} := (measurableSet_good d h).inter (measurableSet_event _ _)

/-- Forward change of original names. This coordinate formula is total; only its active
restriction is a bijection. The padded extension will handle inactive seats separately. -/
def forth (h : ℝ) (v : Plane) (x : Space M) (a : Occ) : Occ := parent (move h v x).2.1 (back (-Phase.carry h v x.1) a)

theorem measurable_forth (h : ℝ) (a : Occ) : Measurable (fun z : Plane × Space M => forth h z.1 z.2 a) := by
  have H : Measurable (fun t : Occ × Book M => parent t.2 t.1) := measurable_from_prod_countable_right fun i => (continuous_parent i).measurable
  have m := (Phase.measurable_carry h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) : Measurable (fun z : Plane × Space M => (z.1,z.2.1)))
  exact H.comp (((measurable_of_countable (fun z : Cell => back (-z) a)).comp m).prodMk (measurable_fst.comp (measurable_snd.comp (measurable_move h))))

theorem forth_live (hh : h ≠ 0) (v : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) : forth h v x a ∈ L d h (move h v x) :=
  ⟨good_move hh v ha.1,((lineEquivalence h v x (equivalence_hull ha.1.1)).symm ⟨a,ha.2⟩).prop⟩

theorem back_forth (v : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) : lineBack h v x (forth h v x a) = a :=
  congrArg Subtype.val ((lineEquivalence h v x (equivalence_hull ha.1.1)).apply_symm_apply ⟨a,ha.2⟩)

theorem graph_forth (hh : h ≠ 0) (v : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) :
    graph h (move h v x) (forth h v x a) = rootLine v (graph h x a) := by
  rw [graph_move hh v ha.1.1 (forth_live hh v ha).2,back_forth v ha]

def partialRename (hh : h ≠ 0) (v : Plane) (x : Space M) : L d h x ≃ L d h (move h v x) :=
  Equiv.ofBijective (fun a => ⟨forth h v x a, forth_live hh v a.prop⟩) (by
    constructor
    · intro a b H; apply Subtype.ext
      simpa only [back_forth v a.prop,back_forth v b.prop] using congrArg (fun i : L d h (move h v x) => lineBack h v x i) H
    · intro b; have hg := (good_move_iff hh v x).mp b.prop.1
      let e := lineEquivalence h v x (equivalence_hull hg.1)
      exact ⟨⟨(e ⟨b.val,b.prop.2⟩).val,hg,(e ⟨b.val,b.prop.2⟩).prop⟩,Subtype.ext (congrArg (fun i : {a // line h (move h v x) a} => i.val) (e.symm_apply_apply ⟨b.val,b.prop.2⟩))⟩)

@[simp] theorem partialRename_val (hh : h ≠ 0) (v : Plane) (x : Space M) (a : L d h x) :
    (partialRename hh v x a).val = forth h v x a := rfl

theorem forth_zero (hh : h ≠ 0) {x : Space M} {a : Occ} (ha : a ∈ L d h x) : forth h 0 x a = a := by
  have hl := (forth_live hh 0 ha).2
  have H := graph_forth hh 0 ha
  rw [move_zero] at H hl
  exact graph_injective hh ha.1.1 hl ha.2 (by simpa [rootLine] using H)

theorem forth_add (hh : h ≠ 0) (v w : Plane) {x : Space M} {a : Occ} (ha : a ∈ L d h x) :
    forth h (v+w) x a = forth h v (move h w x) (forth h w x a) := by
  have h₁ := forth_live hh w ha
  have h₂ := (forth_live hh v h₁).2
  have H := graph_forth hh v h₁
  rw [move_add hh] at H h₂; rw [graph_forth hh w ha,rootLine_add] at H
  exact graph_injective hh (good_move hh (v+w) ha.1).1 (forth_live hh (v+w) ha).2 h₂ ((graph_forth hh _ ha).trans H.symm)

end Erdos101.OccurrenceGrid.Physical
