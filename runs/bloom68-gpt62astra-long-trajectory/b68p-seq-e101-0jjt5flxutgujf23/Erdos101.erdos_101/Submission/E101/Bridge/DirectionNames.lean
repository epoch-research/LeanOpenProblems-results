import Submission.E101.Camera.BreadthReal
import Submission.E101.Bridge.DirectionOffsets

/-! # The actual named inputs to the finite direction lemma

Use the injective coordinate embedding of the public name space, **not**
the real camera for counting. Keys here are the selected code's own
canonical names, which need not have representatives inside the crop.
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Finset Function Submodule
open scoped Classical Pointwise
noncomputable section
variable {k : Subfield ℝ} {m r n : ℕ} {σ : Equiv.Perm Role} {α : k}
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P : Finset Cell}

abbrev key (x : Code) (σ : Equiv.Perm Role) (p : Cell) (j : Role) := repOf x (p,σ j)

/-- A single outsider normalization per name. -/
def outside (T : Special gap x q σ α r n P) (p : Cell) (j : Role) := extendVec ℝ (aff T.covector (q (key x σ p j)))

/-- A single representative of each fourth direction. It is not the
vector difference until a *private length* has been selected. -/
def axis (x : Code) (q : Flag → V k m) (σ : Equiv.Perm Role) (p : Cell) := extendVec ℝ (q (key x σ p 3))

theorem extend_inj : Injective (extendVec (k := k) (m := m) ℝ) := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem real_unit {v w : V k m} (h : RayEq v w) : ∃ c : ℝˣ, extendVec ℝ v = (c:ℝ) • extendVec ℝ w := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨Units.map k.subtype.toMonoidHom u,(extendVec ℝ).map_smul u w⟩

theorem real_span {v w : V k m} (h : RayEq v w) : span ℝ {extendVec ℝ v} = span ℝ {extendVec ℝ w} := by
  obtain ⟨c,e⟩ := real_unit h; rw [e,span_singleton_smul_eq c.isUnit]

variable (T : Special gap x q σ α r n P)
include T

theorem row_live {p} (hp : p ∈ P) : x.live p = true := (Core.mem_liveRows.mp (T.source hp)).2

theorem at_key {p} (hp : p ∈ P) (j : Role) : RayEq (slots q σ p j) (q (key x σ p j)) := by
  have h := T.valid.nameLaw.same_repOf (i := (p,σ j)) (row_live T hp)
  exact (T.named _ _ (row_live T hp) (T.valid.same_data h).2.1).mpr h

theorem outside_eq {p} (hp : p ∈ P) (j : Role) : outside T p j = extendVec ℝ (T.normal p j) :=
  congrArg (extendVec ℝ) (aff_named (f := T.covector) (at_key T hp j)).symm

theorem first_sum {p} (hp : p ∈ P) : outside T p 2 = (α:ℝ) • outside T p 0 + (1-(α:ℝ)) • outside T p 1 := by
  rw [outside_eq T hp,outside_eq T hp,outside_eq T hp,(T.normalized hp).1,map_add,map_smul,map_smul]
  rfl

theorem axis_span {p} (hp : p ∈ P) : span ℝ {extendVec ℝ (slots q σ p 3)} = span ℝ {axis x q σ p} :=
  real_span (at_key T hp 3)

private theorem key_nz {p} (hp : p ∈ P) : q (key x σ p 3) ≠ 0 := by
  have li := (T.pair _ hp (σ 3) (σ 0) (σ.injective.ne (by decide))).1
  obtain ⟨c,eqn⟩ := at_key T hp 3
  intro e; exact li.ne_zero (0 : Fin 2) (eqn.trans (by rw [e,smul_zero]))

/-- All four parts are verified at the same `Special`. In particular the
last part is `Special.real_offset`, not an appeal to distinct graph edges. -/
theorem bearings : Bearings P (fun p => outside T p 0) (fun p => outside T p 1) (axis x q σ) where
  nz p hp h := key_nz T hp (extend_inj (h.trans (extendVec ℝ).map_zero.symm))
  line p hp := by
    rw [outside_eq T hp,outside_eq T hp,←map_sub,real_span (T.normalized hp).2,axis_span T hp]
  distinct p hp t ht mem := by
    obtain ⟨c,eqn⟩ := mem_span_singleton.mp (mem_public_line.mp mem)
    have nz : c ≠ 0 := fun h => key_nz T hp (eqn.symm.trans (by rw [h,zero_smul]))
    have rp := T.valid.nameLaw.isRep_repOf (i := (p,σ 3)) (row_live T hp)
    have rt := T.valid.nameLaw.isRep_repOf (i := (t,σ 3)) (row_live T ht)
    have same := (T.named _ _ rp.1 rt.1).mp ⟨Units.mk0 c nz,eqn.symm⟩
    exact congrArg (fun i => extendVec ℝ (q i)) (T.valid.nameLaw.eq_of_isRep_same rp rt same)
  separate p hp t ht eqn off := by
    apply T.real_offset hp ht
    · rw [axis_span T ht,←eqn,←axis_span T hp]; exact mem_span_singleton_self _
    · rw [←outside_eq T hp,←outside_eq T ht,axis_span T ht]; exact off

theorem banks_inj : (P : Set Cell).InjOn fun p => (outside T p 0,outside T p 1) := by
  intro p hp t ht eqn
  have same (i : Role) (hi : i ≠ 3) (e : outside T p i = outside T t i) : x.same (p,σ i) (t,σ i) = true := by
    rw [outside_eq T hp,outside_eq T ht] at e; exact (T.normal_eq_iff hp ht hi hi).mp (extend_inj e)
  exact eq_of_two T.lift (row_live T hp) (row_live T ht) (σ.injective.ne (by decide : (0:Role) ≠ 1))
    (same _ (by decide) (congrArg Prod.fst eqn)) (same _ (by decide) (congrArg Prod.snd eqn))

theorem name_width {W : Type*} (g : Flag → W) (j : Role) :
    (P.image (fun p => g (key x σ p j))).card ≤ (Core.names (Core.table n x) P).card := by
  apply le_trans (card_le_card (t := (Core.names (Core.table n x) P).image g) ?_) card_image_le
  exact image_subset_iff.mpr fun p hp => mem_image_of_mem _ (T.listed hp (σ j))

end
end E101.Bridge.Direction
