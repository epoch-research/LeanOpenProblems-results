import Submission.E101.Weld.TileFormWeld
import Submission.E101.Weld.TileLift

/-! # Finite prime weld, including foreign good tiles in the crop

At the target seed's local vertex test one residual hyperplane. Outside
its field form color a wire `−` (it has no target arithmetic reading).
Foreign good tiles are few by the field-form trace. On native lists use
the reduced normalized rational transition, imposing nothing on its kernel.
-/
namespace E101.Weld
open Finset Matrix Local SubfieldTest Function
open scoped Classical
noncomputable section
variable {K L Γ I τ W P : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  {m : ℕ} [NeZero m] {φ : K →+* L} {v : Valuation K Γ}
variable {D : Patch W P} {A η : ℝ} {s r N e b d R : ℕ} {G : Tile → Bool} {C : Catalogue τ I K m}
variable (J : Atlas D A s G C φ)

/-- Rational lift of the relative seed transition, independent of the prime.
It is used only after descent is established. -/
def Atlas.relative (w u : Tile) := matrixPart φ (J.changeTo w u)

omit [NeZero m] in
@[simp] theorem Atlas.relative_self (w : Tile) : J.relative w w = 1 := by simp [Atlas.relative,J.refl]

variable (clean : ∀ t ∈ C.menu, Clean v (C.slots t) (C.col t)) (broad : C.Broad b)
include clean

omit [NeZero m] in
include broad in
theorem Atlas.res_cap {u : Tile} (hu : G u = true) :
    Residue.HyperplaneCap (F v) (D.wires A s u) (fun i => reduce v ∘ J.x u i) b :=
  J.pull_cap hu _ ((clean _ (J.member u hu)).cap (broad _ (J.member u hu)))

/-- Simultaneous, actual target reduction of the whole wire: the scalar in
the compatibility claim is allowed to depend on the wire. -/
theorem Atlas.res_parallel {w u : Tile} (hw : G w = true) (hu : G u = true) (native : J.Native w u)
    {i : W} (hi : i ∈ D.wires A s u)
    (surv : (normalGL v (J.relative w u)).T (reduce v ∘ J.x u i) ≠ 0) :
    ∃ a : F v, a ≠ 0 ∧ project v (part φ (J.read w i)) = a • (normalGL v (J.relative w u)).T (reduce v ∘ J.x u i) := by
  have nz := J.nonzero w hw i (mem_filter.mp hi).1
  have hq := J.inside hw hu native hi
  have hyn := part_ne_zero φ hq nz
  obtain ⟨_,_,place⟩ := J.placed w hw u hu i hi
  obtain ⟨c,_,eqn⟩ := rational_comparison φ nz native hq place
  let x := liftInt v ∘ J.x u i
  have integral : inc v ∘ x = J.x u i := funext fun k => coe_liftInt v
    ((clean _ (J.member _ hu)).integral (J.maps _ hu hi) k)
  rw [project,dif_neg hyn]
  exact (normalGL v (J.relative w u)).parallel (x := x) (normalize v hyn) (a := c) (by rw [integral]; exact eqn) surv

include broad in
/-- No assumed comparison with an adelic chart. A discrepant prime between
these two seeds supplies opposite signs for *this one* test. -/
theorem Atlas.seed_match (H : D.Run A s G r N e d R η) (cost : m*b ≤ e) {o w z : Tile}
    (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η) :
    Match v (J.relative w z : Mat m K) := by
  let M u := (normalGL v (J.relative w u)).T
  have ww : Surjective (M w) := by dsimp only [M]; rw [J.relative_self,normalGL_one]; exact identity_surj v
  apply (normalGL v (J.relative w z)).match_of_surj
  by_contra bad
  obtain ⟨f,_,plus,minus⟩ := Residue.exists_opposite_hyperplane (M z) (M w) bad ww
  let y i := project v (part φ (J.read w i))
  let color i := decide (Rational φ (J.read w i) ∧ y i ∈ f.ker)
  let sign u := if J.Native w u then Residue.sign (M u) f.ker else false
  have few (u : Tile) (hu : G u = true) : ((D.wires A s u).filter fun i => color i ≠ sign u).card ≤ e := by
    by_cases h : J.Native w u
    · have cap := J.res_cap clean broad hu
      have hb : b ≤ e := (Nat.le_mul_of_pos_left b (NeZero.pos m)).trans cost
      simp only [sign,if_pos h]
      apply le_trans _ hb
      apply Residue.all_few cap (M u) (normalGL v (J.relative w u)).nonzero f.ker
      intro i hi survive
      obtain ⟨a,ha,eqa⟩ := J.res_parallel clean (H.good hw) hu h hi survive
      change y i = a • M u _ at eqa
      simp only [color,decide_eq_true_eq,J.inside (H.good hw) hu h hi,true_and,eqa,Submodule.smul_mem_iff _ ha]
    · apply le_trans _ ((J.foreign broad (H.good hw) hu h).trans cost)
      apply card_le_card; intro i hi; obtain ⟨hi,exc⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩; by_contra hq; simp [color,sign,h,hq] at exc
  let T : D.Test A s G e := ⟨color,sign,few⟩
  have eqn : sign z = sign w := H.same_sign T hz hw
  simp only [sign,if_pos (J.seed_native H broad cost hw hz),if_pos (J.at_self w),plus,minus] at eqn
  contradiction

end
end E101.Weld
