import Submission.E101.Process.Record
import Submission.E101.Stationary.KeepBasic

/-! # Thinning a measured drawing by retaining whole four-slotted rows

Discarded coordinates in the compact code are harmless padding. An unretained
flag itself is *not* a new name, even if its old wire is used at a kept flag.
No recomputation of any interpolation profile of the parent is implicit.
-/
namespace E101.Process
open Stationary MeasureTheory
open scoped ENNReal

namespace Code
/-- Keep all four slot readings of each retained live cell. -/
def mask (x : Code) (b : Keep.Bits) : Code :=
  (fun p => (b p && x.live p, (x.1 p).2),
   fun ij => b ij.1.1 && b ij.2.1 && x.same ij.1 ij.2)

@[simp] theorem mask_live (x : Code) (b : Keep.Bits) (p : Cell) :
    (mask x b).live p = (b p && x.live p) := rfl
@[simp] theorem mask_pos (x : Code) (b : Keep.Bits) (p : Cell) : (mask x b).pos p = x.pos p := rfl
@[simp] theorem mask_vel (x : Code) (b : Keep.Bits) (i : Flag) : (mask x b).vel i = x.vel i := rfl
@[simp] theorem mask_off (x : Code) (b : Keep.Bits) (i : Flag) : (mask x b).off i = x.off i := rfl
@[simp] theorem mask_same (x : Code) (b : Keep.Bits) (i j : Flag) :
    (mask x b).same i j = (b i.1 && b j.1 && x.same i j) := rfl
@[simp] theorem mask_shift (x : Code) (b : Keep.Bits) (g : Cell) :
    (shift g x).mask (Keep.shift g b) = shift g (x.mask b) := rfl
@[fun_prop] theorem measurable_mask : Measurable (fun z : Code × Keep.Bits => z.1.mask z.2) := by
  unfold mask live same; fun_prop

theorem mask_live_iff {x : Code} {b : Keep.Bits} {p : Cell} :
    (x.mask b).live p = true ↔ b p = true ∧ x.live p = true := Bool.and_eq_true_iff

theorem mask_same_of_keep {x : Code} {b : Keep.Bits} {i j : Flag} (hi : b i.1 = true) (hj : b j.1 = true) :
    (x.mask b).same i j = x.same i j := by simp [hi,hj]

end Code
open Code

variable {x : Code} {gap : ℝ}

theorem Valid.mask (v : Valid gap x) (b : Keep.Bits) : Valid gap (x.mask b) where
  refl_iff i := by simp only [mask_same, mask_live, Bool.and_eq_true, v.refl_iff, and_self]
  symm i j := by simp only [mask_same, v.symm i j, Bool.and_comm (b i.1) (b j.1)]
  trans {i j k} hij hjk := by
    simp only [mask_same, Bool.and_eq_true] at *
    exact ⟨⟨hij.1.1,hjk.1.2⟩,v.trans hij.2 hjk.2⟩
  same_data {i j} h := by
    simp only [mask_same,Bool.and_eq_true] at h
    obtain ⟨hi,hj,e⟩ := v.same_data h.2
    exact ⟨mask_live_iff.2 ⟨h.1.1,hi⟩, mask_live_iff.2 ⟨h.1.2,hj⟩,e⟩
  same_at_live p hp i j := by
    obtain ⟨hb,h⟩ := mask_live_iff.1 hp
    simpa only [mask_same_of_keep (i := (p,i)) (j := (p,j)) hb hb] using v.same_at_live p h i j
  cross_vel hi hj ord := v.cross_vel (mask_live_iff.1 hi).2 (mask_live_iff.1 hj).2 ord
  separated hp hq ne := v.separated (mask_live_iff.1 hp).2 (mask_live_iff.1 hq).2 ne
  nonwitness {p i} hp hi other := by
    obtain ⟨bp,lp⟩ := mask_live_iff.1 hp
    obtain ⟨bi,li⟩ := mask_live_iff.1 hi
    exact v.nonwitness lp li fun k => (mask_same_of_keep (i := (p,k)) bp bi).symm.trans (other k)

theorem PatchLiftable.mask (h : PatchLiftable x) (b : Keep.Bits) : PatchLiftable (x.mask b) := by
  intro P hP ε hε
  obtain ⟨L⟩ := h P (fun p hp => (mask_live_iff.1 (hP p hp)).2) ε hε
  refine ⟨{ W := L.W, D := L.D, used := L.used, pos_lt := L.pos_lt, vel_lt := L.vel_lt, off_lt := L.off_lt,
            same_iff := fun p q k l => ?_ }⟩
  rw [mask_same_of_keep (mask_live_iff.1 (hP p p.property)).1 (mask_live_iff.1 (hP q q.property)).1]
  exact L.same_iff p q k l

theorem FinsetWitness.of_mask {b : Keep.Bits} {M : ℝ} {A : Finset Flag} (h : FinsetWitness (x.mask b) M A) :
    FinsetWitness x M A := by
  refine ⟨fun i hi => ⟨(mask_live_iff.1 (h.1 i hi).1).2,(h.1 i hi).2⟩,?_⟩
  intro i hi j hj ne
  rw [← mask_same_of_keep (b := b) (mask_live_iff.1 (h.1 i hi).1).1 (mask_live_iff.1 (h.1 j hj).1).1]
  exact h.2 hi hj ne

theorem stripCount_mask_le (v : Valid gap x) (b : Keep.Bits) (M : ℝ) :
    stripCount (x.mask b) M ≤ stripCount x M := by
  rw [stripCount_eq_iSup_distinct (v.mask b).nameLaw, stripCount_eq_iSup_distinct v.nameLaw]
  refine iSup_mono fun F => Nat.cast_le.mpr ((le_distinct_iff ..).mpr ?_)
  obtain ⟨A,hA,w,ha⟩ := (le_distinct_iff (x.mask b) M F _).mp le_rfl
  exact ⟨A,hA,w.of_mask,ha⟩

theorem IsDrawing.mask {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
    {X : Ω → Code} (D : IsDrawing μ gap X) {b : Ω → Keep.Bits} (hm : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z))
    (hl : ∀ᵐ z ∂μ, ∀ p, b z p = true → (X z).live p = true) (ha : 0 < ∫ z, Keep.score (b z) ∂μ) :
    IsDrawing μ gap (fun z => (X z).mask (b z)) where
  erg := D.erg
  measurable := measurable_mask.comp (D.measurable.prodMk hm)
  equivariant g := (he g).and (D.equivariant g) |>.mono fun z ⟨hb,hx⟩ => by rw [hb,hx,mask_shift]
  valid := D.valid.mono fun z v => v.mask (b z)
  liftable := D.liftable.mono fun z h => h.mask (b z)
  moment M := (lintegral_mono_ae (D.valid.mono fun z v => stripCount_mask_le v (b z) M)).trans_lt (D.moment M)
  active := by
    apply lt_of_lt_of_eq ha (integral_congr_ae (hl.mono fun z hz => ?_))
    by_cases on : b z 0 = true
    · simp only [Keep.score,liveAtZero,mask_live,on,hz 0 on,Bool.and_self,if_true]
    · simp [Keep.score,liveAtZero,mask_live,on]

end E101.Process
