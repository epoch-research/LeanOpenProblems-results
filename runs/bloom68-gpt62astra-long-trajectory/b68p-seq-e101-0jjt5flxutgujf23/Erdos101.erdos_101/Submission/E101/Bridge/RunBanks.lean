import Submission.E101.Bridge.RunPhysical
import Submission.E101.Additive.PacketNames

/-! # Retained cell and name identities at the terminal interface

We may use the whole central used-name bank for each of the four finite
name types. Only assigned pairs are ever tested, and all four copies are
read from the same original code (or the very same simultaneous redraw).
In particular different names are not identified just because a slope
agrees. -/
namespace E101.Bridge.Run.Banks
open Process Finset
open scoped Classical
noncomputable section
variable {x : Code} {U : Finset Cell} {gap : ℝ}

abbrev N (x : Code) (U : Finset Cell) := ↥(names x U)

def slot (x : Code) {U : Finset Cell} (p : U) (j : Process.Role) : N x U :=
  ⟨repOf x (p,j),mem_biUnion.mpr ⟨_,p.property,mem_image_of_mem _ (mem_univ j)⟩⟩

theorem used (i : N x U) : ∃ p : U, ∃ j, slot x p j = i := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp i.property; obtain ⟨j,_,eqn⟩ := mem_image.mp h
  exact ⟨⟨p,hp⟩,j,Subtype.ext eqn⟩

def readAt (i : N x U) := (used i).choose
def readRole (i : N x U) := (used i).choose_spec.choose

theorem read_eq (i : N x U) : slot x (readAt i) (readRole i) = i := (used i).choose_spec.choose_spec

def pair (x : Code) {U : Finset Cell} (p : U) := (slot x p 0,slot x p 1)

def atPair (p₀ : U) (ab : N x U × N x U) : U := if h : ∃ p, pair x p = ab then h.choose else p₀

theorem pair_inj (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (lift : PatchLiftable x) :
    Function.Injective (pair x (U := U)) := by
  intro p q h; apply Subtype.ext; apply Camera.Breadth.eq_of_two lift (live _ p.property) (live _ q.property) (by decide : (0:Process.Role) ≠ 1)
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.fst h))
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.snd h))

theorem at_pair (p₀ p : U) (inj : Function.Injective (pair x (U := U))) : atPair p₀ (pair x p) = p := by
  have e : ∃ q, pair x q = pair x p := ⟨p,rfl⟩
  simp only [atPair,dif_pos e]; exact inj e.choose_spec

/-- Translate the calibrated word into `A+B=C`, `A+ratio•B=D`, using the
same two inputs. Only this extra *constant per bank* normalization is done. -/
def gain (w : Word ℝˣ) : Terminal.Pivot.Role → ℝˣ
  | .A => w 0 0 | .B => w 0 1 | .C => 1 | .D => w 0 0 / w 1 0

def ratio (w : Word ℝˣ) : ℝˣ := w 0 0 / w 1 0 * w 1 1 / w 0 1

def factor (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (i : N x U) := gain w r * scale i

def label (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (i : N x U) :=
  (factor w scale r i : ℝ) • Periods.labCol x.vel x.off i

theorem label_slot (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (p : U) (j : Process.Role) :
    label w scale r (slot x p j) = (gain w r : ℝ) • physical x scale p j := mul_smul ..

/-- The held roles are 2 and 3, never role 1. No normalization depends on
which row of the retained relation uses a name. -/
theorem normalized (w : Word ℝˣ) (scale : Flag → ℝˣ) (p : U) (add : ∀ k,
    physical x scale p (Weld.Arithmetic.outRole k) = (w k 0 : ℝ) • physical x scale p 0 + (w k 1 : ℝ) • physical x scale p 1) :
    label w scale .C (slot x p 2) = label w scale .A (slot x p 0) + label w scale .B (slot x p 1) ∧
    label w scale .D (slot x p 3) = label w scale .A (slot x p 0) + (ratio w : ℝ) • label w scale .B (slot x p 1) := by
  simp only [label_slot,gain,Units.val_one,one_smul]; refine ⟨add 0,?_⟩
  have e : physical x scale p 3 = _ := add 1
  rw [e,smul_add,smul_smul,smul_smul,smul_smul]; simp [ratio]

/-- Actual lifted wire for a canonical name. `readAt` is needed since its
representative cell may be outside the crop being lifted. -/
def wire {η : ℝ} (D : ApproxPatchLift x U η) (i : N x U) : D.W := D.D.slot (readAt i) (readRole i)

theorem wire_slot (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) {η : ℝ} (D : ApproxPatchLift x U η)
    (p : U) (j : Process.Role) : wire D (slot x p j) = D.D.slot p j := by
  apply (D.same_iff ..).mp
  exact (valid.nameLaw.same_iff_repOf_eq (live _ (readAt _).property) (live _ p.property)).mpr (congrArg Subtype.val (read_eq _))

theorem wire_inj (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) {η : ℝ} (D : ApproxPatchLift x U η) :
    Function.Injective (wire D) := by
  intro i j eqn; rw [← read_eq i,← read_eq j]; apply Subtype.ext
  exact (valid.nameLaw.same_iff_repOf_eq (live _ (readAt i).property) (live _ (readAt j).property)).mp ((D.same_iff ..).mpr eqn)

theorem data (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (i : N x U) :
    x.vel (readAt i,readRole i) = x.vel i ∧ x.off (readAt i,readRole i) = x.off i := by
  have h := (valid.same_data (valid.nameLaw.same_repOf (i := ((readAt i).val,readRole i)) (live _ (readAt i).property))).2.2
  rwa [show repOf x ((readAt i).val,readRole i) = i.val from congrArg Subtype.val (read_eq i)] at h

end
end E101.Bridge.Run.Banks
