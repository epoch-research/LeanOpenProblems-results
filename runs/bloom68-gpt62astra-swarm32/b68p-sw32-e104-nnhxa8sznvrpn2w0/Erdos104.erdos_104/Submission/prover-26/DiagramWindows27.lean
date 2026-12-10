import Submission.CurveRect26
import Submission.DiagramMotion27

/-! # Exact center-valued split windows for a persistent based diagram

Window labels and both partner roles are embedded by the same split-plane map.
At each marked center, the two partners are decoded from the same actual active
site. Positivity and richness are transferred at the original row quantifiers.
-/

noncomputable section
namespace Erdos104
open Filter Finset CommonMotion27 CenterRestrict CurveRect26 ColGeneric25 RectCircle25 FixedPalette26

universe u v
variable {F : Type u} [Field F] [CharZero F] {E R : Type*} {l : Filter R}

namespace CommonMotion27.Motion
variable (m : Motion.{u,v} F)

theorem Dpair_splitPoint (p q : Point F) : Dpair (m.splitPoint p) (m.splitPoint q) = m.D p q := by
  change (m.z q-m.z p)*(m.w q-m.w p) = (m.z p-m.z q)*(m.w p-m.w q)
  ring

theorem fst_injOn_range : Set.InjOn Prod.fst (Set.range m.splitPoint) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ e; exact congrArg m.splitPoint (m.z_injective e)

theorem snd_injOn_range : Set.InjOn Prod.snd (Set.range m.splitPoint) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ e; exact congrArg m.splitPoint (m.w_injective e)

theorem degree_poleDiv (x : m.K) :
    TauCeti.Divisor.degree (DivSpeed.Concrete.poleDiv m.hF x) = m.H x := by
  classical
  by_cases h : x=0 <;> simp [DivSpeed.Concrete.poleDiv,H,h]

theorem height_splitPoint (p : Point F) :
    DivSpeed.Concrete.height m.hF (m.splitPoint p).1 (m.splitPoint p).2 =
      2 * (m.H (m.z p)).toNat := by
  unfold DivSpeed.Concrete.height
  rw [map_add, m.degree_poleDiv, m.degree_poleDiv]
  change (m.H (m.z p) + m.H (m.w p)).toNat = _
  rw [← m.H_z_eq_w]; omega

end CommonMotion27.Motion

namespace CofullPins.Diagram
variable (d : Diagram F E R l) (m : Motion.{u,v} F)

private def roles (i : ℕ) (r : R) (y : Point m.K) : Point m.K × Point m.K := by
  classical
  exact if h : ∃ e ∈ d.sites i r, m.splitPoint (d.q e) = y then
    (m.splitPoint (d.b i h.choose), m.splitPoint (d.c i h.choose)) else (0,0)

private theorem roles_at {i : ℕ} {r : R} {e : E} (he : e ∈ d.sites i r) :
    roles d m i r (m.splitPoint (d.q e)) = (m.splitPoint (d.b i e), m.splitPoint (d.c i e)) := by
  classical
  let h : ∃ x ∈ d.sites i r, m.splitPoint (d.q x) = m.splitPoint (d.q e) := ⟨e,he,rfl⟩
  rw [roles,dif_pos h, d.split_center_inj m h.choose_spec.1 he h.choose_spec.2]

/-- Split windows with exact cardinalities, the same pool for B and C, and no
condition on inactive positions. `r` need not determine the site IDs globally. -/
def splitWindows : CurveRect26.Windows ℕ R m.K := by
  classical
  exact {
    anchor := fun i ↦ m.splitPoint (d.pin i)
    B := fun r ↦ (d.window r).map m.splitPoint
    C := fun r ↦ (d.window r).map m.splitPoint
    marks := fun i r ↦ (d.sites i r).image fun e ↦ m.splitPoint (d.q e)
    b := fun i r y ↦ (roles d m i r y).1
    c := fun i r y ↦ (roles d m i r y).2 }

@[simp] theorem splitWindows_anchor (i : ℕ) : (d.splitWindows m).anchor i = m.splitPoint (d.pin i) := rfl

theorem splitWindows_C_eq_B : (d.splitWindows m).C = (d.splitWindows m).B := rfl

theorem mem_splitWindows_B {r : R} {x : Point m.K} :
    x ∈ (d.splitWindows m).B r ↔ ∃ p∈d.window r, m.splitPoint p = x := mem_map

theorem mem_splitWindows_marks {i : ℕ} {r : R} {q : Point m.K} :
    q ∈ (d.splitWindows m).marks i r ↔ ∃ e∈d.sites i r, m.splitPoint (d.q e) = q := by classical exact mem_image

theorem splitWindows_b {i : ℕ} {r : R} {e : E} (he : e ∈ d.sites i r) :
    (d.splitWindows m).b i r (m.splitPoint (d.q e)) = m.splitPoint (d.b i e) :=
  congrArg Prod.fst (roles_at d m he)

theorem splitWindows_c {i : ℕ} {r : R} {e : E} (he : e ∈ d.sites i r) :
    (d.splitWindows m).c i r (m.splitPoint (d.q e)) = m.splitPoint (d.c i e) :=
  congrArg Prod.snd (roles_at d m he)

@[simp] theorem card_splitWindows_B (r : R) : ((d.splitWindows m).B r).card = (d.window r).card := card_map _

@[simp] theorem card_splitWindows_marks (i : ℕ) (r : R) :
    ((d.splitWindows m).marks i r).card = (d.sites i r).card := by
  classical exact card_image_of_injOn (d.split_center_injOn m i r)

theorem splitWindows_range {r : R} {x : Point m.K} (hx : x ∈ (d.splitWindows m).B r) : x ∈ Set.range m.splitPoint := by
  obtain ⟨p,_,rfl⟩ := (d.mem_splitWindows_B m).1 hx; exact ⟨p,rfl⟩

theorem splitWindows_coords_inj (r : R) :
    Set.InjOn Prod.fst (↑((d.splitWindows m).B r) : Set (Point m.K)) ∧
    Set.InjOn Prod.snd (↑((d.splitWindows m).B r) : Set (Point m.K)) :=
  ⟨m.fst_injOn_range.mono (fun _ ↦ d.splitWindows_range m), m.snd_injOn_range.mono (fun _ ↦ d.splitWindows_range m)⟩

theorem splitWindows_pin_inj :
    Function.Injective (fun i ↦ ((d.splitWindows m).anchor i).1) ∧
    Function.Injective (fun i ↦ ((d.splitWindows m).anchor i).2) := d.split_pin_coords_injective m

theorem splitWindows_trueAt (i r q) (hq : q ∈ (d.splitWindows m).marks i r) :
    TrueStar splitUnit q ((d.splitWindows m).anchor i) ((d.splitWindows m).b i r q) ((d.splitWindows m).c i r q) := by
  obtain ⟨e,he,rfl⟩ := (d.mem_splitWindows_marks m).1 hq
  rw [d.splitWindows_b m he,d.splitWindows_c m he]
  have h := d.splitStar m he
  exact ⟨h.proper.1,h.proper.2.1,h.proper.2.2,h.unit⟩

theorem splitWindows_inWindow (i r q) (hq : q ∈ (d.splitWindows m).marks i r) :
    (d.splitWindows m).b i r q ∈ (d.splitWindows m).B r ∧ (d.splitWindows m).c i r q ∈ (d.splitWindows m).C r := by
  obtain ⟨e,he,rfl⟩ := (d.mem_splitWindows_marks m).1 hq
  rw [d.splitWindows_b m he,d.splitWindows_c m he]
  exact ⟨(d.mem_splitWindows_B m).2 ⟨_,d.b_mem _ _ _ he,rfl⟩, (d.mem_splitWindows_B m).2 ⟨_,d.c_mem _ _ _ he,rfl⟩⟩

theorem splitWindows_moving (i r q) (hq : q ∈ (d.splitWindows m).marks i r) :
    m.delta (Dpair ((d.splitWindows m).anchor i) ((d.splitWindows m).b i r q)) ≠ 0 ∧
    m.delta (Dpair ((d.splitWindows m).anchor i) ((d.splitWindows m).c i r q)) ≠ 0 := by
  obtain ⟨e,he,rfl⟩ := (d.mem_splitWindows_marks m).1 hq
  rw [d.splitWindows_b m he,d.splitWindows_c m he,splitWindows_anchor,m.Dpair_splitPoint,m.Dpair_splitPoint]
  have h := d.splitStar m he
  exact ⟨h.left.moving,h.right.moving⟩

theorem splitWindows_valid (U : Ultrafilter R) : (d.splitWindows m).Valid U m.delta :=
  ⟨fun i ↦ Eventually.of_forall (d.splitWindows_trueAt m i),
   fun i ↦ Eventually.of_forall (d.splitWindows_inWindow m i),
   fun i ↦ Eventually.of_forall (d.splitWindows_moving m i)⟩

theorem splitWindows_grow : Tendsto (fun r ↦ ((d.splitWindows m).B r).card) l atTop := by
  simpa only [card_splitWindows_B] using d.grow

theorem splitWindows_rich (i : ℕ) : ∀ᶠ r in l, ((d.splitWindows m).B r).card ≤ d.Krow*((d.splitWindows m).marks i r).card := by
  simpa only [card_splitWindows_B,card_splitWindows_marks] using d.freq i

end CofullPins.Diagram
end Erdos104
