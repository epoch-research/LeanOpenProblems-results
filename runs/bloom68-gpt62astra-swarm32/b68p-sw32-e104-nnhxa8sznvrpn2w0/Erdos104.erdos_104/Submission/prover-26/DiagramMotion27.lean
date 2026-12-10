import Submission.BasedRows104
import Submission.CommonMotionFF27

/-!
# One common motion for all marks of a based diagram

`CofullPins.Diagram.exists_splitMotion` extracts a motion of the actual coordinate
subfield from a marked squared distance. No change is made to the row, window or
site labels. All geometric conclusions are pointwise on the original marks, not
just eventual or on a further truncation.
-/

noncomputable section
namespace Erdos104
open Filter CenterRestrict CommonMotion27

universe u v

namespace CommonMotion27.Motion
variable {F : Type u} [Field F] [CharZero F] (m : Motion.{u,v} F)

/-- Both split coordinates of an original point. This is an embedding on the
whole original plane, including the pin and partner pools simultaneously. -/
def splitPoint : Point F ↪ Point m.K :=
  ⟨fun p ↦ (m.z p, m.w p), fun _ _ h ↦ m.z_injective (congrArg Prod.fst h)⟩

/-- Unit incidence is preserved and reflected, with the primary first. -/
theorem split_inc_iff (p o : Point F) :
    ((m.splitPoint p).1 - (m.splitPoint o).1) * ((m.splitPoint p).2 - (m.splitPoint o).2) = 1 ↔
      Inc p o := by
  change m.D p o = 1 ↔ distSq p o = 1
  constructor
  · intro h
    exact m.j.injective ((m.D_eq p o).symm.trans (h.trans m.j.map_one.symm))
  · exact fun h ↦ m.D_unit h

/-- Facts for a moving spoke. The product derivative and its expansion are both
available, with all velocities taken using the same derivation `m.delta`. -/
structure MovingSpoke (a b : Point F) : Prop where
  transc : Transcendental m.k (m.D a b)
  moving : m.delta (m.D a b) ≠ 0
  expanded : (m.delta (m.z a) - m.delta (m.z b)) * (m.w a - m.w b) +
    (m.z a - m.z b) * (m.delta (m.w a) - m.delta (m.w b)) ≠ 0
  lens : IsSquare (m.D a b * (m.D a b - 4))

theorem movingSpoke_of_unit {o a b : Point F} (ha : m.D a o = 1) (hb : m.D b o = 1)
    (ht : Transcendental ℚ (distSq a b)) : m.MovingSpoke a b :=
  ⟨m.D_transc ht, m.delta_D ht, m.delta_D_expanded ht, m.lens_square ha hb⟩

/-- An original three-point mark in split coordinates. The B–C lens is square,
but only the two spokes from the pin are asserted to move. -/
structure SplitStar (o a b c : Point F) : Prop where
  proper : m.splitPoint a ≠ m.splitPoint b ∧ m.splitPoint a ≠ m.splitPoint c ∧
    m.splitPoint b ≠ m.splitPoint c
  unit : m.D a o = 1 ∧ m.D b o = 1 ∧ m.D c o = 1
  left : m.MovingSpoke a b
  right : m.MovingSpoke a c
  bc_lens : IsSquare (m.D b c * (m.D b c - 4))

end CommonMotion27.Motion

namespace CofullPins.Diagram
variable {E R : Type*} {l : Filter R}

section Geometry
variable {F : Type u} [Field F] [CharZero F] (d : Diagram F E R l)

theorem eventually_sites_nonempty (i : ℕ) : ∀ᶠ r in l, (d.sites i r).Nonempty := by
  filter_upwards [d.grow.eventually_ge_atTop 1, d.freq i] with r hr hf
  exact Finset.card_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le hr hf) (Nat.zero_le _))

include d in
/-- The witness is an actual marked squared distance in `F`; the diagram does
not need a distinguished parameter or an independent transcendence assumption. -/
theorem exists_transcendental [l.NeBot] : ∃ x : F, Transcendental ℚ x := by
  obtain ⟨r, e, he⟩ := (d.eventually_sites_nonempty 0).exists
  exact ⟨distSq (d.pin 0) (d.b 0 e), (d.moves 0 r e he).1⟩

variable (m : Motion.{u,v} F)

theorem split_pin_injective : Function.Injective (fun i ↦ m.splitPoint (d.pin i)) :=
  m.splitPoint.injective.comp d.pin.injective

/-- Each scalar pin coordinate is already injective; no subsequence is needed. -/
theorem split_pin_coords_injective :
    Function.Injective (fun i ↦ (m.splitPoint (d.pin i)).1) ∧
    Function.Injective (fun i ↦ (m.splitPoint (d.pin i)).2) :=
  ⟨m.z_injective.comp d.pin.injective, m.w_injective.comp d.pin.injective⟩

/-- Even across different rows and windows, equal active split centers come
from the same site. No injectivity is claimed on unused sites. -/
theorem split_center_inj {i j : ℕ} {r s : R} {e f : E} (he : e ∈ d.sites i r)
    (hf : f ∈ d.sites j s) (h : m.splitPoint (d.q e) = m.splitPoint (d.q f)) : e = f :=
  d.center_inj i j r s e f he hf (m.splitPoint.injective h)

theorem split_center_injOn (i : ℕ) (r : R) :
    Set.InjOn (fun e ↦ m.splitPoint (d.q e)) ↑(d.sites i r) :=
  fun _ he _ hf h ↦ d.split_center_inj m he hf h

/-- Geometry at a single mark, for *any* common motion of this coordinate field. -/
theorem splitStar {i : ℕ} {r : R} {e : E} (he : e ∈ d.sites i r) :
    m.SplitStar (d.q e) (d.pin i) (d.b i e) (d.c i e) := by
  obtain ⟨ab, ac, bc⟩ := d.distinct i r e he
  obtain ⟨ua, ub, uc⟩ := d.unit i r e he
  obtain ⟨tb, tc⟩ := d.moves i r e he
  have ha := m.D_unit (p := d.pin i) (q := d.q e) ua
  have hb := m.D_unit (p := d.b i e) (q := d.q e) ub
  have hc := m.D_unit (p := d.c i e) (q := d.q e) uc
  exact ⟨⟨m.splitPoint.injective.ne ab, m.splitPoint.injective.ne ac, m.splitPoint.injective.ne bc⟩,
    ⟨ha, hb, hc⟩, m.movingSpoke_of_unit ha hb tb, m.movingSpoke_of_unit ha hc tc,
    m.lens_square hb hc⟩

end Geometry

variable {F : Subfield Hyperreal} [Algebra.EssFiniteType ℚ F] [l.NeBot] (d : Diagram F E R l)

include d in
/-- A single motion of the whole original subfield, not one motion per mark. -/
theorem exists_motion : Nonempty (Motion.{0,0} F) := by
  obtain ⟨x, hx⟩ := d.exists_transcendental
  exact exists_motion_subfield hx

/-- Entry point: `F` and the filter are inferred from `d`. Split incidence,
properness, both nonzero speeds and the lens squares hold on every true mark. -/
theorem exists_splitMotion : ∃ m : Motion.{0,0} F, ∀ i r e, e ∈ d.sites i r →
    m.SplitStar (d.q e) (d.pin i) (d.b i e) (d.c i e) := by
  obtain ⟨m⟩ := d.exists_motion
  exact ⟨m, fun _ _ _ he ↦ d.splitStar m he⟩

end CofullPins.Diagram
end Erdos104
