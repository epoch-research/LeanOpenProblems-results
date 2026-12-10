import Submission.RowRays773

/-! # From row-ray hits to real-lift slope inputs and back to packets

Only the phases are scaled: a ray at `r * a` keeps its exact integer lag. The
slope input uses the plus host alone; after finding a real slope one can return
to a witness in the original, unscaled plus difference host.
-/

namespace Erdos773.PacketLifts

open Finset RayHost RowRays RadixSlope773
open scoped Pointwise

/-- Change the phase by integer multiplication, leaving the lag alone. -/
noncomputable abbrev scaled (l : ℤ) (Y : Host) : Host :=
  phaseImage (l • AddMonoidHom.id Phase) Y

theorem scaled_nonempty (l : ℤ) {Y : Host} (hY : Y.Nonempty) : (scaled l Y).Nonempty :=
  hY.image _

/-- The scaled doubling constant is at most `K*K`, even for noninjective scaling. -/
theorem scaled_doubling (l : ℤ) {Y : Host} {K : ℕ} (hY : SmallHost Y K) :
    (scaled l Y + scaled l Y).card ≤ K * K * (scaled l Y).card :=
  doubling_phaseImage _ hY.doubling hY.fiber

/-- The scaled fibers still have the original bound `K`, not `K*K`. -/
theorem scaled_fiber (l : ℤ) {Y : Host} {K : ℕ} (hY : SmallHost Y K) (h : ℤ) :
    (vertFiber (scaled l Y) h).card ≤ K := by
  rw [scaled, vertFiber_phaseImage]
  exact card_image_le.trans (hY.fiber h)

variable {Yp Ym : Host} {l a r : ℤ} {z : Phase} {e : ℝ}

/-- A single hit suffices when nonemptiness of the original hosts was not supplied. -/
theorem hosts_nonempty_of_hit (hit : RayHit Yp Ym l a z r e) : Yp.Nonempty ∧ Ym.Nonempty := by
  obtain ⟨zp, zm, hp, hm, _, _⟩ := hit
  rw [W_one] at hp hm
  exact ⟨(show (Yp - Yp).Nonempty from ⟨_, hp⟩).of_sub_left,
    (show (Ym - Ym).Nonempty from ⟨_, hm⟩).of_sub_left⟩

/-- Plus projection of the two scaled lifts. No change of radius. -/
theorem plus_lift (hit : RayHit Yp Ym l a z r e) :
    ∃ y : ℝ, (r * a, (y : Phase)) ∈ W (scaled l Yp) 1 ∧ Near (y - r * phaseLift z) e :=
  hit.scaled_lifts.1

theorem minus_lift (hit : RayHit Yp Ym l a z r e) :
    ∃ y : ℝ, (r * a, (y : Phase)) ∈ W (scaled l Ym) 1 ∧ Near (y - r * phaseLift z) e :=
  hit.scaled_lifts.2

/-- The four scaled-host and lift hypotheses used by the real rich-ray slope theorem. -/
theorem plus_inputs {A : Finset ℤ} {R : ℤ → Finset ℤ} {φ : ℤ → Phase} {K : ℕ}
    (hne : Yp.Nonempty) (hY : SmallHost Yp K)
    (hits : ∀ a ∈ A, ∀ r ∈ R a, RayHit Yp Ym l a (φ a) r e) :
    (scaled l Yp).Nonempty ∧
    (scaled l Yp + scaled l Yp).card ≤ K * K * (scaled l Yp).card ∧
    (∀ h, (vertFiber (scaled l Yp) h).card ≤ K) ∧
    ∀ a ∈ A, ∀ r ∈ R a, ∃ y : ℝ, (r * a, (y : Phase)) ∈ W (scaled l Yp) 1 ∧
      Near (y - r * phaseLift (φ a)) e :=
  ⟨scaled_nonempty l hne, scaled_doubling l hY, scaled_fiber l hY,
    fun a ha r hr => plus_lift (hits a ha r hr)⟩

/-- Read a real slope estimate on a phase lift as a circle norm bound, at the same radius. -/
theorem norm_sub_of_near {S : ℕ} {vreal η : ℝ}
    (h : Near ((S : ℝ) * phaseLift z - vreal * (a : ℝ)) η) :
    ‖S • z - a • (vreal : UnitAddCircle)‖ ≤ η := by
  rwa [near_iff_norm_coe, AddCircle.coe_sub, mul_comm vreal (a : ℝ), coe_int_mul,
    ← nsmul_eq_mul, AddCircle.coe_nsmul, coe_phaseLift] at h

/-- A point in the original plus difference host after the real slope step. -/
theorem plus_packet_of_near {S : ℕ} {vreal η : ℝ}
    (hit : RayHit Yp Ym l a z r e) (h : Near ((S : ℝ) * phaseLift z - vreal * (a : ℝ)) η) :
    ∃ zp : Phase, (r * a, zp) ∈ W Yp 1 ∧
      ‖((S : ℤ) * l) • zp - (r * a) • (vreal : UnitAddCircle)‖ ≤ S * e + ‖r‖ * η := by
  obtain ⟨zp, _, hmem, hp, _⟩ := hit.packet (norm_sub_of_near h)
  exact ⟨zp, (mem_jointSupport.mp hmem).1, hp⟩

end Erdos773.PacketLifts
