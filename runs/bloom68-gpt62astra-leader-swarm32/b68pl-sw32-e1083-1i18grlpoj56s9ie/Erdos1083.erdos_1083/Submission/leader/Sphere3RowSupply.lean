import Submission.Sphere3CountInput
import Submission.PhysicalRadialRows

/-! # Tested physical tangent rows on any retained three-sphere cloud -/

namespace Erdos1083.Sphere3RowSupply
open Filter SphericalCoordinates PhysicalRadialRows

/-- At the original population scale, obtain a single dense graph of tested rows on *any*
admissible prescribed cloud and frame. The incidence counts concern three-coordinate
site differences; the resulting tests separate the actual four-coordinate unit tangents. -/
theorem tested_of_good (pins : GoodPinSupply) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 4)) (R : Frame 3),
      UnitCloud Q → NoAntipodes Q → Good R Q → Set.InjOn (site R) (Q : Set (E 4)) →
      Q.card ≤ n → n ≤ 4 * Q.card → (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      256 * (distinctDistances Q + 1) ≤ Q.card →
      ∃ S, Tested Q S radial ⌈(n : ℝ) ^ (2/3 + ξ)⌉₊ := by
  filter_upwards [pins ξ hξ] with n hn Q R hu ha hR hi hq hnq hs h256
  obtain ⟨G,B,hG,hsize,hpiv,hcap,hB⟩ := hn Q R hu hR.site hi hq hnq hs
  refine PhysicalRadialRows.spherical (RingHom.id ℝ) Q G hu ha R hR hG hsize h256 ?_ (B := B) ?_ hB
  · intro p hp
    rw [Nat.mul_comm]; exact hpiv p hp
  · intro p hp f hf
    refine (Finset.card_le_card ?_).trans (hcap p hp f hf)
    intro x hx
    obtain ⟨hxQ,h0,hz⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxQ,h0,?_⟩
    have dir (v : Fin 3 → ℝ) :
        (fun j : Fin 2 => (v 0)⁻¹ * v j.succ) = RadialForms.affineDir v :=
      funext fun _ => (div_eq_inv_mul _ _).symm
    rw [dir]; exact hz

end Erdos1083.Sphere3RowSupply
