import Submission.Sphere3CountInput
import Submission.Radial3Space

/-! # Real labelled spherical pin counts from the intrinsic dimension-two bound -/

namespace Erdos1083.Sphere3RowSupply
open Filter

theorem GoodPinSupply.of_radial3_space (h₂ : DimensionCap.Spherical 2) : GoodPinSupply := by
  intro ξ hξ
  filter_upwards [Radial3Space.spherical h₂ hξ 4 100 (by decide)] with n hn
  intro Q R hu hc hi hq h4 hs
  obtain ⟨⟨G,t⟩,hD⟩ := hn Q R hu hc hi hq h4 hs
  refine ⟨G, RadialScope.budget ξ n, t.subset, t.dense, ?_, ?_, ?_⟩
  · intro p hp
    exact (Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)).trans (t.pivot p (t.subset hp))
  · intro p hp f hf
    refine (Finset.card_le_card ?_).trans (t.zeros p hp f hf)
    intro x hx
    obtain ⟨hxQ,h0,hz⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxQ,h0,?_⟩
    have dir (v : Fin 3 → ℝ) : RadialForms.affineDir v = (fun j : Fin 2 => (v 0)⁻¹ * v j.succ) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [dir]; exact hz
  · calc
      _ ≤ 100 * (RadialScope.budget ξ n + 1) + 100 := by omega
      _ ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := hD
      _ ≤ _ := Nat.floor_le_ceil _

end Erdos1083.Sphere3RowSupply
