import Submission.Proof.Lite23
import Submission.Proof.GraftInput23

/-! Instantiate the genuine band and radius hypotheses for an import-light
uniform bilinear cancellation estimate. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Finset Real Filter Host20 HostArm20 CRT23 HostFreeze29 ArmSupport23
noncomputable section

theorem retained_of_bill (hb : Lite23.Bill) : Retained := by
  classical
  intro al ah rad hal hah hhi hrad
  obtain ⟨c,hc⟩ := hb al ah rad hal hah hhi hrad
  refine ⟨3*c,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with H h H1
  intro q r T hv hA hT hmass b L data _
  let C := bandPalette hT
  have hH : (1:ℝ)≤H := by exact_mod_cast H1
  have ht (p : ℕ) (hp : p∈C.T) : p∈(Lite23.safe H).primesLE ∧ (H:ℝ)^al≤p ∧ (p:ℝ)≤(H:ℝ)^ah := by
    obtain ⟨hb,hs,hg⟩ := mem_filter.1 (hT hp)
    obtain ⟨hU,hpr⟩ := Nat.mem_primesLE.1 hb
    have hx : (p:ℝ)≤(H:ℝ)^ah := (Nat.cast_le.2 hU).trans (Nat.floor_le (rpow_nonneg H.cast_nonneg _))
    refine ⟨Nat.mem_primesLE.2 ⟨Nat.le_floor ?_,hpr⟩,hs.le,hx⟩
    rw [sqrt_eq_rpow]; exact hx.trans (rpow_le_rpow_of_exponent_le hH (by linarith))
  have hOff : On C.Fᶜ q.den := ⟨q.den_pos,fun _ _ hd hf ↦ hf.1 hd⟩
  have hh := h C q.den q.num b q.den_pos hv hA hOff ht hmass L data
  apply upper_pair hT L.c c
  dsimp only
  intro B hm
  rcases mem_insert.1 hm with h0|hm
  · subst B; simpa only [Lite23.Sum,if_false,Bool.false_eq_true,Lite23.gr,sum_product,Graft23.frozen,C,Host20.safe,Host20.cut,Host20.upper,layerCut,jlen] using hh false
  · rw [Finset.mem_singleton] at hm
    subst B; simpa only [Lite23.Sum,if_true,Lite23.gr,sum_product,Graft23.frozen,C,Host20.safe,Host20.cut,Host20.upper,layerCut,jlen] using hh true

theorem signed_of_bill (hb : Lite23.Bill) : SignedInput cross :=
  signed_of_retained (retained_of_bill hb)

#print axioms retained_of_bill
#print axioms signed_of_bill
end
end Erdos970.Graft23
