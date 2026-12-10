import Submission.Peel713Budget
import Submission.Peel713Trim

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Adapter from the ordinary finite-host rough edge bound
A cap proved only on `Fin m` is sufficient. No extra rectangle hypothesis is
needed in `near_peak` below the adapter. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V]

/-- Same bound and normalisation as `OneSide.hereditary_cap`. -/
def RoughCap (F : SimpleGraph W) (C : ℝ) := ∀ {m : ℕ} (G : SimpleGraph (Fin m)), F.Free G →
  (G.edgeFinset.card : ℝ) ≤ C * (m : ℝ) * Real.sqrt m

theorem incidence_keep_eq (G : SimpleGraph V) (U : Finset V) : incidenceMass G U U = twice (keep G U) := by
  let H := keep G U
  have d (x : V) : H.degree x = if x ∈ U then (U.filter (G.Adj x)).card else 0 := by
    rw [← H.card_neighborFinset_eq_degree]; split_ifs with hx
    · congr 1; ext y; rw [H.mem_neighborFinset x y]; simp [H,keep,hx,and_comm]
    · apply card_eq_zero.mpr; ext y; rw [H.mem_neighborFinset x y]; simp [H,keep,hx]
  have he : ∑ x, H.degree x = 2*H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  simp only [d] at he; rw [← sum_filter] at he
  simp only [filter_mem_eq_inter,univ_inter] at he
  unfold incidenceMass twice; change _ = 2*(H.edgeFinset.card : ℝ); exact_mod_cast he

/-- Numerical hereditary cap on finite relabelled hosts implies the rectangle
budget needed for the high-degree trim, at the explicit constant `8*C`. -/
theorem rectangle_of_cap (F : SimpleGraph W) {C : ℝ} (hC : 0 ≤ C) (hcap : RoughCap F C)
    (G : SimpleGraph V) (hf : F.Free G) : ThinRectangle G (8*C) := by
  rw [show (8:ℝ)*C = 4*(2*C) by ring]; apply thin_of_hereditary G (by positivity)
  intro U; let H := keep G U; let J := H.induce (↑U : Set V)
  have hcard : Fintype.card (↑U : Set V) = U.card := by
    rw [← Nat.card_eq_fintype_card]; change Nat.card ↥U = _; simp
  let e := J.overFinIso hcard
  let f : Copy (J.overFin hcard) G := ((Copy.ofLE H G (keep_le ..)).comp (Copy.induce H _)).comp e.symm.toCopy
  have hs : H.support ⊆ (U : Set V) := fun _ hx => by obtain ⟨_,hw⟩ := H.mem_support.mp hx; exact hw.2.1
  have he : twice (J.overFin hcard) = twice H := (twice_iso e).symm.trans (twice_induce_support H U hs)
  rw [incidence_keep_eq]; change twice H ≤ _; rw [← he]; unfold twice
  have hc := hcap (J.overFin hcard) (fun ⟨c⟩ => hf ⟨f.comp c⟩); linarith

end
end Erdos713.Peel
