import Submission.Upper.Densify
import Submission.Realizable

/-! # Combining density-plus-one upper witnesses with the clean lower bound

This optional interface is separate from the upper transfer: the link proof
uses neither the lower bound nor `Realized`.
-/

open Filter SimpleGraph Erdos571.Alg

namespace Erdos571.Densify

/-- Every sufficiently large clean power of an isolate-free upper template is
sharp on both sides at its density exponent. This just applies `clean_lower`. -/
theorem UpperTemplate.eventually_theta {R : Type} [Fintype R] {u b : ℕ}
    {T : SimpleGraph (R ⊕ Fin u)} (h : UpperTemplate T b) (hu : 0 < u) (hb : u ≤ b)
    (hni : NoIsolates T) : ∀ᶠ t : ℕ in atTop, Asymptotics.IsTheta atTop
      (fun n : ℕ ↦ (extremalNumber n (cleanPower T t) : ℝ))
      (fun n : ℕ ↦ (n : ℝ)^(((2 : ℚ) - (u : ℚ)/b : ℚ) : ℝ)) := by
  classical
  let v := b-u
  have hb' : v+u = b := Nat.sub_add_cancel hb
  have hE : v+u ≤ T.edgeFinset.card := by rw [hb',h.edges]
  have hbq : (v:ℚ)+u = b := by exact_mod_cast hb'
  filter_upwards [clean_lower T hu h.independent hE hni, eventually_gt_atTop 0] with t hlo ht
  exact ⟨by simpa only [Rat.cast_sub,Rat.cast_ofNat,Rat.cast_div,Rat.cast_natCast,Fintype.card_fin]
              using h.upper t ht, by simpa only [hbq] using hlo⟩

/-- Realizability in the project's `Fin q` format. In particular this applies
directly to `witness_of_residue` and `witness_of_base_range`. -/
theorem Witness.realized {u b : ℕ} (h : Witness u b) (hu : 0 < u) (hb : u ≤ b) :
    Erdos571.Realized ((2 : ℚ) - (u : ℚ)/b) := by
  obtain ⟨R,_,T,hT,hni⟩ := h
  obtain ⟨t,ht⟩ := (hT.eventually_theta hu hb hni).exists
  exact realized_of_theta _ (power_bipartite T hT.bipartite t) ht

end Erdos571.Densify
