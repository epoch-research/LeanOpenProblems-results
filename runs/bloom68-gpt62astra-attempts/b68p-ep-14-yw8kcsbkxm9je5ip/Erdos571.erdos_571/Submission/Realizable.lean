import Submission.Lower.Bound
import Submission.CompleteUpper

/-! # Realizable exponents from the clean-power lower bound -/

namespace Erdos571
open Filter SimpleGraph Alg

def Realized (α : ℚ) : Prop :=
  ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ))

/-- Transport from any finite vertex type to the `Fin q` required in the statement. -/
theorem realized_of_theta {W : Type} [Fintype W] {α : ℚ} (H : SimpleGraph W)
    (hc : H.IsBipartite) (h : Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) : Realized α := by
  let e := Fintype.equivFin W
  let G := H.map e.toEmbedding
  have iso : H ≃g G := Iso.map e H
  exact ⟨_,G,hc.of_hom iso.symm.toHom,by simpa only [← extremalNumber_congr_right iso] using h⟩

/-- For each positive `b`, one fixed complete bipartite graph realizes exponent `2-1/b`. -/
theorem realized_two_sub_unit (b : ℕ) (hb : 0 < b) : Realized ((2:ℚ)-1/(b:ℚ)) := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v, b = v+1 := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hl := clean_lower (u := 1) (v := v) (rootedStar (v+1)) (by decide)
    (star_roots_independent _) (by rw [star_edge_count]) (star_no_isolates hb)
  obtain ⟨t, ht, hpos⟩ := (hl.and (eventually_gt_atTop 0)).exists
  have := complete_upper (v+1) t hb hpos
  apply realized_of_theta (cleanPower (rootedStar (v+1)) t)
    (power_bipartite _ (star_bipartite _) _)
  constructor
  · simpa only [extremalNumber_congr_right (star_power_iso (v+1) t)] using this
  · simpa only [Nat.cast_add, Nat.cast_one] using ht

end Erdos571
