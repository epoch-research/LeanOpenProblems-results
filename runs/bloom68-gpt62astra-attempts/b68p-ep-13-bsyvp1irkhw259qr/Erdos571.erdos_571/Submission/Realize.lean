import Submission.Recursion
import Submission.Obstruct
import Submission.AlgGrid
import Submission.Lower
import Submission.Uncolor

/-!
The paired-anchor transfer supplies the upper bound uniformly over the number
of packets. For the lower bound we choose that number large enough to rule
out the resulting single diagram in the polynomial hosts.
-/
namespace T571

open Filter Asymptotics SimpleGraph

theorem exponent_of_degree {δ : ℝ} (h : RealizedDegree δ) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ (1+δ)) := by
  classical
  obtain ⟨a,b,ha,hab,he,D,hs,hp,hu⟩ := h
  have hh (r : ℕ) : Alg.AlgebraicHosts a b r :=
    Alg.hosts_of_obstruct a b r ha hab fun w ↦ Alg.obstruct a b r _ ha hab (Nat.lt_succ_self _) w
  obtain ⟨t,lo⟩ := lower_of_hosts D ha hab hs hp hh
  have hdeg : 2 - (a:ℝ)/b = 1+δ := by rw [he]; ring
  rw [hdeg] at lo
  have hi := upper_to_bigO (D t) (hu t)
  let e := Fintype.equivFin (D t).V
  let G := (D t).graph.map e
  have iso : (D t).graph ≃g G := SimpleGraph.Iso.map e _
  refine ⟨Fintype.card (D t).V, G, Colorable.of_hom iso.symm.toHom (graph_bipartite _), ?_⟩
  have hfun : (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =
      (fun n : ℕ ↦ (extremalNumber n (D t).graph : ℝ)) := by
    funext n
    rw [extremalNumber_congr_right (n := n) iso]
  rw [hfun]
  exact ⟨hi,lo⟩

/-- The single-graph conclusion, for a rational exponent in the half-open interval. -/
theorem rational_exponent (α : ℚ) (hl : 1 ≤ α) (hr : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ)) := by
  let β := α-1
  have hβ : 0 ≤ β := sub_nonneg.mpr hl
  have hβ' : β < 1 := by dsimp [β]; linarith
  have he : (β : ℝ) = (β.num.toNat : ℝ) / β.den := by
    rw [Rat.cast_def]
    have h := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ)
    have hf : (β.num.toNat : ℝ) = (β.num : ℝ) := by exact_mod_cast h
    rw [hf]
  have hlt : (β : ℝ) < 1 := by exact_mod_cast hβ'
  rw [he, div_lt_one (show (0:ℝ)<β.den by exact_mod_cast β.den_pos)] at hlt
  have h := realized_fraction β.den β.num.toNat (by exact_mod_cast hlt)
  rw [← he] at h
  have hα : (1:ℝ)+(β:ℝ) = (α : ℝ) := by dsimp [β]; push_cast; ring
  simpa only [hα] using exponent_of_degree h

end T571
