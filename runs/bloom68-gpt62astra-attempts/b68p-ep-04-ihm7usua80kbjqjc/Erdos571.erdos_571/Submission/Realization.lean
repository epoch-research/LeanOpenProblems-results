import Submission.Rational
import Submission.UpperRate
import Submission.Projection
import Submission.Exclusion
import Submission.DensePoly
import Submission.LowerRate

/-! # Realizing a prescribed rational exponent by a single finite bipartite graph

The upper bound holds for every positive clean power of the constructed rooted
pattern. The projection and finite-field arguments fix one such power with the
matching lower bound, independently of the order of the host graph.
-/

namespace E571
open SimpleGraph Asymptotics Filter Fintype

theorem realize (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  have h0 : 0 ≤ α-1 := sub_nonneg.mpr h₁
  obtain ⟨F,hi,he,hab,hden,hpow⟩ := certified_rational (α-1) h0 (by linarith)
  obtain ⟨t,ht,hlower⟩ := Poly.lower_rate F he hab (Poly.exclusion Poly.projection F hi he) Poly.dense
  let S := F.power t
  have hupper := upper_rate S _ (Rat.cast_nonneg.mpr h0) (hpow t ht)
  have hx : 1 + ((α-1 : ℚ) : ℝ) = (α:ℝ) := by push_cast; ring
  have hy : 2 - (card F.Inn:ℝ)/(card F.E:ℝ) = (α:ℝ) := by linarith
  rw [hx] at hupper
  rw [hy] at hlower
  let e := Fintype.equivFin S.V
  refine ⟨card S.V, S.graph.map e, (shape_isBipartite S).map e.toEmbedding, ?_⟩
  have hext (n : ℕ) : extremalNumber n (S.graph.map e) = extremalNumber n S.graph :=
    (extremalNumber_congr_right (Iso.map e S.graph)).symm
  simpa only [hext] using (show IsTheta atTop (fun n : ℕ => (extremalNumber n S.graph : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) from ⟨hupper,hlower⟩)

end E571
