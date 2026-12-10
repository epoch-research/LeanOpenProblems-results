import FormalConjecturesUtil

/-! Auxiliary bounds and relabelling for extremal graph exponents. -/

open Filter SimpleGraph Asymptotics

namespace Erdos571

/-- Two eventual power bounds give the asymptotic estimate used in the conjecture. -/
theorem theta_natCast_rpow_of_bounds (f : ℕ → ℕ) (r c C : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ r ≤ f n ∧ (f n : ℝ) ≤ C * (n : ℝ) ^ r) :
    IsTheta atTop (fun n => (f n : ℝ)) (fun n => (n : ℝ) ^ r) := by
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [h] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (f n : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] using hn.2
  · apply IsBigO.of_bound c⁻¹
    filter_upwards [h] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (f n : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    have hmul := mul_le_mul_of_nonneg_left hn.1 (inv_nonneg.mpr hc.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hmul

/-- A witness on an arbitrary finite vertex type can be relabelled by `Fin q`. -/
theorem finite_witness_to_fin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℝ) (hG : G.IsBipartite)
    (h : IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r)) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ r) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, G.map e, ?_, ?_⟩
  · exact hG.map e.toEmbedding
  · simpa only [← extremalNumber_congr_right (SimpleGraph.Iso.map e G)] using h

/-- It suffices to provide positive-constant eventual extremal-number bounds on a finite type. -/
theorem finite_witness_of_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r c C : ℝ) (hc : 0 < c) (hG : G.IsBipartite)
    (h : ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ r ≤ extremalNumber n G ∧
      (extremalNumber n G : ℝ) ≤ C * (n : ℝ) ^ r) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ r) :=
  finite_witness_to_fin G r hG (theta_natCast_rpow_of_bounds _ r c C hc h)

end Erdos571

