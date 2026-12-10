import FormalConjecturesUtil

/-! # Transferring a finite graph witness to the prescribed vertex set -/

namespace Erdos571

open Filter Asymptotics SimpleGraph

/-- Isomorphisms preserve both sides of the required comparison. -/
theorem rpow_witness_of_fintype {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x : ℝ) (hb : H.IsBipartite)
    (hupper : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)^x))
    (hlower : (fun n : ℕ ↦ (n : ℝ)^x) =O[atTop] (fun n : ℕ ↦ (extremalNumber n H : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^x) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, H.map e.toEmbedding, hb.map e.toEmbedding, ?_⟩
  have eqn (n : ℕ) : extremalNumber n H = extremalNumber n (H.map e.toEmbedding) :=
    extremalNumber_congr_right (Iso.map e H)
  simp_rw [← eqn]
  exact ⟨hupper, hlower⟩

/-- A uniform, norm-free bound suffices for the upper half of `IsTheta`. -/
theorem rpow_witness_of_uniform_bound {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x : ℝ) (hb : H.IsBipartite) (hupper : ∃ A : ℝ, ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * (n : ℝ)^x)
    (hlower : (fun n : ℕ ↦ (n : ℝ)^x) =O[atTop] (fun n : ℕ ↦ (extremalNumber n H : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^x) := by
  obtain ⟨A,hA⟩ := hupper
  apply rpow_witness_of_fintype H x hb _ hlower
  exact isBigO_iff.mpr ⟨A, Eventually.of_forall fun n ↦ by
    simpa only [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x), abs_of_nonneg (Nat.cast_nonneg (extremalNumber n H) : (0:ℝ) ≤ _) ] using hA n⟩

end Erdos571
