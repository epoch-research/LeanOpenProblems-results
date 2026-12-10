import Submission.E713.CleanRooms

/-! # Cleaning or many clustered certifications

Mark centers by the number of ordered nonunique wedges in the original graph.
A small maximal fan packing can be deleted; a large one supplies enough
separated stocked rooms. `Clusters.total` counts certifications with their
marks, before any counting of distinct terminal pairs.
-/
namespace E713.Pack
open SimpleGraph Finset
open scoped Classical

/-- Finite cleaning dichotomy on a degree window. The constants are uniform
in the host, and the marked set need not be recomputed after deletion. -/
theorem cluster_clean (K J : ℕ) : ∃ C R0 : ℕ, ∀ (R : ℕ), R0 ≤ R →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Window G R K →
      (∃ (B : SimpleGraph V) (A : Finset V), B ≤ G ∧ Fan.FreeOn B A 9 ∧
        J * (G.edgeFinset.card - B.edgeFinset.card) ≤ R^3 ∧
        J * Fan.outsideWedges B A ≤ R^4) ∨
      ∃ cl : Clusters G, R^4 ≤ C * cl.total G := by
  refine ⟨4480*J^2*K, 1+56*J+160*J*K, ?_⟩
  intro R hR V _ G win
  let A := Clean.heavy G R J
  obtain ⟨P,dis,marked,B,hBG,free,loss⟩ := Clean.packing G A
  by_cases h : J*(28*P.card) ≤ R^3
  · exact Or.inl ⟨B,A,hBG,free,(Nat.mul_le_mul_left J loss).trans h,Clean.outside_bound G hBG win⟩
  obtain ⟨cl,cover,mass⟩ := Clean.clusters_of_packing win (show 160*J*K ≤ R by omega) dis marked
  refine Or.inr ⟨cl,?_⟩
  have hpos : 0 < R := by omega
  have absorb : 56*J ≤ R := by omega
  have many : R^2 ≤ 2240*J*K*cl.marks.card := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    nlinarith only [Nat.mul_le_mul_right (R^2) absorb, Nat.mul_le_mul_left (28*J) cover, lt_of_not_ge h]
  nlinarith only [Nat.mul_le_mul_right (R^2) many, Nat.mul_le_mul_left (2240*J*K) mass]

end E713.Pack
