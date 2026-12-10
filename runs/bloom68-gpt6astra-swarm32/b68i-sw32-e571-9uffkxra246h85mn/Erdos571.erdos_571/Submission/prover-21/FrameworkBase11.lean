import Submission.RealizationFramework11
import Submission.TreeExtremal

/-! Verified initialization and monotonicity adapters for the realization framework. -/

open Filter SimpleGraph Asymptotics

namespace Erdos571.RealizationFramework11

namespace RootedBipartiteData

theorem power_connected (D : RootedBipartiteData) {t : ℕ} (ht : 0 < t) :
    (D.power t).Connected := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact RootedPower.connected D.connected.preconnected _
    (by simpa using D.roots_nonempty)

theorem power_no_isolated (D : RootedBipartiteData) {t : ℕ} (ht : 0 < t) :
    ∀ v, ∃ w, (D.power t).Adj v w := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  intro v
  obtain ⟨i, u, rfl⟩ := RootedPower.exists_inPetal (D.roots : Set D.Vertex) v
  obtain ⟨w, huw⟩ := D.no_isolated u
  refine ⟨RootedPower.inPetal (D.roots : Set D.Vertex) i w, ?_⟩
  exact (RootedPower.petalCopy D.graph (D.roots : Set D.Vertex) i).toHom.map_rel huw

theorem power_isContained_of_le (D : RootedBipartiteData) {p q : ℕ} (hpq : p ≤ q) :
    D.power p ⊑ D.power q :=
  RootedPower.isContained_of_le D.graph (D.roots : Set D.Vertex) hpq

theorem power_extremalNumber_mono (D : RootedBipartiteData) (n : ℕ) :
    Monotone (fun p : ℕ => extremalNumber n (D.power p)) :=
  RootedPower.extremalNumber_mono D.graph (D.roots : Set D.Vertex) n

/-- A lower bound for just one rooted power suffices for all larger powers. -/
theorem hasLower_of_one_power (D : RootedBipartiteData) (p : ℕ)
    (h : IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (D.exponent : ℝ))
      (fun n : ℕ => (extremalNumber n (D.power p) : ℝ))) : D.HasLower := by
  classical
  filter_upwards [Filter.eventually_ge_atTop p] with q hpq
  apply h.trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [] with n
  simpa only [Real.norm_natCast, one_mul] using
    (show (extremalNumber n (D.power p) : ℝ) ≤ extremalNumber n (D.power q) by
      exact_mod_cast D.power_extremalNumber_mono n hpq)

end RootedBipartiteData

theorem base_power_isTree {t : ℕ} (ht : 0 < t) : (base.power t).IsTree := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  change (RootedPower.graph BaseRooted11.graph (BaseRooted11.roots : Set BaseRooted11.Vertex)
    (Fin t)).IsTree
  have hr : (BaseRooted11.roots : Set BaseRooted11.Vertex) = {BaseRooted11.root} := by
    ext v
    simp [BaseRooted11.roots]
  rw [hr]
  exact RootedPower.isTree_singleton (I := Fin t) BaseRooted11.isTree BaseRooted11.root

theorem base_hasUpper : base.HasUpper := by
  classical
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  have h := TreeEmbedding.extremalNumber_isBigO_rpow_one (base.power t) (base_power_isTree ht)
  simpa only [base_exponent, Rat.cast_one] using h

/-- Initialization is discharged. The remaining hypotheses are the actual
balanced lower theorem and anchored upper closure. -/
theorem rational_exponents_of_balanced_transfer
    (hlower : ∀ D : RootedBipartiteData, D.HasLower)
    (hstep : ∀ D : RootedBipartiteData, D.HasUpper → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ E : RootedBipartiteData,
        E.exponent = 1 + 1 / ((ℓ : ℚ) + 2 - D.exponent) ∧ E.HasUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  rational_exponents_of_balanced_bounds base_hasUpper hlower hstep

end Erdos571.RealizationFramework11

