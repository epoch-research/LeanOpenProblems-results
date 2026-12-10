import Submission.CorridorDegree
import Submission.HeavyControl
import Submission.Regularization

/-! # Upper bound for guarded subdivisions of connected bipartite graphs -/

namespace Erdos571.Corridor.GuardedTransfer

open SimpleGraph Erdos571.Densification

universe u

/-- The heavy case supplies exactly the forbidden-family and pin hypotheses
of the light degree estimate, uniformly in the host. -/
private theorem degree_of_control {A B : Type*} [Fintype A] [Fintype B] {R : A → B → Prop}
    {k K : ℕ} {x C : ℝ} (hk : 1 ≤ k) (hK : 1 ≤ K) (hc : (relGraph R).Connected)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hC : 0 ≤ C)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n : ℝ)^(1+x)) :
    ∃ M d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
      0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
      (guardGraph k R).Free G →
      (d : ℝ) ≤ degreeFactor k K M C x * (Fintype.card V : ℝ)^(1/((k:ℝ)+1-x)) := by
  obtain ⟨M, d₁, h⟩ := exists_heavy_control.{u} R hk hK (le_max_left 1 (countBadThreshold k K))
  refine ⟨M, max d₁ (max 1 (countDegreeThreshold k K)), ?_⟩
  intro V _ G _ d hn hd hmin hmax hf
  obtain ⟨bad, hb, hp⟩ := h G ((le_max_left ..).trans hd) hmax hf
  exact corridor_degree_le G bad hk hn ((le_max_left ..).trans ((le_max_right ..).trans hd)) hmin hmax
    ((le_max_right ..).trans ((le_max_right ..).trans hd)) (le_max_right ..) hb hp hc hf hx0 hx1 hC hex

open Regularization

/-- An upper bound for the guarded graph at *every* host order. -/
theorem extremalNumber_guardGraph_le {A B : Type*} [Fintype A] [Fintype B] {R : A → B → Prop}
    {k : ℕ} {x C : ℝ} (hk : 1 ≤ k) (hc : (relGraph R).Connected)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n : ℝ)^(1+x)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      (extremalNumber n (guardGraph k R) : ℝ) ≤ D * (n : ℝ)^(1+1/((k:ℝ)+1-x)) := by
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans (by simpa using hex 1)
  let δ : ℝ := 1/((k:ℝ)+1-x)
  have hδ : 0 < δ := by
    unfold δ
    apply one_div_pos.mpr
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let K := max 1 (factor δ)
  obtain ⟨M, d₀, h⟩ := degree_of_control.{0} (K := K) hk (le_max_left ..) hc hx0 hx1 hC hex
  let D := max ((d₀ : ℝ) + 1) (degreeFactor k K M C x)
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < (d₀ : ℝ) + 1) (le_max_left ..)
  refine ⟨4 * D, by positivity, fun n => extremalNumber_le_of_minDegree _ δ hδ D hD.le ?_ n⟩
  intro m G _ hm _ hf hmax
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : 1 ≤ (m:ℝ)^δ := Real.one_le_rpow hm1 hδ.le
  by_cases hd : d₀ ≤ G.minDegree
  · have hb : ∀ v, G.degree v ≤ K * G.minDegree := fun v =>
      (G.degree_le_maxDegree v).trans (hmax.trans (Nat.mul_le_mul_right _ (le_max_right ..)))
    have hh := h G (by simpa using hm) hd G.minDegree_le_degree hb hf
    simp only [Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · calc
      (G.minDegree : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (by omega : G.minDegree ≤ d₀)
      _ ≤ D := (le_add_of_nonneg_right zero_le_one).trans (le_max_left ..)
      _ ≤ _ := le_mul_of_one_le_right hD.le hp1

end Erdos571.Corridor.GuardedTransfer
