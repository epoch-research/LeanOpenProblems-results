import Submission.Proof.SubdivisionFarness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Constants, degree caps, and honest eventual arithmetic -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision

lemma choose_sub_one_pos {t : ℕ} (ht : 3 ≤ t) : 0 < t.choose 2 - 1 := by
  have h : 3 ≤ t.choose 2 := by simpa using Nat.choose_le_choose 2 ht
  omega

/-- The deletion-distance constant from the physical Ramsey double count. -/
noncomputable def deletionEpsilon (t : ℕ) (c : ℝ) : ℝ :=
  c^2 / (4 * (ramseyBound t t : ℝ)^2 * ((t.choose 2 - 1 : ℕ) : ℝ))

lemma deletionEpsilon_pos {t : ℕ} (ht : 3 ≤ t) {c : ℝ} (hc : 0 < c) :
    0 < deletionEpsilon t c := by
  have hR : (0 : ℝ) < ramseyBound t t := by exact_mod_cast ramseyBound_pos t t
  have hT : (0 : ℝ) < (t.choose 2 - 1 : ℕ) := by exact_mod_cast choose_sub_one_pos ht
  unfold deletionEpsilon
  positivity

/-- The degree cap bounds the number of actual edges, counting all original vertices. -/
lemma edges_le_degree_cap {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {D : ℝ}
    (hcap : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α)) :
    (G.edgeFinset.card : ℝ) ≤ D * Fintype.card α * Real.sqrt (Fintype.card α) / 2 := by
  have hs : (∑ v : α, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h := sum_le_sum (s := (univ : Finset α)) (fun v _ => hcap v)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [hs] at h
  nlinarith

/-- The edge floor and actual shorewise Cauchy-Schwarz give the quadratic
second moment; the order is the original order, including isolates. -/
lemma degree_sq_lower {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {U V : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V) {c : ℝ} (hc : 0 < c)
    (hn : 0 < Fintype.card α)
    (hedges : c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card) :
    c^2 * (Fintype.card α : ℝ)^2 ≤ ∑ v ∈ V, (G.degree v : ℝ)^2 := by
  have hnR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  have hl : c^2 * (Fintype.card α : ℝ)^3 ≤ (G.edgeFinset.card : ℝ)^2 := by
    calc
      _ = (c * Fintype.card α * Real.sqrt (Fintype.card α))^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hedges _
  apply (mul_le_mul_iff_right₀ hnR).1
  calc
    (Fintype.card α : ℝ) * (c^2 * (Fintype.card α : ℝ)^2) =
        c^2 * (Fintype.card α : ℝ)^3 := by ring
    _ ≤ (G.edgeFinset.card : ℝ)^2 := hl
    _ ≤ _ := edge_sq_le_order_mul_degree_sq hUV

/-- The eventual absorption of the linear degree-sum error is proved numerically,
not assumed as a bad-versus-good endpoint premise. -/
lemma degree_error_absorption {n c D R e : ℝ} (hn : 0 ≤ n) (hc : 0 < c)
    (hupper : e ≤ D * n * Real.sqrt n / 2)
    (hlarge : D * R^2 / c^2 ≤ Real.sqrt n) :
    R^2 * e ≤ c^2 * n^2 / 2 := by
  have hD : D * R^2 ≤ Real.sqrt n * c^2 := (div_le_iff₀ (sq_pos_of_pos hc)).1 hlarge
  calc
    R^2 * e ≤ R^2 * (D * n * Real.sqrt n / 2) :=
      mul_le_mul_of_nonneg_left hupper (sq_nonneg _)
    _ = (D * R^2) * (n * Real.sqrt n) / 2 := by ring
    _ ≤ (Real.sqrt n * c^2) * (n * Real.sqrt n) / 2 := by gcongr
    _ = c^2 * n^2 / 2 := by
      calc
        _ = c^2 * n * (Real.sqrt n)^2 / 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hn]; ring

/-- Actual light-graph deletion farness once the specified elementary threshold
holds. The heavy graph being clique-free is discharged by the other case of the
main theorem, not retained as an endpoint hypothesis. -/
theorem light_deleteFar {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    {U V : Finset α} (hUV : G.IsBipartiteWith (U : Set α) V)
    (hheavy : (heavy G t U).CliqueFree t) {c D : ℝ} (hc : 0 < c)
    (hn : 0 < Fintype.card α)
    (hedges : c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card)
    (hcap : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α))
    (hlarge : D * (ramseyBound t t : ℝ)^2 / c^2 ≤ Real.sqrt (Fintype.card α)) :
    (light G t U).DeleteFar (fun H => H.CliqueFree t)
      (deletionEpsilon t c * (Fintype.card α : ℝ)^2) := by
  intro F hF hfree
  have hlower := degree_sq_lower hUV hc hn hedges
  have hcut := deletion_degree_bound (by omega : 1 ≤ t) hUV hheavy hF hfree
  have herr := degree_error_absorption (n := (Fintype.card α : ℝ)) (by positivity) hc
    (edges_le_degree_cap G hcap) hlarge
  have hR : (0 : ℝ) < ramseyBound t t := by exact_mod_cast ramseyBound_pos t t
  have hT : (0 : ℝ) < (t.choose 2 - 1 : ℕ) := by exact_mod_cast choose_sub_one_pos ht
  unfold deletionEpsilon
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * (ramseyBound t t : ℝ)^2 *
    ((t.choose 2 - 1 : ℕ) : ℝ))).2
  nlinarith

/-- Any fixed real threshold is eventually below the square root of every
larger natural order. This supplies the full quantified `∃ N`. -/
lemma exists_order_sqrt_gt (A : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → A < Real.sqrt n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max A 0)^2)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
    exact_mod_cast this
  refine ⟨N, hN0, ?_⟩
  intro n hn
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hlt : (max A 0)^2 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hpos := Real.sqrt_nonneg (n : ℝ)
  have hmax := le_max_left A 0
  have hm0 := le_max_right A 0
  nlinarith

/-- A square-root threshold makes the actual neighborhood-triple count strictly
smaller than a positive density of `t`-cliques. -/
lemma collision_budget_lt {t : ℕ} (ht : 3 ≤ t) {n δ D : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hlarge : D^3 / δ < Real.sqrt n) :
    n * (D * Real.sqrt n)^3 * n^(t-3) < δ * n^t := by
  have hD : D^3 < Real.sqrt n * δ := (div_lt_iff₀ hδ).1 hlarge
  have hs := Real.sq_sqrt hn.le
  have hq3 : (Real.sqrt n)^3 = n * Real.sqrt n := by
    rw [pow_succ, hs]
  have hpow : n^t = n^(t-3) * n^3 := by rw [← pow_add, Nat.sub_add_cancel ht]
  calc
    _ = D^3 * (n^2 * Real.sqrt n * n^(t-3)) := by rw [mul_pow, hq3]; ring
    _ < (Real.sqrt n * δ) * (n^2 * Real.sqrt n * n^(t-3)) :=
      mul_lt_mul_of_pos_right hD (by positivity)
    _ = δ * n^t := by
      rw [hpow]
      calc
        _ = δ * n^2 * (Real.sqrt n)^2 * n^(t-3) := by ring
        _ = _ := by rw [hs]; ring

/-- The standard `n^(3/2)` notation is exactly `n sqrt n`, including at zero. -/
lemma rpow_three_halves {n : ℝ} (hn : 0 ≤ n) : n ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

end Subdivision
