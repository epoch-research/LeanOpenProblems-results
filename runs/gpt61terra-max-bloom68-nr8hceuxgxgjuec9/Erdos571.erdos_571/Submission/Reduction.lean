import FormalConjecturesUtil
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Checked facts about the semantics of subquadratic graph exponents. -/

open SimpleGraph Filter Finset

namespace E571Nonbip

lemma turan_two_bipartite (n : ℕ) : (turanGraph n 2).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin n => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro v w hvw heq
  exact hvw (congrArg Fin.val heq)

lemma turan_even_card (n : ℕ) : #((turanGraph (2*n) 2).edgeFinset) = n^2 := by
  rw [card_edgeFinset_turanGraph]
  simp only [Nat.mul_mod_right, Nat.choose_zero_succ, add_zero, Nat.sub_one]
  have hn : (2*n)^2 = 4*n^2 := by ring
  rw [hn]
  simp

lemma nonbip_ex_lower {V : Type*} (H : SimpleGraph V) (hH : ¬ H.IsBipartite) (n : ℕ) :
    n^2 ≤ extremalNumber (2*n) H := by
  classical
  have free : H.Free (turanGraph (2*n) 2) := by
    intro hc
    obtain ⟨c⟩ := hc
    exact hH (Colorable.of_hom c.toHom (turan_two_bipartite _))
  have hc := card_edgeFinset_le_extremalNumber (G := turanGraph (2*n) 2) free
  simpa only [Fintype.card_fin, turan_even_card] using hc

/-- Every graph with an extremal upper bound below quadratic must be bipartite. -/
theorem bipartite_of_subquadratic {V : Type*} (H : SimpleGraph V) (a : ℝ) (ha : a < 2)
    (h : Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a)) : H.IsBipartite := by
  by_contra hH
  obtain ⟨C, hC, hupper⟩ := Asymptotics.isBigO_iff'.mp h
  rw [Filter.eventually_atTop] at hupper
  obtain ⟨N, hN⟩ := hupper
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop, C * (2 : ℝ) ^ a < (n : ℝ) ^ (2 - a) :=
    hlim.eventually (eventually_gt_atTop _)
  obtain ⟨n, hbig, hn⟩ := (hbig.and (eventually_ge_atTop (max N 1))).exists
  have hnpos : (0 : ℝ) < n := by
    have hn' : 0 < n := by omega
    exact_mod_cast hn'
  have hn2 : N ≤ 2 * n := by omega
  have hUpper := hN (2*n) hn2
  have hLower : ((n : ℝ) ^ 2) ≤ (extremalNumber (2*n) H : ℝ) := by
    exact_mod_cast nonbip_ex_lower H hH n
  have hU : (extremalNumber (2*n) H : ℝ) ≤ C * ((2*n : ℕ) : ℝ) ^ a := by
    have he : (0 : ℝ) ≤ (extremalNumber (2*n) H : ℝ) := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ ((2*n : ℕ) : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg _) a
    simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hp] using hUpper
  have hUpper' : (extremalNumber (2*n) H : ℝ) ≤ C * (2 : ℝ) ^ a * (n : ℝ) ^ a := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n), mul_assoc] using hU
  have hpow : (n : ℝ)^2 = (n : ℝ)^a * (n : ℝ)^(2-a) := by
    calc
      (n : ℝ)^2 = (n : ℝ)^((2:ℝ)) := (Real.rpow_two (n : ℝ)).symm
      _ = (n : ℝ)^(a+(2-a)) := by congr 1; ring
      _ = (n : ℝ)^a * (n : ℝ)^(2-a) := Real.rpow_add hnpos _ _
  have hpos := Real.rpow_pos_of_pos hnpos a
  have hmul := mul_lt_mul_of_pos_left hbig hpos
  nlinarith

/-- For every exponent below 2, the explicit bipartite condition is redundant. -/
theorem spec_bipartite_automatic (q : ℕ) (H : SimpleGraph (Fin q)) (α : ℚ) (hα : α < 2)
    (h : Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) : H.IsBipartite := by
  apply bipartite_of_subquadratic H (α : ℝ) (by exact_mod_cast hα)
  exact h.1

/-- Pointwise equivalence with the single-graph formulation without the bipartite clause. -/
theorem exists_iff_without_bipartite (α : ℚ) (hα : α < 2) :
    (∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) ↔
    (∃ q : ℕ, ∃ H : SimpleGraph (Fin q),
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) := by
  constructor
  · rintro ⟨q, H, _, h⟩
    exact ⟨q, H, h⟩
  · rintro ⟨q, H, h⟩
    exact ⟨q, H, spec_bipartite_automatic q H α hα h, h⟩

end E571Nonbip
