import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Power-law and ternary-construction interfaces -/

open SimpleGraph Filter Topology Asymptotics
namespace Erdos713Partial

noncomputable abbrev E {V : Type*} (H : SimpleGraph V) (n : ℕ) := extremalNumber n H

/-- Desired pure power asymptotic with the same admissible constants as in the spec. -/
def PowerLaw (f : ℕ → ℕ) : Prop := ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
    IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ)) (fun n : ℕ ↦ c*(n:ℝ)^a)

lemma power_equiv_iff {f : ℕ → ℕ} {a c : ℝ} (hc : 0 < c) :
    IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ)) (fun n : ℕ ↦ c * (n : ℝ)^a) ↔
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)^a) atTop (𝓝 c) := by
  have hz : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^a ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  rw [isEquivalent_iff_tendsto_one hz]
  change Tendsto (fun n : ℕ ↦ (f n : ℝ)/(c*(n:ℝ)^a)) atTop (𝓝 1) ↔ _
  simp_rw [mul_comm c, ← div_div]
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ hc.ne', one_mul] using h.mul_const c
  · intro h
    simpa only [div_self hc.ne'] using h.div_const c

open scoped Classical in
/-- The original, with only abbreviations for its conclusion and for `extremalNumber`. -/
def FullClaim : Prop := ∀ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite →
    2 ≤ H.edgeFinset.card → PowerLaw (E H)

/-- A two-witness ternary relation in an additively labeled graph. -/
def TripleSum {V A : Type*} [AddCommGroup A] (G : SimpleGraph V) (val : V → A) : Prop :=
  ∀ x y z p q : V, x ≠ y → x ≠ z → y ≠ z → p ≠ q →
    G.Adj x p → G.Adj y p → G.Adj z p → G.Adj x q → G.Adj y q → G.Adj z q →
    val x + val y + val z = 0

/-- The good orders for the ternary construction, indexed starting with dimension one. -/
def gridScale (k : ℕ) : ℕ := 3^(2*k+1)

end Erdos713Partial
