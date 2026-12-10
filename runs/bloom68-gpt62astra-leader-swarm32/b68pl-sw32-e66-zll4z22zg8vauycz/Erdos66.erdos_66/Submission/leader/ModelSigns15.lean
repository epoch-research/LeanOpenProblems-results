import Submission.StageSigns15
import Submission.Base

/-! Dyadic-clock sign table as a uniform estimate for the actual rolling model's
prime-slope characters.  The Jacobi expression is the predicate in the prime
recipe; it equals the finite-field quadratic character. -/
namespace Erdos66.Roll
open Finset Erdos66.SignFamily
noncomputable section

/-- Jacobi sign on the slope of an actual modular parabola. -/
def Model.slopeSign (M : Model) (c i : ℕ) : ℤ := jacobiSym (M.slope c i) (M.p c)

lemma Model.slopeSign_eq_char (M : Model) (c i : ℕ) [Fact (M.p c).Prime] :
    M.slopeSign c i = quadraticChar (ZMod (M.p c)) (M.slope c i) := by
  rw [slopeSign, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

/-- Full exact-layer discrepancy as needed for the modular prefix-layer comparison. -/
theorem Model.slopeLayer_error (M : Model) {σ : ℕ → ℕ} {tab : ℕ → ℕ → Bool}
    (hs : StageLayers σ tab) (hk : ∀ t, M.k t = 2^(σ t))
    (hsign : ∀ c i, i < 2^(σ c+1) → M.slopeSign c i = rsign (tab c i))
    (t s h : ℕ) (C : Finset ℕ) (phase : ℕ → ℝ) (ht : C ⊆ M.wall t)
    (hc : ∀ c ∈ C, max (σ t) (σ s) ≤ σ c+1)
    (hp : ∀ c ∈ C, |phase c| ≤ 1) (hw : 64+8*(t-M.left t) ≤ σ t) :
    let E := natLayer (M.k t) (M.k s) h
    let q := max (M.k t) (M.k s)
    |(∑ e ∈ E, ∏ c ∈ C, (1 + (M.slopeSign c e.1 * M.slopeSign c e.2 : ℤ) * phase c))
        - E.card| ≤ (q:ℝ) ^ (7/8:ℝ) / 3 := by
  dsimp only; simp only [hk]
  have hb := hs t s (M.left t) h C phase ht hc hp hw
  refine le_of_eq_of_le ?_ hb
  congr 2
  refine sum_congr rfl fun e he ↦ prod_congr rfl fun c hc' ↦ ?_
  obtain ⟨⟨he₁,he₂⟩,_⟩ : (e.1 < 2^(σ t) ∧ e.2 < 2^(σ s)) ∧ _ := by
    simpa only [natLayer,mem_filter,mem_product,mem_range] using he
  have a1 := Nat.pow_le_pow_right (n:=2) (by decide) ((le_max_left (σ t) (σ s)).trans (hc c hc'))
  have a2 := Nat.pow_le_pow_right (n:=2) (by decide) ((le_max_right (σ t) (σ s)).trans (hc c hc'))
  rw [hsign c e.1 (he₁.trans_le a1), hsign c e.2 (he₂.trans_le a2), edgeSign, mul_comm (phase c)]

end
end Erdos66.Roll
