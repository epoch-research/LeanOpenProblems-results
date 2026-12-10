import Submission.NonFano.GroupWireMass
import Submission.NonFano.StarSep

/-! # Optional adapters from `NoGroupWire` to the star separation API

The sampled arities `s,d` need not coincide with the forbidden arities `r,b`.
The core wiring and extremal results do not depend on the sampling law.
-/

namespace NonFano.StarTest
open Filter
universe u

/-- At sufficiently large order the failure probability for any fixed sampled
arities is small under the two caps and the forbidden uniform wiring. -/
theorem prob_not_separated_small_of_noGroupWire (s d r b T₀ : ℕ) (K z ε : ℝ)
    (hz : 0 < z) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → NoGroupWire r b T₀ G → (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) →
      z*(Fintype.card V : ℝ)^2 ≤ Z G → prob G (fun a : Sample s d V => ¬Separated G a) < ε := by
  obtain ⟨δ,hδ,h⟩ := prob_not_separated_small_of_tail.{u} s d K z ε hz hε
  obtain ⟨B,N₁,h₁⟩ := codegree_uniform_integrability_groupwire.{u} r b T₀ K δ hδ
  obtain ⟨N₂,h₂⟩ := h B
  refine ⟨max N₁ N₂, fun {V} _ _ G _ hn hw hD hZ => ?_⟩
  exact h₂ G ((le_max_right ..).trans hn) hD hZ (h₁ G ((le_max_left ..).trans hn) hw hD)

variable {I : Type*} {V : I → Type u} [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (V i)]
variable (l : Filter I) (G : (i : I) → SimpleGraph (V i)) [(i : I) → DecidableRel (G i).Adj]

/-- The existing filter-level strict-tail hypothesis for a family of growing capped hosts. -/
theorem codegreeTailUI_of_noGroupWire {r b T₀ : ℕ} {K : ℝ}
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hw : ∀ᶠ i in l, NoGroupWire r b T₀ (G i)) : CodegreeTailUI l G := by
  intro ε hε
  obtain ⟨B,N,H⟩ := codegree_uniform_integrability_groupwire.{u} r b T₀ K ε hε
  refine ⟨B, ?_⟩
  filter_upwards [hn.eventually_ge_atTop N, hw, hD] with i hi hwi hdi using H (G i) hi hwi hdi

theorem tendsto_prob_not_separated_of_noGroupWire (s d : ℕ) {r b T₀ : ℕ} {K z : ℝ} (hz : 0 < z)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
    (hZ : ∀ᶠ i in l, z*(Fintype.card (V i) : ℝ)^2 ≤ Z (G i))
    (hw : ∀ᶠ i in l, NoGroupWire r b T₀ (G i)) :
    Tendsto (fun i => prob (G i) (fun a : Sample s d (V i) => ¬Separated (G i) a)) l (nhds 0) :=
  tendsto_prob_not_separated l G s d hz hn hD hZ (codegreeTailUI_of_noGroupWire l G hn hD hw)

end NonFano.StarTest
