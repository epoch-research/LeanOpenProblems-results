import Submission.E101.Linear.BundleTransport

/-! # A bare range graph as input

Read systems and generators come with Borel rank tests. If only a Borel
graph and a dimension bound are known, remove successive top-dimensional
strata: normalized columns at the current upper bound have singleton
fibers. This also handles a bound known only a.e. on a stationary law.
-/
namespace E101.Bundle
open Module Set LinearMap Function MeasureTheory Process Motion Filter
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]

open scoped Classical in
private def onSet (V : Ω → Submodule ℝ (I → ℝ)) (s : Set Ω) (z : Ω) : Submodule ℝ (I → ℝ) :=
  if z ∈ s then V z else ⊥

private theorem graph_onSet (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    {s : Set Ω} (ms : MeasurableSet s) : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ onSet V s p.1} := by
  have he : {p : Ω × (I → ℝ) | p.2 ∈ onSet V s p.1} =
      (Prod.fst ⁻¹' s ∩ {p | p.2 ∈ V p.1}) ∪ (Prod.fst ⁻¹' sᶜ ∩ {p | p.2 = 0}) := by
    ext p; by_cases h : p.1 ∈ s <;> simp [onSet,h]
  rw [he]; exact ((ms.preimage measurable_fst).inter graph).union
    ((ms.compl.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd measurable_const))

variable [StandardBorelSpace Ω]

/-- With a genuine uniform finite-dimensional bound, the graph alone tests
rank. The test at the bound is repeated on its Borel complement. -/
theorem measurable_dim_of_graph (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (b : ℕ) (bound : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) ≤ b) :
    Measurable fun z => finrank ℝ (V z) := by
  classical
  induction b generalizing V with
  | zero => simp only [fun z => Nat.eq_zero_of_le_zero (bound z).2]; exact measurable_const
  | succ b ih =>
    let S := {z | finrank ℝ (V z) = b+1}
    have ms : MeasurableSet S := by
      have he : S = ⋃ f : Fin (b+1) → I, {z | Bijective (project (V z) f)} := by
        ext z; rw [mem_iUnion]; constructor
        · intro h; let := (bound z).1; exact exists_project_bijective _ h
        · rintro ⟨f,hf⟩; exact (LinearEquiv.ofBijective _ hf).finrank_eq.trans (finrank_fin_fun ℝ)
      rw [he]; exact .iUnion fun f => measurableSet_project_bijective V graph bound f
    let W := onSet V Sᶜ
    have lower (z) : FiniteDimensional ℝ (W z) ∧ finrank ℝ (W z) ≤ b := by
      by_cases h : z ∈ S
      · rw [show W z = ⊥ from if_neg (show z ∉ Sᶜ from not_not.mpr h)]; exact ⟨inferInstance,by simp⟩
      · have ne : finrank ℝ (V z) ≠ b+1 := h
        rw [show W z = V z from if_pos (show z ∈ Sᶜ from h)]; exact And.intro (bound z).1 (Nat.le_of_lt_succ (lt_of_le_of_ne (bound z).2 ne))
    have eq z : finrank ℝ (V z) = if z ∈ S then b+1 else finrank ℝ (W z) := by
      by_cases h : z ∈ S
      · rw [if_pos h]; exact h
      · rw [if_neg h,show W z = V z from if_pos (show z ∈ Sᶜ from h)]
    simp only [eq]; exact .ite ms measurable_const (ih W (graph_onSet V graph ms.compl) lower)

/-- Generic variable-rank alternative to `BorelField.ofReads` and `Generators.field`. -/
def BorelField.ofBoundedGraph (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (b : ℕ) (bound : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) ≤ b) : BorelField Ω I where
  space := V
  graph := graph
  stratum n := by
    have he : {z | HasDim (V z) n} = {z | finrank ℝ (V z) = n} := by
      ext z; exact ⟨And.right,fun h => ⟨(bound z).1,h⟩⟩
    rw [he]; exact ((measurable_dim_of_graph V graph b bound).eq_const n).setOf

/-- Ergodic profile constructor using **only** the range graph, an a.e.
finite-dimensional bound, and covariance of the image spaces. -/
theorem exists_profileFrame_of_graph [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V : Ω → Submodule ℝ Profile) (graph : MeasurableSet {p : Ω × Profile | p.2 ∈ V p.1}) (erg : ErgodicLaw μ)
    (b : ℕ) (bound : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) ≤ b)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, (V z).map (lab g).toLinearMap = V (g +ᵥ z)) :
    ∃ r ≤ b, ∃ F : ProfileFrame Ω r, F.Frames μ V := by
  obtain ⟨s,ms,hs,inv,bd⟩ := exists_invariant_good erg bound
  have hb z : FiniteDimensional ℝ (onSet V s z) ∧ finrank ℝ (onSet V s z) ≤ b := by
    by_cases h : z ∈ s
    · rw [show onSet V s z = V z from if_pos h]; exact bd z h
    · rw [show onSet V s z = ⊥ from if_neg h]; exact ⟨inferInstance,by simp⟩
  let W := BorelField.ofBoundedGraph _ (graph_onSet V graph ms) b hb
  have eq z (h : z ∈ s) : W.space z = V z := if_pos h
  obtain ⟨r,hr,F,hF⟩ := W.exists_profileFrame erg b (.of_forall hb) fun g => by
    filter_upwards [hs,cov g] with z hz he; rw [eq _ hz,eq _ ((inv g z).2 hz),he]
  exact ⟨r,hr,F,(hF.and hs).mono fun z ⟨h,hz⟩ => ⟨h.1,h.2.trans (eq z hz)⟩⟩

end
end E101.Bundle
