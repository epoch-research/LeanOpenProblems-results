import Submission.E184.Assemble
import Submission.E184.DenseBlockP3
import Submission.E184.BipCost

/-! # Uniform linear bound -/

namespace Erdos184.EG
open Erdos184.Router
open scoped Classical

private theorem exists_cut : ∃ n : ℕ, Scales.cutoff ≤ n ∧ ∀ t ≥ n, Dyadic.Large t :=
  ⟨max Scales.cutoff (2 ^ (2 ^ Dyadic.J0)), le_max_left _ _,
    fun _ h => Dyadic.large_iff.mpr ((le_max_right _ _).trans h)⟩

/-- An absolute size above both thresholds. Choice keeps its huge numerical value symbolic. -/
noncomputable def sizeCut : ℕ := Classical.choose exists_cut

lemma sizeCut_spec : Scales.cutoff ≤ sizeCut ∧ ∀ t ≥ sizeCut, Dyadic.Large t :=
  Classical.choose_spec exists_cut

/-- An absolute constant; no optimization of the coefficient is needed. -/
noncomputable def coefficient : ℕ := (max 3 sizeCut + 7) * 2 * (2 * (Dyadic.H + 1) + 1)

theorem dense_large (V : Type*) [DecidableEq V] :
    DenseAtLarge V sizeCut 3 (2 * (Dyadic.H + 1)) := by
  intro E U hEU hsize hQ
  obtain ⟨Q, hne, hQU, hdeg⟩ := hQ
  have large : Dyadic.Large U.card := sizeCut_spec.2 _ hsize
  have hd : Dyadic.δ U.card = Scales.delta U.card := by
    simp only [Scales.delta, Scales.l_eq_log2, Scales.j_eq_log2, Dyadic.δ, Dyadic.k, Dyadic.j]
  obtain ⟨s⟩ := denseBlockP3 E U Q hEU large hne hQU (fun v hv => hd ▸ hdeg v hv) (Scales.rankNat U.card)
  have hfloor : Scales.retireMin U.card ≤ Dyadic.first U.card := by
    rw [Scales.retireMin, Scales.l_eq_log2, Scales.j_eq_log2, Dyadic.first, Dyadic.j, Dyadic.k]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  exact ⟨{s with floor_le := hfloor.trans s.floor_le}⟩

theorem linearCost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Cost G.edgeFinset (coefficient * Fintype.card V) := by
  apply cost_edgeFinset_of_dense (N := sizeCut) (H := 2 * (Dyadic.H + 1))
    (C := 3) sizeCut_spec.1 (dense_large V) _ _ G
  · intro X _ _ H hH
    exact BipCost.cost_edgeFinset H hH
  · exact fun he b hb => Cost.of_bipartite he b hb

end Erdos184.EG
