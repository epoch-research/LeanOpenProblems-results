import Submission.Layer19

/-! Application of complete-layer CRV sign estimates with a phase depending on the sum.
Written on `Model` and the actual free lower prefix. The statement is independent of which
construction realizes the sign table. -/

namespace Erdos66.SlopeLayers
open Finset

/-- A uniform product-sum estimate on *each* exact integer layer. SignFamily.natLayer in
`RollingSigns15.lean` is definitionally the same set as `pairLayer` here. -/
protected def LayerApprox {I : Type*} (A B : ℕ) (C : Finset I) (sg : I → ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ (h : ℕ) (u : I → ℝ), (∀ c ∈ C, |u c| ≤ 1) →
    |(∑ e ∈ pairLayer A B h, ∏ c ∈ C, (1+(sg c e.1*sg c e.2)*u c)) -
      (pairLayer A B h).card| ≤ E

/-- The uniform exact-layer estimate can be applied with an arbitrary target phase depending
on `i+j`, not on its particular splitting. -/
theorem sum_layer_phase {I : Type*} (A B : ℕ) (C : Finset I) (sg : I → ℕ → ℝ) (E : ℝ)
    (hf : SlopeLayers.LayerApprox A B C sg E) (phase : I → ℕ → ℝ)
    (hp : ∀ c∈C, ∀ h, |phase c h|≤1) (h : ℕ) :
    |(∑ e ∈ pairLayer A B h, ∏ c ∈ C, (1+(sg c e.1*sg c e.2)*phase c (e.1+e.2))) -
      (pairLayer A B h).card| ≤ E := by
  have eqn (e : ℕ×ℕ) (he : e∈pairLayer A B h) : e.1+e.2 = h := (mem_filter.mp he).2
  apply (le_of_eq_of_le _ (hf h (fun c => phase c h) (fun c hc => hp _ hc h)))
  congr 2
  apply sum_congr rfl
  exact fun e he => by rw [eqn e he]

/-- Product estimate on the actual free lower prefix with its two endpoint slope labels, for
an arbitrary collection of shared field factors and phases depending on the sum index. -/
theorem model_zmod_prefix_product {I : Type*} (M : Roll.Model) (t u : ℕ) {q L : ℕ} [NeZero L]
    (periods : (M.k t=q ∧ M.k u∣q) ∨ (M.k u=q ∧ M.k t∣q))
    (hqk : q ≤ 2*(min (M.k t) (M.k u))) (hqL : q∣L) (s : ZMod L)
    (C : Finset I) (sg : I → ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hf : SlopeLayers.LayerApprox (M.k t) (M.k u) C sg E) (phase : I → ℕ → ℝ)
    (hp : ∀ c∈C, ∀ h, |phase c h|≤1) :
    |(∑ r : ZMod L, ∏ c ∈ C, (1 + (sg c (M.label t r.val) * sg c (M.label u (s-r).val)) *
        phase c (M.label t r.val + M.label u (s-r).val))) - L| ≤ (L:ℝ)/q * (3*E) := by
  apply model_zmod_prefix_error M t u periods hqk hqL s
    (fun i j => ∏ c∈C, (1+(sg c i * sg c j)*phase c (i+j))) E hE
  exact sum_layer_phase (M.k t) (M.k u) C sg E hf phase hp

end Erdos66.SlopeLayers
#print axioms Erdos66.SlopeLayers.model_zmod_prefix_product
