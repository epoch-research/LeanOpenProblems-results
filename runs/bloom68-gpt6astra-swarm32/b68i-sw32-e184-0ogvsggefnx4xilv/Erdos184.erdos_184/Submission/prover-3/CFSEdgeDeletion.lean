import Submission.CFSLayerBasic

/-!
# Finite edge-deletion budgets for CFS reservoir paths

The handshaking and saturation arguments below are adapted from the independently
verified `ReservoirRouting` support library (prover-10). Only those short finite
counting declarations needed here are reproduced, in the namespace `CFS`.
-/

namespace CFS

open Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- Number of deleted unordered edges incident with a vertex. -/
noncomputable def edgeLoad (E : Finset (Sym2 V)) (v : V) : ℕ := by
  classical
  exact (E.filter fun e ↦ v ∈ e).card

/-- Every edge of `E` is internal to `U`. -/
def InternalEdges (E : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∀ e ∈ E, ∀ v ∈ e, v ∈ U

lemma edgeLoad_eq_zero_of_not_mem {E : Finset (Sym2 V)} {U : Finset V}
    (hE : InternalEdges E U) {v : V} (hv : v ∉ U) : edgeLoad E v = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro e he hve
  exact hv (hE e he v hve)

lemma edge_not_mem_of_endpoint {E : Finset (Sym2 V)} {U : Finset V}
    (hE : InternalEdges E U) {v w : V} (hw : w ∉ U) : s(v, w) ∉ E := by
  intro hmem
  exact hw (hE _ hmem w (by simp))

/-- Handshaking for an actual finite subset of the graph edges. -/
theorem sum_edgeLoad (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) : ∑ v, edgeLoad E v = 2 * E.card := by
  classical
  have he (e : Sym2 V) (he : e ∈ E) :
      (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
    calc
      _ = e.toFinset.card := by
        simp only [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext v
        simp
      _ = 2 := Sym2.card_toFinset_of_not_isDiag e
        (G.not_isDiag_of_mem_edgeFinset (hE he))
  calc
    ∑ v, edgeLoad E v = ∑ v, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
      simp only [edgeLoad, Finset.card_filter]
    _ = ∑ e ∈ E, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ _e ∈ E, 2 := Finset.sum_congr rfl he
    _ = 2 * E.card := by simp [Nat.mul_comm]

/-- Vertices with at least `τ` deleted incident edges. -/
noncomputable def saturated (E : Finset (Sym2 V)) (τ : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ τ ≤ edgeLoad E v

@[simp] theorem mem_saturated (E : Finset (Sym2 V)) (τ : ℕ) (v : V) :
    v ∈ saturated E τ ↔ τ ≤ edgeLoad E v := by
  classical
  simp [saturated]

theorem saturated_card_mul_le (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (τ : ℕ) :
    τ * (saturated E τ).card ≤ 2 * E.card := by
  classical
  calc
    τ * (saturated E τ).card = ∑ _v ∈ saturated E τ, τ := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ saturated E τ, edgeLoad E v :=
      Finset.sum_le_sum fun v hv ↦ (mem_saturated E τ v).mp hv
    _ ≤ ∑ v, edgeLoad E v :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * E.card := sum_edgeLoad G E hE

theorem saturated_card_le (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) {τ H : ℕ} (hτ : 0 < τ)
    (hbudget : 2 * E.card ≤ τ * H) : (saturated E τ).card ≤ H := by
  exact Nat.le_of_mul_le_mul_left ((saturated_card_mul_le G E hE τ).trans hbudget) hτ

/-- The vertices joined to `v` by a deleted edge. -/
noncomputable def deletedNeighbors (E : Finset (Sym2 V)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ s(v, w) ∈ E

@[simp] theorem mem_deletedNeighbors (E : Finset (Sym2 V)) (v w : V) :
    w ∈ deletedNeighbors E v ↔ s(v, w) ∈ E := by
  classical
  simp [deletedNeighbors]

theorem card_deletedNeighbors_le (E : Finset (Sym2 V)) (v : V) :
    (deletedNeighbors E v).card ≤ edgeLoad E v := by
  classical
  apply Finset.card_le_card_of_injOn (fun w ↦ s(v, w))
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(mem_deletedNeighbors E v w).mp hw, by simp⟩
  · intro x _ y _ hxy
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact h.2
    · exact h.2.trans h.1

end CFS
