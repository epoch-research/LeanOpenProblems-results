import Submission.NonFano.GroupWireExtremal
import Submission.NonFano.Capped

/-! # Trimming hosts without a uniform star wiring

First trim any `NoGroupWire` host, without reference to a forbidden graph.
The `F`-free adapters need the copy obstruction only on `Fin n`, and return
the same caps, spanning trims and unbounded-order witnesses as `Capped`.
-/

namespace NonFano
open Finset SimpleGraph
universe u

/-- Order-preserving trim for the entire hereditary `NoGroupWire` class. -/
theorem trim_loss_of_noGroupWire (r b T₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 0 < K → ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], NoGroupWire r b T₀ G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        (A / Real.sqrt K) * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  obtain ⟨c,hc,h⟩ := exists_noGroupWire_bound.{u} r b T₀
  refine ⟨8*c*Real.sqrt (2*c), by positivity, ?_⟩
  intro K hK V _ _ G _ hG
  have hind : InducedBound G c := by
    intro U; rw [card_edges_onSet, scale32_eq_rpow]
    have hcard : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
    simpa only [hcard] using h (G.induce (U : Set V)) (hG.of_copy (Copy.induce G _))
  simpa only [scale32_eq_rpow] using trim_loss_le G hc.le hK hind

/-- A single cap works on every `NoGroupWire` host, even without a specified `F`. -/
theorem exists_uniform_cap_of_noGroupWire (r b T₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoGroupWire r b T₀ G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        ε * (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  obtain ⟨A,hA,h⟩ := trim_loss_of_noGroupWire.{u} r b T₀
  refine ⟨(A/ε)^2, by positivity, ?_⟩
  intro V _ _ G _ hG
  have h' := h ((A/ε)^2) (by positivity) G hG
  rwa [Real.sqrt_sq (by positivity : 0 ≤ A/ε), div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne'] at h'

variable {W : Type*} (F : SimpleGraph W) (r b T₀ : ℕ)
variable (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G → NoGroupWire r b T₀ G)
include hF

/-- Quantitative trimming adapter: loss is `O(n^(3/2)/√K)` for all `F`-free hosts. -/
theorem trim_loss_groupwire :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 0 < K → ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        (A / Real.sqrt K) * (Fintype.card V : ℝ)^(3/2 : ℝ) :=
  trim_loss_of_isBigO.{u} F (extremalNumber_isBigO_of_noGroupWire F r b T₀ hF)

/-- `exists_uniform_cap` with the forbidden group-wire implication in place of a big-O input. -/
theorem exists_uniform_cap_groupwire {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (trimmed G (K * Real.sqrt (Fintype.card V))).edgeFinset.card +
        ε * (Fintype.card V : ℝ)^(3/2 : ℝ) :=
  exists_uniform_cap.{u} F (extremalNumber_isBigO_of_noGroupWire F r b T₀ hF) hε

/-- Extract capped `F`-free witnesses without shrinking the orders. -/
theorem exists_capped_at_unbounded_orders_groupwire {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε)
    (hu : ∀ N : ℕ, ∃ n ≥ N, p * (n : ℝ)^(3/2 : ℝ) < (extremalNumber n F : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      F.Free H ∧ (H.maxDegree : ℝ) ≤ K * Real.sqrt n ∧
      (p-ε) * (n : ℝ)^(3/2 : ℝ) < H.edgeFinset.card :=
  exists_capped_at_unbounded_orders F (extremalNumber_isBigO_of_noGroupWire F r b T₀ hF) hp hε hu

end NonFano
