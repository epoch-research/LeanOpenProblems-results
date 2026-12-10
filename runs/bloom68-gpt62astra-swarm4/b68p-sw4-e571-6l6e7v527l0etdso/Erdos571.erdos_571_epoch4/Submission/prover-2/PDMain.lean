import Submission.Quant
import Submission.Endpoint
import Submission.PDStretch
import Submission.PDColor

/-! # The rational exponent theorem from the tagged subdivision upper bound -/

namespace Erdos571

open SimpleGraph Filter

/-- The generic `pathDens_upper` statement, at the vertex universe used by `HasPDTransfer`. -/
abbrev PathDensUpperInput : Prop :=
  ∀ {V : Type} [Fintype V] (F : SimpleGraph V) (χ : V → Bool) (L : ℕ),
    0 < L → F.Connected → (∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) →
    ∀ {t : ℝ}, 0 ≤ t → t < 1 → ExUpper F t →
      ExUpper (pathDens F χ L) (1 / ((L : ℝ) + 1 - t))

/-- Choose a proper Boolean coloring. Its two-tag extension realizes the stretch and has
all the connectivity, coloring, edge and growth properties required by the recursion. -/
theorem hasPDTransfer_of_upper (upper : PathDensUpperInput) : HasPDTransfer := by
  classical
  intro v F k t hF hb he ht ht' hbig
  obtain ⟨χ, proper, _⟩ := exists_bool_coloring hb
  have hL : 0 < k + 1 := Nat.succ_pos k
  refine ⟨PDVertex F χ (k + 1), inferInstance, pathDens F χ (k + 1),
    ⟨pdStretch F χ k (fun h ↦ proper h)⟩, pathDens_connected F χ _ hL proper he,
    pathDens_isBipartite F χ _, pathDens_nonempty_edge F χ _ hF.nonempty.some, ?_⟩
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 - t = (k : ℝ) + 2 - t := by push_cast; ring
  simpa only [hcast] using upper F χ (k + 1) hL hF proper ht ht' hbig

/-- Once the generic upper theorem is in scope, `exact main_of_upper pathDens_upper`
proves the rational exponent statement, including the matching endpoint. -/
theorem main_of_upper (upper : PathDensUpperInput) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
          (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ)) :=
  rational_of_transfer (hasPDTransfer_of_upper upper) (by simpa only [Rat.cast_one] using endpoint_one)

end Erdos571
