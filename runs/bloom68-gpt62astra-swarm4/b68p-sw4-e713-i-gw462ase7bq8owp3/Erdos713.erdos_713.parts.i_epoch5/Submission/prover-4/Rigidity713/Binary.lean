import Submission.Rigidity713.BinaryFree
import Submission.Rigidity713.BinaryPattern

/-! # A dyadic lower bound for `linEx`

Specialize the affine polarity graph to the field of order `2^k`, then relabel
its vertices by `Fin` to enter the supremum defining `linEx`.
-/

open SimpleGraph Finset Fintype
open scoped Classical

namespace Rigidity713

/-- A witness on any finite vertex type can be used in the supremum over
labeled graphs. -/
theorem card_edgeFinset_le_linEx {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hf : B.Free G) (hl : Linear G) :
    G.edgeFinset.card ≤ linEx (card V) := by
  let e := Fintype.equivFin V
  let i := Iso.map e G
  have hf' : B.Free (G.map e) := (free_congr_right i).mp hf
  have hl' : Linear (G.map e) := (linear_iff_C4free _).mpr
    ((free_congr_right i).mp ((linear_iff_C4free _).mp hl))
  have hmem : G.map e ∈ univ.filter (fun H : SimpleGraph (Fin (card V)) => B.Free H ∧ Linear H) := by
    rw [mem_filter_univ]
    exact ⟨hf', hl'⟩
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := i.card_edgeFinset_eq
    _ ≤ linEx (card V) := by
      convert! Finset.le_sup (f := fun H : SimpleGraph (Fin (card V)) => H.edgeFinset.card) hmem

/-- On `q²` vertices for `q = 2^k`, the extremal graph has at least
`q²(q − 1)/2` edges. The integral form avoids division. -/
theorem linEx_binary (k : ℕ) (hk : 0 < k) :
    (2^k)^2 * (2^k - 1) ≤ 2 * linEx ((2^k)^2) := by
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite _
  have hc : card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k hk.ne'
  have h := card_edgeFinset_le_linEx (Binary.host_free (K := K)) Binary.host_linear
  simpa [Binary.XY, hc, pow_two] using
    (Binary.host_edges (K := K)).trans (Nat.mul_le_mul_left 2 h)

end Rigidity713
