import Submission.Block
import Submission.TransferSeed
import Submission.TransferEncode

namespace DSS

/-- Starting with unit scalar weights (so the scalar sum is cardinality),
transfer the finite quotient labels of a balanced lattice to natural weights. -/
theorem witness_of_balanced {I : Type} [Fintype I] (K : AddSubgroup (Word I))
    (hf : K.index ≠ 0) (hb : Balanced K) :
    Witness (4 * (K.index : ℝ) / 2 ^ Fintype.card I) := by
  obtain ⟨r, q, g, hq, hprod, hrec⟩ := Transfer.cyclic_seed K hf hb
  refine Transfer.scalarize _ r I q g (fun _ => 1) 1 hq (by decide) (fun _ => le_rfl) ?_ ?_
  · intro s t hs hg
    exact hrec s t (by simpa using hs) hg
  · rw [hprod, div_mul_cancel₀ _ (by positivity)]
    have hk : (0 : ℝ) < K.index := by exact_mod_cast Nat.pos_of_ne_zero hf
    simpa using (by linarith : (K.index : ℝ) < 4 * K.index)

end DSS
