import Submission.ShellInverse773
import Submission.P773FiniteInverse

/-! # Discharging the label inverse on actual prime chart families -/

namespace ShellInverse773
open Filter Finish773 LiftKernel773 ChirpDict773Consumer Erdos773.Native

/-- A single exponent works for every extracted family and every original role. -/
theorem exists_labelInverse : ∃ C : ℕ, LabelInverse C := by
  obtain ⟨C, _, go⟩ := P773FiniteInverse.prime_family_first_chirp
  refine ⟨C, ?_⟩
  intro p n b K S₀ F r d E hn hK hb _ sep cap D
  have hp : 0 < p := (pow_pos (show 0 < K by omega) C).trans_le sep
  let T := d.forRole r (F.cropped n)
  obtain ⟨hf, ha, hg, hw⟩ := D.slots
  exact go hp hn sep hb D.dense D.pairs D.proper D.heights D.qfiber cap
    T.first T.second T.third T.fourth hf ha hg hw D.signal

/-- On every strictly increasing rich shell sequence the mixed inverse now has no
finite analytic premise. The ultrafilter is the one specified by the caller. -/
theorem sequentialMixedInv {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {k : ℕ → ℕ} (hk : StrictMono k) (hr : RichShells k) :
    SequentialMixedInv U (X k) (fun i => slices (k i)) (HD k) := by
  obtain ⟨C, hC⟩ := exists_labelInverse
  exact sequentialMixedInv_of_labelInverse hC hU hk hr

end ShellInverse773
