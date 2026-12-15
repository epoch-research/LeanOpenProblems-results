import Submission.Replace
import Submission.Smooth
import Submission.SliceReduce
import Submission.SliceRows
import Submission.SliceMix
import Submission.SliceDetect
import Submission.Extraction
import Submission.Rigidity

/-! # Inverse theorem including a possibly unbounded test input -/

namespace E773
open Filter
variable [Scale] {W : Weights}

theorem lastSlot (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i)) : LastSlot W := by
  intro v f g h hv hf hg hh hl
  obtain ⟨f',hf',h1⟩ := smooth_packet (by decide : 30 ≤ 500) hf
  obtain ⟨g',hg',h2⟩ := smooth_packet (by decide : 30 ≤ 500) hg
  obtain ⟨h',hh',h3⟩ := smooth_packet (by decide : 30 ≤ 500) hh
  have ht := L_packet_stability hw hs hv hf.bdd hg.bdd hh.bdd
    hf'.pack.bdd hg'.pack.bdd hh'.pack.bdd h1 h2 h3
  have hl' : ¬ Tiny (vc (L W v (wave f') (wave g') (wave h'))) := by
    intro hu
    apply hl
    apply (ht.add hu).mono (vc_nonneg _)
    to_ev
    exact .of_forall fun i => norm_le_norm_sub_add (L W v f g h i) (L W v (wave f') (wave g') (wave h') i)
  obtain ⟨s,hs,hl⟩ := LS.reduce_smooth hv hf' hg' hh'
    (L_to_hot_first hw hv hf'.pack.bdd hg'.pack.bdd hh'.pack.bdd hl')
  exact LS.slice_detect hv hs hl (LS.rows_mix hs (LS.large_rows hv hs hl))

theorem inverse_lattice (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i)) : Inverse W :=
  inverse_of_last hw hs (extraction hw) rigidity (lastSlot hw hs)
end E773
