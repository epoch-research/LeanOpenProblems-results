import Submission.Assembly
import Submission.Splice31

/-! # The sparse bit-flip theorem satisfies the assembly's splice specification. -/

theorem E138.splice_spec : E138.SpliceSpec := by
  intro α _ s k hs _hk G E hmult hbal hbudget
  obtain ⟨flip, hflip⟩ := E138.splice hs G E
    (fun w hw => hmult w (Finset.mem_union.mp hw)) hbal hbudget
  refine ⟨flip, ?_⟩
  intro w hw z hmono
  obtain ⟨t, ht⟩ := hflip w (Finset.mem_union.mpr hw) z
  exact ht (hmono t)
