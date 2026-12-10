import Submission.Erdos713.NativeClean
import Submission.Erdos713.FromAvg

/-! The unrestricted finite clean-path law follows by removing successive collisions in the marked prefix. -/
namespace E713.Fine
open PPath RunKernel
open scoped BigOperators Classical

theorem cleanLaw (V W : Type*) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W] : CleanLaw V W := by
  intro k S P pin near B J emit touch out s I p
  apply from_avg
  intro he ht ho hs hP hr hS hSr hSm hw hj hsh hcell hmark hval hi hd
  have h := clean_density k P S pin near B J emit touch out s I p he ht ho hs hP hr hS hSr hSm hw hj
    hsh hcell hmark hval hi hd
  convert h using 1
  simp only [prefixPenalty,stepErr,finishErr]; ring
  rfl

end E713.Fine
