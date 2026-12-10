import Submission.E713.PCVFlags
import Submission.E713.PCVClosure
import Submission.E713.PCVAmbiguity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Closing the table at the boundary (PrismFlux §5). The table on each
host, not just eventually, is the one given by its actual closed blocks. -/
namespace Erdos713Partial.Prism

/-- Boundary flux plus thinness give a closed partial Steiner table with
asymptotically full domain on the original host sequence. -/
theorem covered_of_boundary (pb : PairedBound) (cut : CutLemma) (hs : Hosts)
    (bd : Boundary hs) (ht : Thin hs) : Nonempty (Covered hs) := by
  refine ⟨⟨fun i ↦ PCV.table (hs.G i),fun i ↦ PCV.closed_table (hs.G i),?_⟩⟩
  exact ((PCV.ua_clean₂ hs bd ht).and (PCV.ua_unambiguous pb cut hs ht)).mono
    (fun _ _ h ↦ PCV.dom_of_clean h.1 h.2)

end Erdos713Partial.Prism
