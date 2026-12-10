import Submission.E713.PBDMass
import Submission.E713.PBDPeak

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Flux reversal and the boundary at an already-trimmed peak. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713Partial.Prism

/-- On thin, capped hosts the flux inequality controls high-to-low square
incidences. At the peak, almost every ordered pair is distinct of codegree three. -/
theorem boundary_of_flux (hb : FluxBound) (hs : Hosts) (ht : Thin hs) (hc : Capped hs)
    (hp : AtPeak hs) : Boundary hs := by
  obtain ⟨hH,hL⟩ := PBD.masses hb hs ht hc
  exact ⟨PBD.typical hs hp hH, by simpa only [PBD.above, sum_filter] using hL⟩

end Erdos713Partial.Prism
