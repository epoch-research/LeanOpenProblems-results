import Submission.E713.PrismTraceFail
import Submission.E713.PrismSpectrum
import Submission.E713.PrismPaired
import Submission.E713.PrismCut
import Submission.E713.PrismFlux
import Submission.E713.PrismPrune
import Submission.E713.PrismBoundary
import Submission.E713.PrismCover
import Submission.E713.PrismReverse
import Submission.E713.PrismLabels
import Submission.E713.PrismHosts
import Submission.E713.PrismReflect

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The doubled-witness split prism contradicts a universal power law

`J` is a fixed bipartite incidence graph. Each of two cyclic lists has 64
triples, with two witnesses per triple. Corresponding third points on the
lists coincide except on the split rung. Ternary field graphs give the lower
coefficient `Real.sqrt 3 / 2`. A pure power law would produce peak hosts also
at `dipOrder`, away from orders of elementary binary and ternary groups.
The paired-cycle bound gives a covered triple table in these hosts, while the
reversal and finite-group arguments rule out precisely those orders. -/

namespace Erdos713Partial.Prism

theorem not_fullClaim : ¬FullClaim := by
  intro claim
  have pb : PairedBound := pairedBound_of_walkBound (walkBound_of_traceFail traceFail)
  obtain ⟨hs, peak, thin, cap, hn⟩ := hosts_of_claim claim (prunes_of_paired pb cutLemma)
  have bd := boundary_of_flux (fluxBound_of_paired pb cutLemma) hs thin cap peak
  obtain ⟨blocks⟩ := covered_of_boundary pb cutLemma hs bd thin
  have rev := reverses_of_covered hs blocks thin
  obtain ⟨labels⟩ := labels_of_reverses hs blocks rev
  exact labels_not_atPeak_dipOrder hs blocks labels id (.of_forall hn) peak

end Erdos713Partial.Prism
