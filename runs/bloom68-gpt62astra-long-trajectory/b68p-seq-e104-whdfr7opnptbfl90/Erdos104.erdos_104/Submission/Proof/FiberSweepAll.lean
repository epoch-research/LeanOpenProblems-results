import Submission.Proof.FiberSweepWitness
import Submission.Proof.FiberSweepCartesian
import Submission.Proof.FiberSweepClip

/-! Public entry point for the ordered-tape partition and polynomial extraction modules. -/
namespace Research104.FiberSweep

/-- Retained catalogs are catalogs of the original window, never unions of
many independently small abscissa pools. -/
theorem Drawing.same_catalog {G M X J : Type*} [Fintype M] (T : Drawing G M X J)
    {s : Bits G} {H : ℕ} {j : J} {k : Option G} {i : M} (h : i ∈ T.bin s H j k) : T.window (T.whereAt i)=j :=
  by classical exact (Finset.mem_filter.mp h).2.1

end Research104.FiberSweep
