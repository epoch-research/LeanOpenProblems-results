import Submission.Geometry.Triple
import Submission.Geometry.PairFinite
import Submission.Geometry.Binary
import Submission.Geometry.Normalize
import Submission.Geometry.Flower
import Submission.Geometry.Walk

/-! # A normalized cover has a junction of multiplicity at least four

A switched exact triple cannot propagate indefinitely while remaining an
exact triple. Following the zeroth slot gives a bounded walk with infinitely
many directions, whereas binary-rim centers of each pair are locally finite.
-/
namespace Erdos508.Geometry

theorem Cover.finite_pairs (C : Cover) : C.PairFinite :=
  C.pairFinite C.shadows (C.binaryLaw C.shadows)

theorem Cover.small (C : Cover) : C.Small := C.small_of_pairFinite C.finite_pairs

/-- Starting just from open independent sets, we can pass to a cover with
both the opposite-cone test and a multiple center to which it applies. -/
theorem Cover.exists_high_cover (C : Cover) : ∃ D : Cover, D.Opposite ∧ ∃ x, 4 ≤ (D.L x).card := by
  obtain ⟨D,hop⟩ := C.exists_opposite_of_small Cover.small
  refine ⟨D, hop, ?_⟩
  by_contra! hn
  have hcap (y : ℂ) : (D.L y).card ≤ 3 := by have := hn y; omega
  obtain ⟨x,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := exists_triple_closure D.U D.opened D.indep D.covers
  have hh : ({i,j,k} : Finset (Fin 5)) ⊆ D.L x :=
    Finset.insert_subset (D.mem_L.mpr hi) (Finset.insert_subset (D.mem_L.mpr hj)
      (Finset.singleton_subset_iff.mpr (D.mem_L.mpr hk)))
  have hthree : 3 ≤ (D.L x).card := by simpa [hij,hjk,hik] using Finset.card_le_card hh
  have ht : D.TripleRims := D.tripleRims hop
  have hb := D.binaryLaw D.shadows
  have start := D.exists_flip hb ht (hthree.antisymm' (hcap x))
  exact D.walk_false D.finite_pairs ht ⟨x,start⟩ (fun _ _ => D.flower_step D.shadows hb ht hcap)

end Erdos508.Geometry
