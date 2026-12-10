import Submission.Geometry.Targets
import Submission.Geometry.PairFiniteContact

/-! # Local finiteness of pair-covered centers

The locus is an intersection of closed pointwise rim tests. Its points
are isolated by the two-rim test, so compact windows cut out finite sets.
-/

namespace Erdos508.Geometry
open Set Filter Topology

theorem Cover.isClosed_pairAt (C : Cover) (a b : Fin 5) :
    IsClosed {x | C.PairAt a b x} := by
  simp only [PairAt, mem_L, ofPred_forall]
  apply isClosed_iInter
  intro u
  change IsClosed ((fun x : ℂ => x + (u : ℂ)) ⁻¹' (C.F a ∪ C.F b))
  exact (isClosed_closure.union isClosed_closure).preimage (continuous_id.add continuous_const)

theorem Cover.isDiscrete_pairAt (C : Cover) (hs : C.Shadows) (hb : C.BinaryLaw)
    {a b : Fin 5} (hab : a ≠ b) : IsDiscrete {x | C.PairAt a b x} := by
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  apply le_pure_iff.mpr
  change ∀ᶠ y in 𝓝[{z | C.PairAt a b z}] x, y = x
  rw [eventually_nhdsWithin_iff]
  have ht : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun y : ℂ => y - x) by fun_prop).tendsto x
  filter_upwards [ht.eventually (PairFinite.isolated_offset hs hb hab hx)] with y hy hyp
  exact sub_eq_zero.mp (hy (by rwa [show x + (y - x) = y by abel]))

theorem Cover.pairFinite (C : Cover) (hs : C.Shadows) (hb : C.BinaryLaw) : C.PairFinite := by
  intro a b hab K hK
  change (K ∩ {x | C.PairAt a b x}).Finite
  exact (hK.inter_right (C.isClosed_pairAt a b)).finite ((C.isDiscrete_pairAt hs hb hab).mono inter_subset_right)

end Erdos508.Geometry
