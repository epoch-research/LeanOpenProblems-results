import Submission.CurveSparseBridge25
import Submission.SieveRole28

/-! Interface between finite moving-pattern exclusion and the height core. -/
namespace Erdos101.FinitePictures25
universe u v

/-- Actual real-geometry sweep profile for the standard sampler. -/
theorem Sparse.sweep_uniform (h : Sparse) (s t D : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ N, SieveRole28.Uniform.{u,v} s t D N := by
  obtain ⟨N,H⟩ := h.curve_sparse s t D hs ht
  refine ⟨N,?_⟩
  intro A W _ _ row hn hdist pair deg z hzi line cap
  exact H row z hn hzi hdist pair line cap deg

end Erdos101.FinitePictures25
#print axioms Erdos101.FinitePictures25.Sparse.sweep_uniform
