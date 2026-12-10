import Submission.HNLocal.Compact49

/-! Optional import *instead of* `HNLocal.StencilFinite` for clients of `no_assignment`.
Import `HNLocal.Compact49` itself to coexist with the original theorem name. -/
namespace HNLocal.Stencil

theorem no_assignment (D : Site → Finset Ink) : ¬ Assignment D := no_assignment_compact D

end HNLocal.Stencil
