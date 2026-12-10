import Submission.DenseFinishLocal
import Submission.ThickMain

/-! # Dense decomposition from the porter

`Thick.flush_core_family` instantiates `Thick.cross_flush` with
`@E184.exists_bounded_paths`; no thick-flush or path hypothesis remains.
-/
namespace E184

/-- A porter gives a uniform linear piece bound for any covering dense core family. -/
theorem denseSolver_of_porter (hp : PorterSolver) : DenseSolver :=
  Dense.of_flush_porter Thick.flush_core_family hp

end E184
