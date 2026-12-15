import Submission.Cu.Web
import Submission.Cu.Motion
import Submission.Cu.Diagram
import Submission.Cu.ToTable

/-! The additive grids obstructing dense arrangements have bounded dimension. -/

namespace Erdos104.Cu

theorem grid_bound : ∃ n : ℕ, ¬Grid n := by
  by_contra! h
  apply toTable h
  intro K ι _ _ _ _ _ t
  obtain ⟨d⟩ := table_diagram t
  obtain ⟨A, B, C, a, b, c⟩ := diagram_web d
  have := d.closed
  have := d.small
  exact no_web d.cell d.gp ⟨_, d.pr, d.sa⟩ ⟨_, d.pr, d.sb⟩ ⟨_, d.pr, d.sc⟩ a b c

end Erdos104.Cu
