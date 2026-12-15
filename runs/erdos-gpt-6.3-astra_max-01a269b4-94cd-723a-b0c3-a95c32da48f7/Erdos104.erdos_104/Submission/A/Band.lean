import Submission.A.Cases
import Submission.A.Same
import Submission.A.Opp
import Submission.A.Tight

namespace Erdos104.A

/-- A dense sequence would have one on which the least absolute cross product
of incident unit normals is constant up to bounded factors. -/
theorem get_band (h : Dense (fun _ _ => True)) : Banded := by
  rcases cases h with H|H
  · exact same_band (by norm_num) H
  · have hg : Dense (fun d E => Cluster (1/100) d E ∧ Opp d E) :=
      cluster (by norm_num) H fun d E _ _ a F hF _ hc => ⟨hc,fun e he => a e (hF he)⟩
    exact opp_band (tight hg (fun _ _ _ t => t) fun _ _ _ _ t _ hF _ hT =>
      ⟨fun e he => t.2 e (hF he),hT⟩)

end Erdos104.A
