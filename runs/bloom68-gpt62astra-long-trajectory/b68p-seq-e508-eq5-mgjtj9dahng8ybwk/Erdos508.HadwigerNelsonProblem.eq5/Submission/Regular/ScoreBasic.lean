import Submission.Regular.Basic

/-! # Scores for one- and two-step exclusions in a spatial coloring -/

namespace Erdos508.Regular
open MeasureTheory Finset

/-- A name is denied by a local ban or by neighbors of that name. -/
noncomputable def deny (R : Rim) (V : Bans) (c : Coloring) (j : Name) (x : ℂ) : ℝ :=
  max ((V j).indicator (fun _ => (1 : ℝ)) x) (R.avg (bit c j) x)

/-- At a parent site, test every name other than `b`. -/
noncomputable def parentScore (R : Rim) (V : Bans) (c : Coloring) (b : Name) (y : ℂ) : ℝ :=
  ∏ j ∈ univ.erase b, deny R V c j y

/-- At the root, each competing name must be banned or have a forced parent. -/
noncomputable def score (R : Rim) (V : Bans) (c : Coloring) (a : Name) (x : ℂ) : ℝ :=
  ∏ b ∈ univ.erase a, max ((V b).indicator (fun _ => (1 : ℝ)) x) (R.avg (parentScore R V c b) x)

end Erdos508.Regular
