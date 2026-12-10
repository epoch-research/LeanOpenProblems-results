import Submission.Route
import Submission.ExtractFan
import Submission.Clean
import Submission.Link
import Submission.Regularize
import Submission.Transform
import Submission.Compress
import Submission.Generic
import Submission.Compact

namespace E571

private theorem richForces (S : Shape) (k : ℕ) : RichForces S k := by
  intro l hl hl' b
  obtain ⟨M,m,hr⟩ := route S k l hl hl'
  obtain ⟨T,D₀,he⟩ := extractFan l b M m hl
  refine ⟨T,D₀,?_⟩
  intro W _ G _ D hd hdeg v Y hy hm
  exact hr W G (he W G D hd hdeg v Y hy hm)

/-- The rooted two-anchor operation sends an upper excess `x` to `1/(k+2-x)`.
Here `k` counts the private internal vertices per substituted edge. -/
theorem upperStep (P : Template) (k t : ℕ) {x : ℝ} (ht : 0 < t) (hE : Nonempty P.E)
    (hx : 0 ≤ x) (hx' : x < 1) (hu : (P.power t).Upper x) :
    ((transform P k).power t).Upper (((k:ℝ)+2-x)⁻¹) := by
  have hd : 1 < (k:ℝ)+2-x := by linarith only [(Nat.cast_nonneg k : (0:ℝ) ≤ k), hx']
  have hd₀ : 0 < (k:ℝ)+2-x := by linarith
  apply transform_upper P k t ht hE
  apply regularize _ _ (inv_pos.mpr hd₀) ((inv_lt_one₀ hd₀).mpr hd)
  apply link_bound _ _ _ hx hx' hu
  exact fun K hK => cleanPaths_of_richForces _ k K hK (richForces _ _)

theorem finiteFree (P : Template) (hu : 0 < P.nu) (hle : P.nu ≤ P.ne) : P.FiniteFree :=
  finiteFree_of_genericFree P (generic_of_compress P hu (compress P hle))

end E571
