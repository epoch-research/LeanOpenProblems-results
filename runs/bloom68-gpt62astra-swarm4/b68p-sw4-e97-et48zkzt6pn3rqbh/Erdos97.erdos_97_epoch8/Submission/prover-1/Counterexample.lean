import Submission.Pattern
import Submission.Base
import Submission.Offsets
import Submission.Slopes
import Submission.Jet
import Submission.Circle
import Submission.Motion
import Submission.Realize
import Submission.Transfer

/-! # A convex polygon with four equidistant vertices from every vertex

Each site is a complex product with two types of factors, half and full, on some
finite support of labels. The three layers have respectively (4,3), (4,4),
(5,3) half/full labels. The pattern supplies four successors of each site:
add a full label, change a full label to half, or remove a half label, according
to the layer. The gain for a move is the ratio of the new product to the old one.
The exact circle equations for the gains make the four distances equal.

Before perturbation the layers collapse to the three vertices of a triangle.
At each of those vertices the perturbations have a common first-order tangent.
The second-order normal displacement, up to a layerwise constant, is minus
`height`. Strict lower supporting lines for this height function give strict
support at every perturbed site, simultaneously, at a sufficiently late finite
stage of the perturbation.
-/

open EuclideanGeometry

namespace E97

theorem counterexample : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ (A.filter fun q => dist p q = r).card ≥ 4 := by
  obtain ⟨ι, σ, fi, fs, ns, d, ⟨D⟩⟩ := exists_pattern
  let := fi
  let := fs
  let := ns
  let := d
  obtain ⟨P, hP⟩ := exists_params (ι := ι) exists_base
  obtain ⟨m, hm⟩ := exists_slopes D P hP
  obtain ⟨M⟩ := exists_motion P jetRules circRules
  obtain ⟨f, hsupport, hsucc⟩ := constructWitness D P M m hm jetRules
  exact transfer f hsupport hsucc

end E97
