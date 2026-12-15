import Submission.LineColor
import Submission.RootColor
import Submission.CoreDesign
import Submission.PrimeDesign

/-!
# Nearly uniform residue systems with inexpensive labels

We use an indexed variant of the parabola construction in Cilleruelo, Ruzsa
and Vinuesa (arXiv:0909.5024). An extra coordinate records the coefficient
index. The two roots of a representation equation are usually distinguished
by a coloring built from anisotropic forms. This keeps the entropy of the
labels, multiplied by the number of representations, small compared to the
logarithm of the modulus.
-/

namespace Erdos66

theorem finite_supply : Supply :=
  prime_supply (core_supply (root_supply line_supply))

end Erdos66
