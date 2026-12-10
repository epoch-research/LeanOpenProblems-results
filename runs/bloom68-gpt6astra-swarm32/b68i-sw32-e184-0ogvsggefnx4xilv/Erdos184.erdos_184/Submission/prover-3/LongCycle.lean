import Submission.ColoredLiftPrerequisites.EdgeDecomposition
import Submission.ColoredLiftPrerequisites.LongCycle

/-!
# Compatibility entry point for the peer colored-lift dependency tree

The two imported sources are byte-for-byte copies of peer7's published
singleton-decomposition helper and long-cycle helper. The original helper at
`Submission.EdgeDecomposition` is preserved: it supplies the online-pairing
API, whereas the peer cleanup uses distinct names from the helper imported
here. Moving the unmodified peer sources under `ColoredLiftPrerequisites`
allows both libraries to coexist without changing any protected source or
any colored-lift proof.
-/
