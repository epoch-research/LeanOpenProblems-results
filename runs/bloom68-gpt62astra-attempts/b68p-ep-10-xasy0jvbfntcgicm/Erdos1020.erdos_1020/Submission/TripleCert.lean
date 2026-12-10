import Submission.TripleDefs
import Submission.TripleCertData8
import Submission.TripleCertCases

/-!
# Local inequalities on the eight- and eleven-vertex cores

`TripleCertModel` enumerates pairs and triples together: a pair is the sorted
triple obtained by adjoining the virtual last vertex. `lower_present` proves
closure under the componentwise order from the layer hypotheses.

`TripleCertSearch` checks a proof DAG. A split lists a link pair and disjoint
core triples forbidden by `Layers.block`. At least one listed row is absent,
so its whole upward cone can be deleted. A leaf either lost a required row or
passes the inequalities at the allowed mask. This latter test is monotone:
deletions can only shrink the link counts and increase the gap counts.

For eleven vertices, `TripleCertPackets` first branches on the missing pair
and the packet blocks. Each block choice is forced to cover a specified as-yet
uncovered vertex, and mask inclusion certifies exhaustiveness of the children.
The matching DAG has 595 nonleaf records and at most two successive splits
per packet case. All table and certificate checks use kernel reduction.
-/
namespace Erdos1020.Triples

theorem local_eleven (L C B : Shift.Family 11) (W : Finset (Fin 11))
    (hl : Layers L C 3) (hp : Packets L C B W 3) : LocalOK L C B :=
  Cert.eleven_bound L C B W hl hp

theorem local_eight (L C : Shift.Family 8) (hl : Layers L C 2) :
    20*L.card ≤ 13*(gaps C).card := Cert.eight_bound L C hl

end Erdos1020.Triples
