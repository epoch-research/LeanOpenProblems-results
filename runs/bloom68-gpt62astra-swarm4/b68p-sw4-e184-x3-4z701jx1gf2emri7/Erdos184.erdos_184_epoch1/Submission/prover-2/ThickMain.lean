import Submission.CrossFlush
import Submission.BoundedPaths
import Submission.Frames

/-! # The thick-exterior bound for a covering list of cores -/

namespace E184.Thick

/-- Flush the thick exterior of a covering `CoreFamily`, using the bounded-end path solver. -/
theorem flush_core_family (v : Nodes) (e : Edges) (h b : ℕ) (cs : List Nodes)
    (hg : IsGraph v e) (F : CoreFamily v e h cs) (cover : carriers cs = v)
    (hb : 4096 ≤ b) (hlo : b ^ 1000 ≤ v.card) (hhi : v.card ≤ b ^ 1001)
    (hk : cs.length ≤ b ^ 3) (hh : b ^ 997 ≤ h) :
    Flush v e (inner e cs) (6 * v.card) (b ^ 984) (b ^ 1040) :=
  cross_flush (@E184.exists_bounded_paths) v e b h cs hg F.pairwise_disjoint F.sub F.two
    F.expansion cover hb hlo hhi hh hk

end E184.Thick
