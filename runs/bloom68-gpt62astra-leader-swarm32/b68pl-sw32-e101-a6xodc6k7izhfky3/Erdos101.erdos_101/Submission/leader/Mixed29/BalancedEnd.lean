import Submission.Mixed29.Upper
import Submission.NoBalanced25

/-! Identify the packet exclusion used by the mixed bound with its finite-picture provider. -/
namespace Erdos101.Mixed29

/-- The two finite-threshold propositions are definitionally equal. -/
theorem noBalanced_of_packets (h : PacketFamily.AntiBalanced) : Mixed29.NoBalanced := h

/-- Supply the balanced branch directly from genuine finite-picture sparsity. -/
theorem noBalanced_of_sparse (h : FinitePictures25.Sparse) : Mixed29.NoBalanced := h.antiBalanced

end Erdos101.Mixed29

#print axioms Erdos101.Mixed29.noBalanced_of_packets
#print axioms Erdos101.Mixed29.noBalanced_of_sparse
