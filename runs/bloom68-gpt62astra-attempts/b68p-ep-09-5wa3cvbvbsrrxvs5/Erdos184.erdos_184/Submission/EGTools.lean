import Submission.ToolUnion
import Submission.ToolPurchase

/-! Generic tools for `EG.q`. `q_map` preserves cost under a vertex embedding;
`Model.ofGraph` preserves order, edge count and cost. `q_le_iff_pointPieces`
and `exists_pointPieces` use literal undirected edge finsets. For partial
purchases use `q_purchase` (pieces) or `q_purchase_blocks` (graphs). `q_add`
is subadditivity for edge-disjoint graphs on the same vertices; `q_sum` is
exact additivity on a disjoint sum of vertex types. -/
