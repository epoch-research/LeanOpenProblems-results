import FormalConjecturesUtil

/-! Nonempty packed simple paths, with visible endpoints. -/
namespace Erdos184
open SimpleGraph
structure PackedPath {V : Type*} (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath
  pos : 0 < walk.length
end Erdos184
