import FormalConjecturesUtil

namespace Erdos595.Sizes
universe u

/-- A directed length-one increasing interval in the ordered alphabet. -/
@[ext] structure Tag (I : Type u) [LT I] where
  src : I
  tgt : I
  lt : src < tgt

end Erdos595.Sizes
