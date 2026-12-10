import Submission.Lower.Extension

namespace Erdos571.Lower

@[simp] theorem Pattern.extension_src {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool)
    (k:ℕ) (hk : 0 < k) (e : EEdge a b k) :
    (P.extension col k hk).src (extEidx a b k e) =
    Sum.map (extRidx r) (extAidx a b k) (extSrc P col k e) := by
  simp [Pattern.extension, Pattern.reindex]

@[simp] theorem Pattern.extension_dst {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool)
    (k:ℕ) (hk : 0 < k) (e : EEdge a b k) :
    (P.extension col k hk).dst (extEidx a b k e) =
    Sum.map (extRidx r) (extAidx a b k) (extDst P col k e) := by
  simp [Pattern.extension, Pattern.reindex]

end Erdos571.Lower
