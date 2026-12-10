import Submission.PhaseStockDigits
import Submission.PhaseStockMoves

/-! The full-K8 phase stock: the finite image of every valid board at its active
label. For each occurrence we use the neighbors of any one representing board. -/

namespace Erdos97.Counter

open PhaseStock in
noncomputable def makeStock (s : Seed) : Stock s where
  pts := points s
  nonempty := ⟨occ s (.inl 0) initial, occ_mem initial_valid⟩
  digits := by
    intro p hp
    obtain ⟨l, a, _, rfl⟩ := exists_valid hp
    exact occ_hasDigits s l a
  four := by
    intro p hp
    obtain ⟨l, a, h, rfl⟩ := exists_valid hp
    exact valid_four s h

end Erdos97.Counter
