import FormalConjecturesUtil

/-! A binary switch with a modular checksum. -/
namespace Erdos1Switch

/-- The checksum of the selected positions. -/
def value {ι : Type} (w : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, w i

/-- A move advances the checksum by `q` modulo the size of the Boolean cube.
When the advance is an ordinary addition, it increases the cardinality by one. -/
structure Code (ι : Type) [Fintype ι] where
  q : ℕ
  w : ι → ℕ
  odd : Odd q
  small : q < 2 ^ Fintype.card ι
  move : ∀ S : Finset ι, ∃ T : Finset ι,
    (value w T = value w S + q ∧ T.card = S.card + 1) ∨
    value w T + 2 ^ Fintype.card ι = value w S + q

end Erdos1Switch
