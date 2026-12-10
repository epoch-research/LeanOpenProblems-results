import Submission.Erdos713.BoolNetCommon

/-! Rectangular partial Latin data before padding to a square array. -/
namespace Erdos713.BoolNet
structure RectLatin (R C T : Type*) where
  val : R → C → T
  filled : R → C → Prop
  row_inj : ∀ {i j k}, filled i j → filled i k → val i j = val i k → j = k
  col_inj : ∀ {i j k}, filled i j → filled k j → val i j = val k j → i = k
  swap : ∀ {i i' j j'}, filled i j → filled i' j' → filled i j' → filled i' j →
    val i j = val i' j' → val i j' = val i' j
end Erdos713.BoolNet
