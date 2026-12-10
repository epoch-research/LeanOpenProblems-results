import Submission.Proof.Work.WittFinishPrecharge5
import Submission.Proof.Work.WittCover5
import Submission.Proof.Work.WittWitness14

/-! # The witness-cut bill on original bare Witt inputs

On a complete product, every crossed pair is itself a member of the product. Thus the
canonical compressed rectangle bill prices exactly the rectangle requested by the witness
engine, at the original radius. Only the nonsingular cover and native-high bill remain.
-/
namespace Erdos1083.WittFinish5
open PolarClaims5 PolarForest32 FoldedForest

variable {a b : ℕ} {ε : ℝ}

/-- Price the complete product, not just its diagonal or the pairs assigned to a witness. -/
theorem rectangle14 (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 ≤ ε) :
    WittWitness14.Rectangle (Fam a b) ε 2 := by
  intro i Xc Yc _ _ hflags
  apply WittCover5.term_bill ha hb hε i (Xc ×ˢ Yc) hflags
  intro p hp q hq
  have hpq : (p.1, q.2) ∈ Xc ×ˢ Yc := Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hp).1, (Finset.mem_product.mp hq).2⟩
  exact (mem_flags.mp (hflags hpq)).2.2

/-- The only witness-engine exit still to be priced is the native proper-endpoint mask. -/
theorem matrix_affordable14 (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 < ε) (bill : DirtyBill (Fam a b) ε)
    (high : Affordable (Fam a b) ε (WittFrame5.NativeHigh (Fam a b))) :
    Affordable (Fam a b) ε (WittFrame5.MatrixMask (Fam a b)) :=
  WittWitness14.affordable (F := Fam a b) ha hb hε bill zero_le_two (rectangle14 ha hb hε.le) high

/-- The `.witt` callback with the singular precharge and the matrix bill discharged. -/
theorem bareStep14
    (nonsingular : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → NonsingularRoots a b)
    (high : ∀ {a b : ℕ} {ε : ℝ}, 2 ≤ a → a ≤ b → 0 < ε → DirtyBill (Fam a b) ε →
      Affordable (Fam a b) ε (WittFrame5.NativeHigh (Fam a b))) :
    PolarJoint19.BareStep .witt :=
  bareStep24 nonsingular fun ha hab hε bill ↦
    matrix_affordable14 (by omega) (by omega) hε bill (high ha hab hε bill)

end Erdos1083.WittFinish5
