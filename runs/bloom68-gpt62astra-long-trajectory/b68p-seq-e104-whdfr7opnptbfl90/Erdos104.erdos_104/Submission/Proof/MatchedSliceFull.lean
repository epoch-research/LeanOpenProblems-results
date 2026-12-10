import Submission.Proof.MatchedSliceReading

/-! A fallback chart that requires no compact presentation theorem. Use *both*
split slots of every labelled pin/site as seeds, and exactly the marked unit
bar quadratics as rows. This does not give a small number of seeds. -/
namespace Audit104.MatchedSlice.Full
noncomputable section
open MvPolynomial HeightCalibrate
open scoped ComplexConjugate
variable {I E : Type*} [Fintype I] [Fintype E]

abbrev size (I E : Type*) [Fintype I] [Fintype E] := Fintype.card ((I ⊕ E) × Bool)

def index (v : I ⊕ E) (minus : Bool) : Fin (size I E) := Fintype.equivFin _ (v,minus)

def seed (pos : I → ℂ) (center : E → ℂ) : Fin (size I E) → ℂ := fun j ↦
  let t := (Fintype.equivFin ((I ⊕ E) × Bool)).symm j
  let z := Sum.elim pos center t.1
  if t.2 then conj z else z

@[simp] theorem seed_index (pos : I → ℂ) (center : E → ℂ) (v : I ⊕ E) (m : Bool) :
    seed pos center (index v m) = if m then conj (Sum.elim pos center v) else Sum.elim pos center v := by
  simp only [seed,index,Equiv.symm_apply_apply]

def splitPt (v : I ⊕ E) : Split (size I E) ℚ := ⟨.poly (X (index v false)),.poly (X (index v true))⟩

theorem fits (pos : I → ℂ) (center : E → ℂ) (v : I ⊕ E) :
    Split.Fits (splitPt v) (seed pos center) (Sum.elim pos center v) := by
  constructor <;> simp [Fraction.regular,Fraction.atSeed,Fraction.value,splitPt,Fraction.poly]

abbrev Edge (edge : I → E → Prop) := {t : I × E // edge t.1 t.2}

def rows (edge : I → E → Prop) (t : Edge edge) : Row (size I E) ℚ :=
  Split.barRow (splitPt (.inl t.1.1)) (splitPt (.inr t.1.2))

theorem rows_eq (edge : I → E → Prop) (t : Edge edge) :
    rows edge t = (X (index (.inl t.1.1) false)-X (index (.inr t.1.2) false))*
      (X (index (.inl t.1.1) true)-X (index (.inr t.1.2) true))-1 := by
  simp [rows,Split.barRow,Fraction.diff,splitPt,Fraction.poly]

theorem degree (edge : I → E → Prop) (t : Edge edge) : (rows edge t).totalDegree ≤ 2 := by
  rw [rows_eq]
  apply (totalDegree_sub ..).trans; apply max_le _ (by simp)
  apply (totalDegree_mul ..).trans
  have h (i j : Fin (size I E)) : (X i - X j : Row (size I E) ℚ).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact add_le_add (h _ _) (h _ _)

theorem split_dist (z w : ℂ) : (z-w)*(conj z-conj w) = ((dist z w ^ 2 : ℝ) : ℂ) := by
  rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.dist_eq]

theorem solves {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop}
    (bars : ∀ i e, edge i e → dist (pos i) (center e) = 1) (t : Edge edge) :
    aeval (seed pos center) (rows edge t) = 0 := by
  rw [rows_eq]; simp only [map_sub,map_mul,aeval_X,map_one,seed_index,Bool.false_eq_true,if_false,if_true,
    Sum.elim_inl,Sum.elim_inr,split_dist,bars _ _ t.2,one_pow,Complex.ofReal_one,sub_self]

def chart (pos : I → ℂ) (center : E → ℂ) (edge : I → E → Prop) :
    Chart (seed pos center) (rows edge) pos center edge where
  pin i := splitPt (.inl i)
  site e := splitPt (.inr e)
  pin_fits i := fits pos center (.inl i)
  site_fits e := fits pos center (.inr e)
  bar_mem i e h := Chart.row_mem _ ⟨⟨(i,e),h⟩,rfl⟩

theorem exists_full {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop} (δ : Derivation ℚ ℂ ℂ)
    (bars : ∀ i e, edge i e → dist (pos i) (center e) = 1) :
    Nonempty (Model (seed pos center) δ (rows edge)) :=
  exists_model Cardinal.mk_le_aleph0 _ δ _ (solves bars) (degree edge)

end
end Audit104.MatchedSlice.Full
