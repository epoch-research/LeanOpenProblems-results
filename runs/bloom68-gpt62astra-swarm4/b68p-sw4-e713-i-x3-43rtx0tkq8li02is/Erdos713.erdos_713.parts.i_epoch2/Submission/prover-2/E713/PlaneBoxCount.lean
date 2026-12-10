import Submission.E713.PlaneBoxEvents

/-! A finite counting bound for `Axis.TrueBox`, valid for an arbitrary set of directions.
Test one distinguished corner and its opposite diagonal; four orientations of this
test cover all failures. -/

open Finset
open scoped Classical
namespace E713.Pencil
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

namespace PlaneBoxDetail
variable {R C : Type*}

def swapRows (z : Rect R C) : Rect R C := (z.2.1,z.1,z.2.2.1,z.2.2.2)
def swapCols (z : Rect R C) : Rect R C := (z.1,z.2.1,z.2.2.2,z.2.2.1)

theorem swapRows_inj : Function.Injective (swapRows : Rect R C → Rect R C) :=
  (show Function.LeftInverse swapRows (swapRows : Rect R C → Rect R C) from fun _ => rfl).injective

theorem swapCols_inj : Function.Injective (swapCols : Rect R C → Rect R C) :=
  (show Function.LeftInverse swapCols (swapCols : Rect R C → Rect R C) from fun _ => rfl).injective

variable (A : Axis G) (I : Finset V)

/-- All tests at the upper-left corner, with its row and column distinguished. -/
def Defect (z : A.Box) : Prop :=
  z.1 = z.2.1 ∨ z.2.2.1 = z.2.2.2 ∨ G.Adj A.l z.1.val ∨ G.Adj A.l z.2.2.1.val ∨
    BadCell A (z.1,z.2.2.1) ∨ MissDiag A I z ∨ ∃ p, ForkAt A z p

theorem not_defect {z : A.Box} (h : ¬ Defect A I z) :
    z.1 ≠ z.2.1 ∧ z.2.2.1 ≠ z.2.2.2 ∧ ¬ G.Adj A.l z.1.val ∧ ¬ G.Adj A.l z.2.2.1.val ∧
    (∃ p, A.cell z.1 z.2.2.1 = some p ∧ A.CornerOK p) ∧ ¬ MissDiag A I z ∧ ¬ ∃ p, ForkAt A z p := by
  simpa only [Defect, BadCell, not_or, not_not] using h

/-- The orientations are ordered `a,b,e,d` as in `TrueBox`. At `e` and `d`
the same-row and same-column neighbors occur in reverse order in the stated test. -/
theorem trueBox_of_four (z : A.Box) (h₀ : ¬ Defect A I z) (h₁ : ¬ Defect A I (swapCols z))
    (h₂ : ¬ Defect A I (swapRows z)) (h₃ : ¬ Defect A I (swapRows (swapCols z))) : A.TrueBox I z := by
  rcases z with ⟨r,s,c,t⟩
  obtain ⟨hrs,hct,hr,hc,⟨a,ha,oka⟩,ad,fa⟩ := not_defect A I h₀
  obtain ⟨_,_,_,ht,⟨b,hb,okb⟩,be,fb⟩ := not_defect A I h₁
  obtain ⟨_,_,hs,_,⟨e,he,oke⟩,_,fe⟩ := not_defect A I h₂
  obtain ⟨_,_,_,_,⟨d,hd,okd⟩,_,fd⟩ := not_defect A I h₃
  refine ⟨hrs,hct,hr,hs,hc,ht,a,b,e,d,ha,hb,he,hd,oka,okb,oke,okd,?_,?_,?_,?_,?_,?_⟩
  · exact Classical.byContradiction fun h => ad ⟨a,d,ha,hd,h⟩
  · exact Classical.byContradiction fun h => be ⟨b,e,hb,he,h⟩
  · exact fun ⟨hab,hae⟩ => fa ⟨a,ha,b,e,hb,he,hab,hae⟩
  · exact fun ⟨hba,hbd⟩ => fb ⟨b,hb,a,d,ha,hd,hba,hbd⟩
  · exact fun ⟨hea,hed⟩ => fe ⟨e,he,d,a,hd,ha,hed,hea⟩
  · exact fun ⟨hdb,hde⟩ => fd ⟨d,hd,e,b,he,hb,hde,hdb⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Count the single distinguished orientation. A row in the infinity-line neighborhood
is forced as a common neighbor of `l` and `h`, and similarly for a column. -/
theorem count_defect (hG : Linear G) (D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    count (Defect A I) ≤ 6*(D+1)^3 + Fintype.card V + A.holeCells*D^2 + A.badD I := by
  have hr : Fintype.card A.Row ≤ D := (card_pencil_le_degree G A.h A.l).trans (hD _)
  have hc : Fintype.card A.Col ≤ D := (card_pencil_le_degree G A.v A.l).trans (hD _)
  have eqR := count_force_row (fun x y : A.Row => x = y) (fun h h' => h.trans h'.symm) hr hc
  have eqC := count_force_col (fun x y : A.Col => x = y) (fun h h' => h.trans h'.symm) hr hc
  have lineR := count_force_row (fun x (_ : A.Row) => G.Adj A.l x.val)
    (fun {x y _} h h' => Subtype.ext (hG A.lh.ne h x.property.1 h' y.property.1)) hr hc
  have lineC := count_force_col (fun x (_ : A.Col) => G.Adj A.l x.val)
    (fun {x y _} h h' => Subtype.ext (hG A.lv.ne h x.property.1 h' y.property.1)) hr hc
  have hcell := (count_at_cell (BadCell A) hr hc).trans (Nat.mul_le_mul_right _ (count_badCell A hG D hD))
  have h := count_or_le eqR (count_or_le eqC (count_or_le lineR (count_or_le lineC
    (count_or_le hcell (count_or_le (count_missDiag A hG I) (count_fork A hG))))))
  exact h.trans (by ring_nf; omega)

end PlaneBoxDetail

open PlaneBoxDetail
variable [Fintype V] [DecidableRel G.Adj]

/-- Finite bound for ordered pencil rectangles. No hypothesis on the direction set
`I`, the existence of any cell, or the absence of `Broken` configurations is needed. -/
theorem trueCount_bound (A : Axis G) (hG : Linear G) (I : Finset V) (D : ℕ)
    (hD : ∀ x, G.degree x ≤ D) :
    Fintype.card A.Row ^ 2 * Fintype.card A.Col ^ 2 ≤
      A.trueCount I + 32 * ((D+1)^3 + Fintype.card V + A.holeCells * D^2 + A.badD I) := by
  let B := Defect A I
  have cover (z : A.Box) : A.TrueBox I z ∨ B z ∨ B (swapCols z) ∨ B (swapRows z) ∨ B (swapRows (swapCols z)) := by
    by_cases h₀ : B z
    · exact Or.inr (Or.inl h₀)
    by_cases h₁ : B (swapCols z)
    · exact Or.inr (Or.inr (Or.inl h₁))
    by_cases h₂ : B (swapRows z)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h₂)))
    by_cases h₃ : B (swapRows (swapCols z))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h₃)))
    exact Or.inl (trueBox_of_four A I z h₀ h₁ h₂ h₃)
  have whole := count_mono (P := fun _ : A.Box => True) (fun z _ => cover z)
  have hc : count (fun _ : A.Box => True) = Fintype.card A.Row ^ 2 * Fintype.card A.Col ^ 2 := by
    simp only [count, filter_true, card_univ, Fintype.card_prod, pow_two, Nat.mul_assoc]
  have hb := count_defect A I hG D hD
  have bC := (count_precomp B swapCols swapCols_inj).trans hb
  have bR := (count_precomp B swapRows swapRows_inj).trans hb
  have bRC := (count_precomp B (swapRows ∘ swapCols) (swapRows_inj.comp swapCols_inj)).trans hb
  have ht : count (A.TrueBox I) = A.trueCount I := count_eq_filter _
  have h := whole.trans (count_or_le ht.le (count_or_le hb (count_or_le bC (count_or_le bR bRC))))
  rw [hc] at h
  omega

/-- The same finite bound stated with a maximum degree hypothesis. -/
theorem trueCount_bound_of_maxDegree (A : Axis G) (hG : Linear G) (I : Finset V) (D : ℕ)
    (hD : G.maxDegree ≤ D) :
    Fintype.card A.Row ^ 2 * Fintype.card A.Col ^ 2 ≤
      A.trueCount I + 32 * ((D+1)^3 + Fintype.card V + A.holeCells * D^2 + A.badD I) :=
  trueCount_bound A hG I D (fun x => (G.degree_le_maxDegree x).trans hD)

end
end E713.Pencil
