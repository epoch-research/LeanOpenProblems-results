import Submission.E773.Base

/-! # Slot symmetries of the starred chart

Two exact reindexings of coordinates act transitively on the four input slots.
Neither reflection changes a wave, so no parity, sign, support, conjugacy or
positivity hypothesis is needed.
-/
noncomputable section
namespace E773.SlotSym
open Finset

lemma clean_flip {a b c d : ℤ} : Clean a b c d ↔ Clean b a d c := by grind [Clean]
lemma clean_swap {a b c d : ℤ} : Clean a b c d ↔ Clean c d a b := by grind [Clean]

lemma term_flip (a b c d : ℤ) (f g h k : Wave) :
    starTerm a b c d f g h k = starTerm b a d c g f k h := by
  by_cases hd : Clean a b c d
  · simp only [starTerm,if_pos hd,if_pos (clean_flip.mp hd)]; ring
  · have hd' : ¬Clean b a d c := fun h => hd (clean_flip.mpr h)
    simp [starTerm,hd,hd']

lemma term_swap (a b c d : ℤ) (f g h k : Wave) :
    starTerm a b c d f g h k = starTerm c d a b h k f g := by
  by_cases hd : Clean a b c d
  · simp only [starTerm,if_pos hd,if_pos (clean_swap.mp hd)]; ring
  · have hd' : ¬Clean c d a b := fun h => hd (clean_swap.mpr h)
    simp [starTerm,hd,hd']

private lemma sum_neg (K : ℕ) (F : ℤ→ℂ) :
    (∑ y∈intBox K, F (-y)) = ∑ y∈intBox K, F y := by
  have h (y : ℤ) (hy : y ∈ intBox K) : -y ∈ intBox K := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hy; apply mem_Icc.mpr; omega
  exact sum_bij' (fun y _ => -y) (fun y _ => -y) h h (fun y _ => neg_neg y)
    (fun y _ => neg_neg y) (by simp)

theorem axis_flip (Y m n : ℕ) (f g h k : Wave) : axis Y m n f g h k = axis Y m n g f k h := by
  unfold axis
  congr 1; apply sum_congr rfl; intro x _
  conv_rhs => unfold paramBox; rw [← sum_neg (2*longU Y)]
  apply sum_congr rfl; intro y _
  simpa only [L1,L2,L3,L4,Int.mul_neg,sub_neg_eq_add,←sub_eq_add_neg] using
    term_flip (L1 m n x y) (L2 m n x y) (L3 m n x y) (L4 m n x y) f g h k

theorem axis_swap (Y m n : ℕ) (f g h k : Wave) : axis Y m n f g h k = axis Y n m h k f g := by
  unfold axis
  congr 1; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  exact term_swap ..

/-- Exchange slots `(1,2)(3,4)` by reflecting `y`. -/
theorem flip (Y : ℕ) (f g h k : Wave) : tradeForm Y f g h k = tradeForm Y g f k h := by
  unfold tradeForm
  congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => axis_flip ..

/-- Exchange slots `(1,3)(2,4)` by transposing the ordered prime axes. -/
theorem swap (Y : ℕ) (f g h k : Wave) : tradeForm Y f g h k = tradeForm Y h k f g := by
  unfold tradeForm; congr 1
  have H : ∀ (F : ℕ→ℕ→ℂ), (∑ m∈palette Y, ∑ n∈(palette Y).erase m, F m n) =
      ∑ m∈palette Y, ∑ n∈palette Y, if n≠m then F m n else 0 := by
    intro F; apply sum_congr rfl; intro m _
    rw [←sum_filter]; congr; ext x; simp [and_comm]
  rw [H,H,sum_comm]; apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m _
  by_cases hmn : n=m
  · simp [hmn]
  · simp [hmn,Ne.symm hmn,axis_swap Y m n f g h k]

/-- Exchange slots `(1,4)(2,3)`. -/
theorem reverse (Y : ℕ) (f g h k : Wave) : tradeForm Y f g h k = tradeForm Y k h g f := by
  rw [swap Y f g h k,flip Y h k f g]

end E773.SlotSym
#print axioms E773.SlotSym.flip
#print axioms E773.SlotSym.swap
#print axioms E773.SlotSym.reverse
