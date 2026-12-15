import Submission.Rectangles

/-!
# Fourier degree on a cube of dilations

For the box elimination step it is important that the coefficients in the change
of basis are just signs (up to one common denominator).
-/
namespace Erdos431.Cube
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

abbrev Vertex (ι : Type) := ι → Bool

def bit (i : ι) (x : Vertex ι) : K := if x i then -1 else 1

def walsh (t : Finset ι) (x : Vertex ι) : K := ∏ i ∈ t, bit i x

def coeff (f : Vertex ι → K) (t : Finset ι) := ∑ x, walsh t x * f x

def Low (d : ℕ) (f : Vertex ι → K) : Prop :=
  ∀ t : Finset ι, d < #t → coeff f t = 0

variable {x y : Vertex ι} {s t : Finset ι} {d : ℕ}

theorem walsh_sign (t : Finset ι) (x : Vertex ι) :
    (walsh t x : K) = 1 ∨ (walsh t x : K) = -1 := by
  unfold walsh
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    rcases ih with h|h <;> rw [h] <;> unfold bit <;> split <;> simp


private theorem ortho (x y : Vertex ι) :
    (∑ t : Finset ι, (walsh t x : K) * walsh t y) =
      if y = x then 2 ^ Fintype.card ι else 0 := by
  classical
  have h : (∑ t : Finset ι, (walsh t x : K) * walsh t y) =
      ∏ i, ((bit i x : K) * bit i y + 1) := by
    rw [Finset.prod_add_one]
    simp [walsh,prod_mul_distrib]
  rw [h]
  by_cases he : y = x
  · subst y
    rw [if_pos rfl]
    have hb (i : ι) : (bit i x : K) * bit i x + 1 = 2 := by
      unfold bit; split <;> norm_num
    simp [hb]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (by cases h1 : x i <;> cases h2 : y i <;>
      simp_all [bit])

theorem reconstruct (f : Vertex ι → K) (x : Vertex ι) :
    ∑ t : Finset ι, walsh t x * coeff f t = 2 ^ Fintype.card ι * f x := by
  classical
  simp only [coeff, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, ortho]

theorem Low.expand {f : Vertex ι → K} (hf : Low d f) (x : Vertex ι) :
    2 ^ Fintype.card ι * f x =
      ∑ t : Finset ι, if #t ≤ d then walsh t x * coeff f t else 0 := by
  rw [← reconstruct]
  exact sum_congr rfl fun t _ ↦ by
    split
    · rfl
    · rename_i h; rw [hf t (lt_of_not_ge h),mul_zero]

private def flip (i : ι) (x : Vertex ι) := Function.update x i (!x i)

private theorem walsh_flip (s : Finset ι) (x : Vertex ι) (i : ι) :
    (walsh s (flip i x) : K) = if i ∈ s then -walsh s x else walsh s x := by
  have hn (t : Finset ι) (h : i ∉ t) :
      (walsh t (flip i x) : K) = walsh t x := by
    exact prod_congr rfl fun j hj ↦ by
      have hji : j ≠ i := by rintro rfl; exact h hj
      simp [bit,flip,hji]
  by_cases h : i ∈ s
  · rw [if_pos h]
    have hb : (bit i (flip i x) : K) = -bit i x := by
      cases hi : x i <;> simp [bit,flip,hi]
    unfold walsh at hn ⊢
    rw [← mul_prod_erase _ _ h, ← mul_prod_erase s (fun j ↦ bit j x) h, hb,
      neg_mul, hn (s.erase i) (notMem_erase _ _)]
  · rw [if_neg h]; exact hn s h

variable [NeZero (2:K)]

private theorem cancel (s : Finset ι) (i : ι) (hi : i ∈ s) (f : Vertex ι → K)
    (hf : ∀ x, f (flip i x) = f x) : coeff f s = 0 := by
  let e : Equiv.Perm (Vertex ι) :=
    Function.Involutive.toPerm (flip i) (by intro x; simp [flip])
  have h : coeff f s = -coeff f s := by
    unfold coeff
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change (walsh s (flip i x) : K) * f (flip i x) = _
    rw [hf,walsh_flip,if_pos hi, neg_mul]
  exact (mul_eq_zero.mp (show (2:K) * coeff f s = 0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left (NeZero.ne _)

theorem low_const (d : ℕ) (a : K) : Low d (fun _ : Vertex ι ↦ a) := by
  intro s hs
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hs)
  exact cancel s i hi _ fun _ ↦ rfl

theorem horizontal (h : #t + 1 < #s) (z y : K) (p₀ : K) (p : ι → K) :
    ∑ x : Vertex ι, walsh s x * walsh t x *
      (z + (p₀ + ∑ i, if x i then p i else 0) * y) = 0 := by
  have hz : ∀ (T : Finset ι) (a : Vertex ι → K), #T ≤ #t + 1 →
      (∀ i, i ∉ T → ∀ x, a (flip i x) = a x) → coeff a s = 0 := by
    intro T a hT ha
    obtain ⟨i,hi,h'⟩ := not_subset.mp (show ¬ s ⊆ T from
      fun sub ↦ (hT.trans_lt h).not_ge (card_le_card sub))
    exact cancel s i hi _ (ha i h')
  simp only [add_mul, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Vertex ι))) (t := (univ : Finset ι))]
  have c (b : K) : ∑ x : Vertex ι, walsh s x * (walsh t x * b) = 0 :=
    hz t _ (Nat.le_succ _) (by intro i hi x; rw [walsh_flip,if_neg hi])
  rw [c,c]
  simp only [zero_add]
  apply sum_eq_zero
  intro i _
  apply hz (insert i t) _ (card_insert_le _ _)
  intro j hj x
  simp only [mem_insert,not_or] at hj
  rw [walsh_flip,if_neg hj.2]
  simp [flip,Ne.symm hj.1]

end
end Erdos431.Cube
