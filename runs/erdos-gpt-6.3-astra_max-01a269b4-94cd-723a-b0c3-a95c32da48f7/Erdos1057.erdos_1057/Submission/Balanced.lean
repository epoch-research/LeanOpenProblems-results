import Submission.LinkMoment
import Submission.SecondDiagonal
import Submission.Absorb

/-! # The improved balanced diagonal

When the split factor is one the key can retain the exact relation
between the two columns. Both products back in the original variables
are small. Use one copy of the link estimate for each of them.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

namespace Balanced
abbrev Cell := Key × Pair

def cols (s : Key) : Index := (s.1,1)

def row (u : Cell) : ℤ := (u.2.2-u.2.1)/u.1.2.1

def divisor (s : Key) : ℤ := (s.1.2-s.1.1)/s.2.1

structure Range (S : Finset Key) (Z : Finset Pair) (X : ℕ) (T : Finset ℤ) : Prop where
  split : ∀ s ∈ S, off (cols s) (divisor s) ∧ makeKey (cols s) (divisor s) = s
  keys : ∀ s ∈ S, 0 < s.1.1 ∧ 0 < s.1.2 ∧ 0 < divisor s ∧ s.2.1 ∈ T
  points : ∀ z ∈ Z, 0 < z.1 ∧ 0 < z.2
  size : ∀ u ∈ Region.diag S Z, row u * u.1.1.1 ≤ X ∧ row u * u.1.1.2 ≤ X

variable {S : Finset Key} {Z : Finset Pair} {X : ℕ} {T : Finset ℤ} (h : Range S Z X T)

namespace Range
include h

lemma column {s : Key} (hs : s ∈ S) :
    divisor s * s.2.1 = s.1.2 - s.1.1 ∧ s.2.2 = 1 % s.2.1 := by
  obtain ⟨ho,hk⟩ := h.split _ hs
  have hf : firstLag (cols s) (divisor s) = s.2.1 := congrArg (fun k : Key => k.2.1) hk
  have ha : 1 % firstLag (cols s) (divisor s) = s.2.2 := congrArg (fun k : Key => k.2.2) hk
  rw [← hf]
  exact ⟨Int.mul_ediv_cancel' ho.2,ha.symm⟩

lemma identity {u : Cell} (hu : u ∈ Region.diag S Z) :
    row u * u.1.1.1 = divisor u.1 * (1 * u.2.1) + 1 ∧
    row u * u.1.1.2 = divisor u.1 * (1 * u.2.2) + 1 := by
  obtain ⟨ht,hi⟩ := mem_filter.mp hu
  have hs := (mem_product.mp ht).1
  obtain ⟨ho,hk⟩ := h.split _ hs
  have hf : firstLag (cols u.1) (divisor u.1) = u.1.2.1 := congrArg (fun k : Key => k.2.1) hk
  have hx : u.1.2.1 ∣ u.2.2 - u.2.1 := by
    have ha := hi.2
    rw [(h.column hs).2] at ha
    have hdiv : u.1.2.1 ∣ (u.2.2 - u.2.1) - (u.2.2 - 1 % u.1.2.1 * u.2.1) := by
      refine ⟨-((1/u.1.2.1)*u.2.1),?_⟩
      linear_combination u.2.1 * Int.emod_add_mul_ediv 1 u.1.2.1
    exact (dvd_iff_dvd_of_dvd_sub hdiv).mpr ha
  rw [one_mul u.2.2]
  change rowMatch (row u) (divisor u.1) (cols u.1) u.2
  refine (rowMatch_iff (h.keys _ hs).2.2.1.ne' ho.1).mpr ⟨ho,by rw [hk]; exact hi,?_⟩
  rw [hf,row,Int.mul_ediv_cancel' hx]
  simp [cols]

lemma pos {u : Cell} (hu : u ∈ Region.diag S Z) : 0 < row u := by
  obtain ⟨hs,hz⟩ := mem_product.mp (mem_filter.mp hu).1
  obtain ⟨hd,_,hq,_⟩ := h.keys _ hs
  have hx := (h.points _ hz).1
  have : 0 < row u * u.1.1.1 := by rw [(h.identity hu).1]; positivity
  exact pos_of_mul_pos_left this hd.le

lemma uniq {u v : Cell} (hu : u ∈ Region.diag S Z) (hv : v ∈ Region.diag S Z)
    (hm : row u = row v) (hd : u.1.1 = v.1.1)
    (hq : divisor u.1 = divisor v.1) (hf : u.1.2.1 = v.1.2.1) : u = v := by
  have hs := (mem_product.mp (mem_filter.mp hu).1).1
  have hs' := (mem_product.mp (mem_filter.mp hv).1).1
  have he : u.1.2.2 = v.1.2.2 := by rw [(h.column hs).2,(h.column hs').2,hf]
  have ht := h.identity hu
  rw [hm,hd,hq] at ht
  have hx := h.identity hv
  simp only [one_mul] at ht hx
  have hq' := (h.keys _ hs').2.2.1.ne'
  exact Prod.ext (Prod.ext hd (Prod.ext hf he)) (Prod.ext
    (mul_left_cancel₀ hq' (add_right_cancel (ht.1.symm.trans hx.1)))
    (mul_left_cancel₀ hq' (add_right_cancel (ht.2.symm.trans hx.2))))

lemma col_unique {u v : Cell} (hu : u ∈ Region.diag S Z) (hv : v ∈ Region.diag S Z)
    (hq : divisor u.1 = divisor v.1) (hf : u.1.2.1 = v.1.2.1)
    (hn : u.1.1.1 = v.1.1.1 ∨ u.1.1.2 = v.1.1.2) : u.1.1 = v.1.1 := by
  have he := (h.column (mem_product.mp (mem_filter.mp hu).1).1).1
  have he' := (h.column (mem_product.mp (mem_filter.mp hv).1).1).1
  rw [hq,hf] at he
  exact Prod.ext (by omega) (by omega)

end Range

def Range.link (b : Bool) : Link (Region.diag S Z) X T where
  m := row
  n u := if b then u.1.1.1 else u.1.1.2
  q u := divisor u.1
  r _ := 1
  x u := if b then u.2.1 else u.2.2
  t u := u.1.2.1
  pos u hu := by
    obtain ⟨hs,hz⟩ := mem_product.mp (mem_filter.mp hu).1
    obtain ⟨hd,he,hq,_⟩ := h.keys _ hs
    obtain ⟨hx,hy⟩ := h.points _ hz
    exact ⟨h.pos hu,by split <;> assumption,hq,one_pos,by split <;> assumption⟩
  eq u hu := by split; exact (h.identity hu).1; exact (h.identity hu).2
  size u hu := by split; exact (h.size _ hu).1; exact (h.size _ hu).2
  extra _ hu := (h.keys _ (mem_product.mp (mem_filter.mp hu).1).1).2.2.2
  unique i hi j hj hm hn hq _ _ hf := h.uniq hi hj hm
    (h.col_unique hi hj hq hf (by cases b; exact .inr hn; exact .inl hn)) hq hf

include h in
theorem diagonal_bound {k : ℕ} {C : ℝ} (hX : 1 ≤ X) (g : Pair → ℝ)
    (hg : ∀ z ∈ Z, |g z| ≤ C * (τ z.1.natAbs * τ z.2.natAbs)^k) :
    squareDiagonal S Z g ≤ 2 * (T.card * C^2 * pairCost X 1 (3+k*4)) := by
  rw [diag_sum,two_mul]
  have hsum (b : Bool) : (∑ i ∈ Region.diag S Z, C^2 * (τ ((h.link b).x i).natAbs)^(k*4)) ≤
      T.card * C^2 * pairCost X 1 (3+k*4) := by
    refine (h.link b).sum_bound hX (sq_nonneg C) _ fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _)
      ((h.link b).x_le _ hi) _) (sq_nonneg _)
  refine le_trans ?_ (add_le_add (hsum true) (hsum false))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hz := (mem_product.mp (mem_filter.mp hi).1).2
  let a := τ i.2.1.natAbs ^ k
  let b := τ i.2.2.natAbs ^ k
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hg i.2 hz) _).trans ?_
  change (C * (_ * _)^k)^2 ≤ C^2 * (τ i.2.1.natAbs)^(k*4) + C^2 * (τ i.2.2.natAbs)^(k*4)
  rw [mul_pow _ _ k, mul_pow,pow_mul,pow_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (a*b)^2 ≤ a^4 + b^4
  nlinarith only [sq_nonneg (a^2-b^2),sq_nonneg (a*b)]

end Balanced
end
end Erdos1057.Dispersion
