import Submission.FirstExpansion
import Submission.LinkMoment

/-! # First diagonal estimate before the second dispersion -/

namespace Erdos1057.Dispersion.Rows
open Finset
noncomputable section

abbrev Tuple := Outer × Pair × ℤ

variable (V : Rows) (L : SplitLabel)

def contributing := (((V.columns L).filter fun u => u.1.1.1 = u.1.1.2) ×ˢ
    ((V.pairs L) ×ˢ V.M)).filter fun u => rowMatch u.2.2 u.1.2 u.1.1 u.2.1

lemma contributing_iff {u : Tuple} : u ∈ V.contributing L ↔
    (u.1 ∈ V.columns L ∧ u.1.1.1.1 = u.1.1.1.2) ∧ (u.2.1 ∈ V.pairs L ∧ u.2.2 ∈ V.M) ∧
      rowMatch u.2.2 u.1.2 u.1.1 u.2.1 := by
  simp only [contributing,mem_filter,mem_product,and_assoc]

lemma diagonal_eq : V.diagonal L = ∑ u ∈ V.contributing L,
    V.W u.2.2 * V.coeff L u.1 * V.val L u.2.1 := by
  unfold contributing
  rw [sum_filter]
  simp only [diagonal,cross,sum_product]

structure FirstRange (X : ℕ) : Prop where
  pos : ∀ u ∈ V.contributing L, 0 < u.2.2 ∧ 0 < u.1.1.1.1 ∧
    0 < u.1.2 ∧ 0 < u.1.1.2 ∧ 0 < u.2.1.1
  size : ∀ u ∈ V.contributing L, u.2.2 * u.1.1.1.1 ≤ X

variable {V L} {X : ℕ} (h : V.FirstRange L X)

include h in
lemma FirstRange.determine (u : Tuple) (hu : u ∈ V.contributing L) :
    u.2.1.2 = u.1.1.2 * u.2.1.1 := by
  obtain ⟨_,_,hq,_⟩ := h.pos _ hu
  obtain ⟨⟨_,he⟩,_,hd,hc⟩ := (V.contributing_iff L).mp hu
  rw [he] at hd
  exact mul_left_cancel₀ hq.ne' (add_right_cancel (hc.symm.trans hd))

def FirstRange.link : Link (V.contributing L) X {0} where
  m u := u.2.2
  n u := u.1.1.1.1
  q u := u.1.2
  r u := u.1.1.2
  x u := u.2.1.1
  t _ := 0
  pos := h.pos
  eq u hu := ((V.contributing_iff L).mp hu).2.2.1
  size := h.size
  extra _ _ := mem_singleton_self _
  unique := by
    rintro ⟨⟨⟨⟨d,c⟩,r⟩,q⟩,⟨x,y⟩,m⟩ hu ⟨⟨⟨⟨d',c'⟩,r'⟩,q'⟩,⟨x',y'⟩,m'⟩ hv
    have hu' := ((V.contributing_iff L).mp hu).1.2
    have hv' := ((V.contributing_iff L).mp hv).1.2
    have hy := h.determine _ hu
    have hy' := h.determine _ hv
    simp only at hu' hv' hy hy' ⊢
    intro hm hd hq hr hx _
    simp [hy,hy',← hu',← hv',hm,hd,hq,hr,hx]

include h in
theorem diagonal_bound {k : ℕ} {C : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ C)
    (hw : ∀ u ∈ V.contributing L, |V.W u.2.2 * V.coeff L u.1 * V.val L u.2.1| ≤
      C * (τ u.1.1.1.1.natAbs * τ u.1.1.2.natAbs * τ u.2.1.1.natAbs * τ u.2.1.2.natAbs)^k) :
    |V.diagonal L| ≤ C * pairCost X 1 (3+4*k) := by
  rw [diagonal_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let J := h.link
  rw [← one_mul C, ← Nat.cast_one (R := ℝ),← card_singleton (0:ℤ)]
  refine J.sum_bound hX hc _ fun i hi => (hw i hi).trans ?_
  have hy : τ i.2.1.2.natAbs ≤ height (J.idx i) := by
    refine (tau_dvd (mem_Ioc.mp (J.near _ hi).2.1).1 ?_).trans (height_snd _)
    rw [h.determine i hi]
    change _ ∣ (i.1.2 * (i.1.1.2 * i.2.1.1)).natAbs
    rw [Int.natAbs_mul i.1.2]
    exact dvd_mul_left ..
  have h0 : 0 ≤ height (J.idx i) := zero_le_one.trans (J.near _ hi).height_one
  rw [pow_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (by unfold τ; positivity)
  rw [pow_succ,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (mul_le_mul (J.n_le i hi) (J.r_le i hi) (tau_nonneg _) h0)
    (J.x_le i hi) (tau_nonneg _) (by positivity)) hy (tau_nonneg _) (by positivity)

end
end Erdos1057.Dispersion.Rows
