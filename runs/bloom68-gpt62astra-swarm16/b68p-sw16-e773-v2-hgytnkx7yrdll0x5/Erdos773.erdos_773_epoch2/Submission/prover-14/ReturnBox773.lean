import Mathlib

/-!
# Simultaneous integer return times

A point covered by many translates of the product of the `R i` gives many return
times: subtract its *least* translation parameter from each parameter above that
point. The count is cross-multiplied throughout, so no integer division or rounding
is needed. `simultaneous_card_of_cover` allows any finite cover of the translates;
`simultaneous_card` and `simultaneous` specialize it to a symmetric integer box.
-/

namespace Erdos773.ReturnBox

open Finset

/-- If the `T` translates of the product all lie in `X`, there are simultaneous
returns with density at least `(∏ i, (R i).card) / X.card` (cross-multiplied).
No nonemptiness, box, or density assumption is needed. -/
theorem simultaneous_card_of_cover (k T : ℕ) (c : Fin k → ℤ) (R : Fin k → Finset ℤ)
    (X : Finset (Fin k → ℤ))
    (hX : ∀ b : ℕ, b < T → ∀ r : Fin k → ℤ, (∀ i, r i ∈ R i) →
      (fun i ↦ r i + (b : ℤ) * c i) ∈ X) :
    ∃ B : Finset ℤ, B ⊆ Icc 0 ((T : ℤ) - 1) ∧
      T * (∏ i, (R i).card) ≤ X.card * B.card ∧
      ∀ t ∈ B, ∀ i, ∃ r ∈ R i, ∃ s ∈ R i, r - s = t * c i := by
  classical
  let S := range T ×ˢ Fintype.piFinset R
  let f (p : ℕ × (Fin k → ℤ)) (i : Fin k) := p.2 i + (p.1 : ℤ) * c i
  let F (x : Fin k → ℤ) := S.filter (fun p ↦ f p = x)
  have hS : S.card = T * ∏ i, (R i).card := by simp [S]
  by_cases h0 : S = ∅
  · refine ⟨∅, empty_subset _, ?_, by simp⟩
    simp only [← hS, h0, card_empty, mul_zero, le_refl]
  have him : S.image f ⊆ X := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hb, hr⟩ := mem_product.mp hp
    exact hX p.1 (mem_range.mp hb) p.2 (Fintype.mem_piFinset.mp hr)
  have hne : S.Nonempty := nonempty_iff_ne_empty.mpr h0
  obtain ⟨x, hx, hmax⟩ := (S.image f).exists_max_image (fun y ↦ (F y).card) (hne.image f)
  have hcount : T * (∏ i, (R i).card) ≤ X.card * (F x).card := calc
    T * (∏ i, (R i).card) = S.card := hS.symm
    _ = ∑ y ∈ S.image f, (F y).card := card_eq_sum_card_image f S
    _ ≤ (S.image f).card * (F x).card := (S.image f).sum_le_card_nsmul _ _ hmax
    _ ≤ X.card * (F x).card := Nat.mul_le_mul_right _ (card_le_card him)
  have hF : (F x).Nonempty := fiber_nonempty_iff_mem_image.mpr hx
  obtain ⟨p₀, hp₀, hmin⟩ := (F x).exists_min_image Prod.fst hF
  let gap (p : ℕ × (Fin k → ℤ)) := (p.1 : ℤ) - p₀.1
  have hmem {p : ℕ × (Fin k → ℤ)} (hp : p ∈ F x) :
      p.1 < T ∧ (∀ i, p.2 i ∈ R i) ∧ f p = x := by
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    obtain ⟨hb, hr⟩ := mem_product.mp hs
    exact ⟨mem_range.mp hb, Fintype.mem_piFinset.mp hr, he⟩
  -- In one fiber, the time determines the entire product point.
  have hgap : ((F x).image gap).card = (F x).card := by
    apply card_image_of_injOn
    intro p hp q hq he
    change (p.1 : ℤ) - p₀.1 = (q.1 : ℤ) - p₀.1 at he
    have hb : p.1 = q.1 := by omega
    apply Prod.ext hb
    funext i
    have heq := congrFun ((hmem hp).2.2.trans (hmem hq).2.2.symm) i
    change p.2 i + (p.1 : ℤ) * c i = q.2 i + (q.1 : ℤ) * c i at heq
    rw [hb] at heq
    exact add_right_cancel heq
  refine ⟨(F x).image gap, ?_, hgap.symm ▸ hcount, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have hb := (hmem hp).1
    have hm : p₀.1 ≤ p.1 := hmin p hp
    apply mem_Icc.mpr
    dsimp only [gap]
    omega
  · intro t ht i
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    refine ⟨p₀.2 i, (hmem hp₀).2.1 i, p.2 i, (hmem hp).2.1 i, ?_⟩
    have heq := congrFun ((hmem hp₀).2.2.trans (hmem hp).2.2.symm) i
    change p₀.2 i + (p₀.1 : ℤ) * c i = p.2 i + (p.1 : ℤ) * c i at heq
    dsimp only [gap]
    rw [sub_mul]
    linarith only [heq]

/-- Exact product-cardinality form for a box of radius `(C + 1) * D`.
It also applies when `T = 0`, `D = 0` or a coordinate set is empty. -/
theorem simultaneous_card (k T D Q C : ℕ) (c : Fin k → ℤ) (R : Fin k → Finset ℤ)
    (hc : ∀ i, |c i| ≤ (Q : ℤ))
    (hR : ∀ i, R i ⊆ Icc (-((C : ℤ) * D)) ((C : ℤ) * D)) (hTQ : T * Q ≤ D) :
    ∃ B : Finset ℤ, B ⊆ Icc 0 ((T : ℤ) - 1) ∧
      T * (∏ i, (R i).card) ≤ (2 * (C + 1) * D + 1) ^ k * B.card ∧
      ∀ t ∈ B, ∀ i, ∃ r ∈ R i, ∃ s ∈ R i, r - s = t * c i := by
  classical
  let W := (C + 1) * D
  let U := Icc (-(W : ℤ)) (W : ℤ)
  have hU : U.card = 2 * W + 1 := by
    rw [Int.card_Icc]
    omega
  let X := Fintype.piFinset (fun _ : Fin k ↦ U)
  have hXC : X.card = (2 * (C + 1) * D + 1) ^ k := by
    rw [Fintype.card_piFinset_const, hU, mul_assoc 2 (C + 1) D]
  have hX (b : ℕ) (hb : b < T) (r : Fin k → ℤ) (hr : ∀ i, r i ∈ R i) :
      (fun i ↦ r i + (b : ℤ) * c i) ∈ X := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hbc : |(b : ℤ) * c i| ≤ (D : ℤ) := calc
      |(b : ℤ) * c i| = (b : ℤ) * |c i| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
      _ ≤ (b : ℤ) * Q := mul_le_mul_of_nonneg_left (hc i) (Int.natCast_nonneg b)
      _ ≤ (D : ℤ) := by exact_mod_cast (Nat.mul_le_mul_right Q hb.le).trans hTQ
    apply mem_Icc.mpr
    apply abs_le.mp
    calc
      |r i + (b : ℤ) * c i| ≤ |r i| + |(b : ℤ) * c i| := abs_add_le _ _
      _ ≤ (C : ℤ) * D + D := add_le_add (abs_le.mpr (mem_Icc.mp (hR i (hr i)))) hbc
      _ = (W : ℤ) := by simp [W, add_mul]
  obtain ⟨B, hB, hcount, hret⟩ := simultaneous_card_of_cover k T c R X hX
  exact ⟨B, hB, hXC ▸ hcount, hret⟩

/-- Simultaneous nonnegative return times for `k` dense sets of integers. -/
theorem simultaneous (k T D Q C K : ℕ) (c : Fin k → ℤ) (R : Fin k → Finset ℤ)
    (hc : ∀ i, |c i| ≤ (Q : ℤ))
    (hR : ∀ i, R i ⊆ Icc (-((C : ℤ) * D)) ((C : ℤ) * D))
    (hcard : ∀ i, D ≤ K * (R i).card) (hTQ : T * Q ≤ D)
    (hD : 0 < D) (hK : 0 < K) (hT : 0 < T) :
    ∃ B : Finset ℤ, B ⊆ Icc 0 ((T : ℤ) - 1) ∧
      T ≤ ((2 * C + 3) * K) ^ k * B.card ∧
      ∀ t ∈ B, ∀ i, ∃ r ∈ R i, ∃ s ∈ R i, r - s = t * c i := by
  obtain ⟨B, hB, hcount, hret⟩ := simultaneous_card k T D Q C c R hc hR hTQ
  refine ⟨B, hB, ?_, hret⟩
  have hprod : D ^ k ≤ K ^ k * ∏ i, (R i).card := by
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod' (s := univ) (f := fun _ : Fin k ↦ D) (g := fun i ↦ K * (R i).card)
        (fun i _ ↦ hcard i))
  have hside : 2 * (C + 1) * D + 1 ≤ (2 * C + 3) * D := by nlinarith only [hD]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hD k)
  calc
    T * D ^ k ≤ T * (K ^ k * ∏ i, (R i).card) := mul_le_mul_of_nonneg_left hprod hT.le
    _ = K ^ k * (T * ∏ i, (R i).card) := by ac_rfl
    _ ≤ K ^ k * ((2 * (C + 1) * D + 1) ^ k * B.card) :=
      mul_le_mul_of_nonneg_left hcount (pow_pos hK k).le
    _ ≤ K ^ k * (((2 * C + 3) * D) ^ k * B.card) := by gcongr
    _ = (((2 * C + 3) * K) ^ k * B.card) * D ^ k := by rw [mul_pow, mul_pow]; ring

end Erdos773.ReturnBox
