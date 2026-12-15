import Submission.Critical

/-!
# Finite prime rectangles forced by a decomposition

Use fourth powers to keep the interval lengths and the two sieve cutoffs integral.
-/

namespace Erdos431
open Finset Filter Real

/-- A finite obstruction at scale `r`. In particular no integer strictly between `1`
and `4*r^2` can divide a sum. -/
structure PrimeRectangle (r : ℕ) (U V : Finset ℕ) : Prop where
  left : ∀ u ∈ U, 2*r^2 < u ∧ u ≤ r^4
  right : ∀ v ∈ V, 2*r^2 < v ∧ v ≤ r^4
  prime : ∀ u ∈ U, ∀ v ∈ V, (u + v).Prime
  size : log 2 / 16 * (r:ℝ)^4 ≤ (#U : ℝ) * #V * log r

private theorem trim_estimate {r : ℕ} (S : Set ℕ) {C : ℝ} (hC : 0 < C)
    (hu : ∀ a X : ℕ, 0 < X → ∀ U : Finset ℕ,
      (∀ u ∈ U, u ∈ S ∧ a ≤ u ∧ u ≤ a + X) → (#U:ℝ) ≤ C * √X) (hr : 0 < r) :
    (#(sectionLe S (r^4)):ℝ) ≤ C * (r:ℝ)^2 ∧
    (#(sectionLe S (r^4)):ℝ) - #(sectionLe S (r^4) \ sectionLe S (2*r^2)) ≤ 2*C*r := by
  have hh (x : ℕ) (hx : 0 < x) : (#(sectionLe S x):ℝ) ≤ C * √x :=
    hu 0 x hx _ (by simp [mem_sectionLe]; grind)
  constructor
  · apply (hh _ (by positivity)).trans
    push_cast
    rw [show (r:ℝ)^4 = ((r:ℝ)^2)^2 by ring,sqrt_sq (by positivity)]
  · have ht : (#(sectionLe S (2*r^2)):ℝ) ≤ 2*C*r := by
      apply (hh _ (by positivity)).trans
      push_cast
      rw [mul_assoc,show (2:ℝ)* (C * r) = C * (2*r) by ring]
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (r:ℝ)]⟩
    refine le_trans ?_ ht
    rw [sub_le_iff_le_add]
    exact_mod_cast (card_le_card (show sectionLe S (r^4) ⊆
      sectionLe S (2*r^2) ∪ (sectionLe S (r^4) \ sectionLe S (2*r^2)) from by
        intro a ha; by_cases h : a ∈ sectionLe S (2*r^2)
        · exact mem_union.mpr (Or.inl h)
        · exact mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,h⟩)))).trans (card_union_le _ _)

theorem Decomposition.rectangles {A B : Set ℕ} {k : ℕ} (h : Decomposition A B k)
    (hA : A.Infinite) (hB : B.Infinite) :
    ∀ᶠ r : ℕ in atTop, ∃ U V : Finset ℕ, PrimeRectangle r U V ∧
      (∀ u ∈ U, u ∈ A) ∧ (∀ v ∈ V, v ∈ B) := by
  obtain ⟨C,hC,hU⟩ := h.uniform hA hB
  obtain ⟨D,hD,hV⟩ := h.symm.uniform hB hA
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < log 2 / (64*C*D) := by positivity
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (isLittleO_log_id_atTop.def hc)
  obtain ⟨m,hm⟩ := eventually_atTop.mp h.many_pairs
  filter_upwards [ho,eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 1]
    with r hlog hr hk hr1
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr1
  have hnl : 0 ≤ log r := log_nonneg hr'
  change ‖log (r:ℝ)‖ ≤ log 2 / (64*C*D) * ‖(r:ℝ)‖ at hlog
  rw [Real.norm_of_nonneg hnl, Real.norm_of_nonneg (by positivity : 0 ≤ (r:ℝ))] at hlog
  have h1 := hm (r^4) (by exact hr.trans (Nat.le_self_pow (by decide) _))
  rw [Nat.cast_pow,log_pow] at h1
  let U := sectionLe A (r^4) \ sectionLe A (2*r^2)
  let V := sectionLe B (r^4) \ sectionLe B (2*r^2)
  have hu (u : ℕ) (hu : u ∈ U) : u ∈ A ∧ 2*r^2 < u ∧ u ≤ r^4 := by
    simp [U] at hu; grind
  have hv (v : ℕ) (hv : v ∈ V) : v ∈ B ∧ 2*r^2 < v ∧ v ≤ r^4 := by
    simp [V] at hv; grind
  refine ⟨U,V,⟨fun u h ↦ (hu u h).2,fun v h ↦ (hv v h).2,?_,?_⟩,
    fun u h ↦ (hu u h).1,fun v h ↦ (hv v h).1⟩
  · intro u hU v hV
    have := (hu u hU).2.1
    apply h.sums (hu u hU).1 (hv v hV).1
    have hsq : r ≤ r^2 := Nat.le_self_pow (by decide) _
    omega
  · obtain ⟨hx,hx'⟩ := trim_estimate A hC hU hr1
    obtain ⟨hy,hy'⟩ := trim_estimate B hD hV hr1
    have hle : (#U:ℝ) ≤ C * (r:ℝ)^2 := by
      exact le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) hx
    have hc' : 4*C*D*(r:ℝ)^3 * log r ≤ log 2 / 16 * (r:ℝ)^4 := by
      refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4*C*D*(r:ℝ)^3)).trans
        (le_of_eq ?_)
      field_simp; norm_num
    have hdrop : (#(sectionLe A (r^4)):ℝ) * #(sectionLe B (r^4)) - (#U:ℝ) * #V ≤
        4*C*D*(r:ℝ)^3 := by
      have h3 := mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg #(sectionLe B (r^4)) :
        (0:ℝ) ≤ _)
      have h4 := mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg #U : (0:ℝ) ≤ _)
      unfold U V at *
      linarith only [h3,h4,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*C*r),
        mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2*D*r)]
    push_cast at h1
    linarith only [h1,hc',mul_le_mul_of_nonneg_right hdrop hnl]

end Erdos431
