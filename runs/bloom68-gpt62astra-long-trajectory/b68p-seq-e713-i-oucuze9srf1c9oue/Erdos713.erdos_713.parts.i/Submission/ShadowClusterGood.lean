import Submission.ShadowClusterBasic

/-! Nearly all labels have both a near-full block and few deficient triples:
the former uses the incidence mass deficit, the latter the repeated budget. -/
namespace Shadow713.Trace.Cluster
open Finset Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def Large (k : ℝ) := (10:ℝ)^60 ≤ k

theorem large_pos {k} (hk : Large k) : 0 < k := lt_of_lt_of_le (by norm_num) hk

theorem one_le_eps {k} (hk : Large k) : 1 ≤ eps*k :=
  le_trans (by norm_num [eps]) (mul_le_mul_of_nonneg_left hk eps_pos.le)

theorem block_two {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B} {k : ℝ}
    (hk : Large k) (h : T.AtScale k tiny) (b : B) : ((T.block b).card : ℝ) ≤ 2*k :=
  (h.block_cap b).trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) (large_pos hk).le)

theorem offDiag_lower {X : Type*} (s : Finset X) {k a b : ℝ} (hk : Large k) (ha : 0 ≤ 1-a)
    (hlo : (1-a)*k ≤ s.card) (hhi : (s.card : ℝ) ≤ 2*k) (hb : b ≤ (1-a)^2 - 2*eps) :
    b*k^2 ≤ s.offDiag.card := by
  have hs := pow_le_pow_left₀ (mul_nonneg ha (large_pos hk).le) hlo 2
  have he := mul_le_mul_of_nonneg_right (one_le_eps hk) (large_pos hk).le
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg k)
  rw [offDiag_real]; nlinarith only [hs,he,hh,hhi]

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

def good (k : ℝ) : Finset B := univ.filter fun b ↦
  (1-eps)*k ≤ (T.block b).card ∧ ((T.thinAt k tiny b).card : ℝ) ≤ eps^4*k^3

variable {T} in
theorem good_count {k : ℝ} (hk : Large k) (h : T.AtScale k tiny) (hr : T.Repeated k tiny) :
    (1-3*eps)*k^3 ≤ (good T k).card := by
  have kp := large_pos hk
  have ep := eps_pos
  let q (b : B) := (1+tiny)*k - ((T.block b).card : ℝ)
  have hm : ∑ b, q b ≤ 4*tiny*k^4 := by
    dsimp only [q]; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    have hu := mul_le_mul_of_nonneg_right h.labels_hi (show 0 ≤ (1+tiny)*k by have := tiny_pos; positivity)
    have ht := mul_le_mul_of_nonneg_right (show (1+tiny)^2-(1-tiny) ≤ 4*tiny by norm_num [tiny,eps]) (pow_nonneg kp.le 4)
    nlinarith only [hu,ht,h.mass_lo]
  have hB : (1-eps)*k^3 ≤ Fintype.card B := by
    apply le_of_mul_le_mul_right (a := (1+tiny)*k) _ (by have := tiny_pos; positivity)
    calc _ = ((1-eps)*(1+tiny))*k^4 := by ring
         _ ≤ (1-tiny)*k^4 := mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (pow_nonneg kp.le 4)
         _ ≤ _ := h.mass_lo.trans ((sum_le_sum fun b _ ↦ h.block_cap b).trans_eq (by simp))
  let S := univ.filter fun b ↦ eps*k < q b
  let R := univ.filter fun b ↦ eps^4*k^3 < ((T.thinAt k tiny b).card : ℝ)
  have hs : (S.card : ℝ) ≤ eps*k^3 := by
    apply le_of_mul_le_mul_right (a := eps*k) _ (by positivity)
    calc _ ≤ 4*tiny*k^4 := (filter_markov _ q _ (fun b _ ↦ sub_nonneg.mpr (h.block_cap b))).trans hm
         _ ≤ (eps^2)*k^4 := mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) (pow_nonneg kp.le 4)
         _ = _ := by ring
  have hr' : (R.card : ℝ) ≤ eps*k^3 := by
    apply le_of_mul_le_mul_right (a := eps^4*k^3) _ (by positivity)
    calc _ ≤ tiny*k^6 := (filter_markov univ (fun b ↦ ((T.thinAt k tiny b).card : ℝ)) _ (fun b _ ↦ Nat.cast_nonneg _)).trans hr
         _ ≤ (eps^5)*k^6 := mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) (pow_nonneg kp.le 6)
         _ = _ := by ring
  have hu : (univ : Finset B) ⊆ good T k ∪ S ∪ R := by
    intro b _; by_cases hb : (1-eps)*k ≤ (T.block b).card
    · by_cases hh : ((T.thinAt k tiny b).card : ℝ) ≤ eps^4*k^3
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb,hh⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hh⟩)
    · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
      dsimp [q]; nlinarith only [lt_of_not_ge hb, mul_nonneg tiny_pos.le kp.le]
  have hn := (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_univ] at hn
  have hn' : (Fintype.card B : ℝ) ≤ (good T k).card + (S.card : ℝ) + R.card := by exact_mod_cast hn
  linarith only [hB,hn',hs,hr']

end
end Shadow713.Trace.Cluster
