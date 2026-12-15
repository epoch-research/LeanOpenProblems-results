import Submission.D.Clean
import Submission.D.Young
import Submission.D.Small

/-!
# Extracting a dense part of a labeling

Small parts account for few edges. A bound on the total weight of all parts
therefore transfers an edge-to-weight ratio to some large part. For a cleaned
system with a nonconstant labeling the weight bound has a uniform gap, so the
ratio can even be increased.
-/

noncomputable section
namespace Erdos104.D

namespace Labels
open Finset Young

lemma N_le_card (E : System) : N E ≤ E.card :=
  max_le card_image_le (max_le card_image_le card_image_le)

/-- A ratio attained on arbitrarily large systems with the indicated property. -/
def Frequent (P : System → Prop) (r : ℝ) : Prop :=
  ∀ L : ℕ, ∃ E : System, Slim E ∧ Realized E ∧ P E ∧ L ≤ N E ∧ r * weight E ≤ E.card

lemma frequent_of_many {P : System → Prop} (h : hasMany P) : ∃ r, 0 < r ∧ Frequent P r := by
  obtain ⟨r, hr, H⟩ := h
  refine ⟨r, hr, fun L => ?_⟩
  obtain ⟨E, hs, he, hp, hn, hl⟩ := H L
  exact ⟨E, hs, he, hp, hn, (mul_le_mul_of_nonneg_left (ratio_bounds hs).2 hr.le).trans hl⟩

lemma pair_sum (A B : Law) {T : Finset Tag} (f : Tag → Pair) (hi : Set.InjOn f ↑T)
    (hm : ∀ t ∈ T, f t ∈ A.supp ×ˢ B.supp) : ∑ t ∈ T, prodMass A B (f t) ≤ 1 := by
  rw [← sum_image (f := prodMass A B) hi]
  exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm)
    (fun _ _ _ => prodMass_nn _ _ _)).trans_eq (prodMass_total A B)

/-- By AM–GM each relative weight is bounded by the average of the three
pair masses. In each projection the tags give distinct pairs. -/
lemma weight_sum {E : System} {a b c : ℕ → ℝ} (hl : labels a b c E) :
    (∑ t ∈ E.image (tag a b c), weight (part E a b c t)) ≤ weight E := by
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, image_empty, sum_empty]
    exact Clean.weight_nn _
  let T := E.image (tag a b c)
  let A := vertexLaw hE fst a
  let B := vertexLaw hE mid b
  let C := vertexLaw hE lst c
  have hadd : ∀ t ∈ T, t.1 + t.2.1 = t.2.2 := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact hl e he
  have hm : ∀ t ∈ T, t.1 ∈ A.supp ∧ t.2.1 ∈ B.supp ∧ t.2.2 ∈ C.supp := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact ⟨mem_image_of_mem a (mem_image_of_mem fst he),
      mem_image_of_mem b (mem_image_of_mem mid he), mem_image_of_mem c (mem_image_of_mem lst he)⟩
  obtain ⟨ixy, iyz, izx⟩ := pair_inj hadd
  have hxy := pair_sum A B xy ixy fun t ht => mem_product.mpr ⟨(hm t ht).1, (hm t ht).2.1⟩
  have hyz := pair_sum B C yz iyz fun t ht => mem_product.mpr (hm t ht).2
  have hzx := pair_sum C A zx izx fun t ht => mem_product.mpr ⟨(hm t ht).2.2, (hm t ht).1⟩
  have hsum : (∑ t ∈ T, 3 * (weight (part E a b c t) / weight E)) ≤
      ∑ t ∈ T, (prodMass A B (xy t) + prodMass B C (yz t) + prodMass C A (zx t)) :=
    sum_le_sum fun t _ => amgm (rel_nn _ _) (prodMass_nn _ _ _) (prodMass_nn _ _ _)
      (prodMass_nn _ _ _) (part_cube hE a b c t)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  rw [← div_le_one (wt_pos hE), sum_div]
  linarith only [hsum, hxy, hyz, hzx]

lemma card_sum (E : System) (a b c : ℕ → ℝ) :
    (∑ t ∈ E.image (tag a b c), ((part E a b c t).card : ℝ)) = E.card := by
  unfold part
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun e he => mem_image_of_mem _ he)]

/-- If no large part has ratio at least `q`, their combined edge count is
bounded by `q` times the total part weight. -/
lemma edge_bound {E : System} {a b c : ℕ → ℝ} {M : ℕ} {q : ℝ} (hq : 0 < q)
    (h : ∀ t ∈ E.image (tag a b c), M ≤ N (part E a b c t) →
      ((part E a b c t).card : ℝ) ≤ q * weight (part E a b c t)) :
    (E.card : ℝ) ≤
      (∑ t ∈ (E.image (tag a b c)).filter (fun t => N (part E a b c t) < M),
        ((part E a b c t).card : ℝ)) + q * ∑ t ∈ E.image (tag a b c), weight (part E a b c t) := by
  let T := E.image (tag a b c)
  let p := fun t => N (part E a b c t) < M
  rw [← card_sum E a b c, ← sum_filter_add_sum_filter_not T p, mul_sum]
  apply add_le_add le_rfl
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg hq.le (Clean.weight_nn _)))
  intro t ht
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  exact h t ht (le_of_not_gt hp)

/-- Extract a part of size at least `M` and ratio at least `q`. The parameter
`B` is an upper bound for the fraction of total weight spent on the parts. -/
lemma large_part {r q B : ℝ} (hr : 0 < r) (hq : 0 < q) (hqr : q * B < r) (M : ℕ) :
    ∃ L : ℕ, ∀ {E : System} {a b c : ℕ → ℝ}, Slim E → Realized E → labels a b c E →
      L ≤ N E → r * weight E ≤ E.card →
      (∑ t ∈ E.image (tag a b c), weight (part E a b c t)) ≤ B * weight E →
      ∃ t ∈ E.image (tag a b c), M ≤ N (part E a b c t) ∧
        q * weight (part E a b c t) ≤ (part E a b c t).card := by
  have hd := sub_pos.mpr hqr
  obtain ⟨L, hL⟩ := few_small ((r - q * B) / 2 * r^3) (by positivity) M
  refine ⟨max 1 L, ?_⟩
  intro E a b c hs he hl hn hratio hwt
  obtain ⟨hn, hL'⟩ := max_le_iff.mp hn
  have hw : 0 < weight E := wt_pos (card_pos.mp (hn.trans (N_le_card E)))
  have hbig : r ^ 3 * (N E : ℝ)^2 ≤ weight E :=
    le_trans (ratio_large hr hs hratio) (ratio_bounds hs).1
  have hsmall := hL he hl hL'
  rw [mul_assoc] at hsmall
  have hstrict := (hsmall.trans (mul_le_mul_of_nonneg_left hbig (by positivity))).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hd) hw)
  by_contra! h
  have hbound := edge_bound hq (fun t ht hm => (h t ht hm).le)
  linarith only [hratio, hstrict, hbound, mul_le_mul_of_nonneg_left hwt hq.le]

lemma frequent_le_one {P : System → Prop} {r : ℝ} (h : Frequent P r) : r ≤ 1 := by
  obtain ⟨E, hs, _, _, hn, hr⟩ := h 1
  have hw : 0 < weight E := wt_pos (card_pos.mp (hn.trans (N_le_card E)))
  apply le_of_mul_le_mul_right _ hw
  rw [one_mul]
  exact hr.trans (ratio_bounds hs).1

/-- Fix the initial ratio `δ` once, so that the gap after cleaning and the
resulting increase in ratio are uniform for all subsequent ratios. -/
lemma improve {δ : ℝ} (hd : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ r : ℝ, δ ≤ r → Frequent hereditary r → Frequent hereditary (r + ε) := by
  obtain ⟨κ, hk, _, hgap⟩ := weight_gap (δ^3 / 100) (by positivity)
  have hε := mul_pos hk hd
  refine ⟨κ * δ, hε, ?_⟩
  intro r hdr H M
  have hr := hd.trans_le hdr
  have hq := add_pos hr hε
  have hqr : (r + κ * δ) * (1 - κ) < r := by
    have hlt := hdr.trans_lt (lt_add_of_pos_right r hε)
    linarith only [mul_lt_mul_of_pos_left hlt hk]
  obtain ⟨L, hL⟩ := large_part hr hq hqr M
  obtain ⟨K, hK⟩ := cleaned hd (max 2 L)
  obtain ⟨E, hs, he, hher, hn, hratio⟩ := H K
  have hδ := (mul_le_mul_of_nonneg_right hdr (Clean.weight_nn E)).trans hratio
  obtain ⟨F, hf, hn', hratio', hg⟩ := hK hs hn hδ hdr hratio
  obtain ⟨hn₂, hnL⟩ := max_le_iff.mp hn'
  obtain ⟨a, b, c, hl, hsplit⟩ := hher F hf (hn₂.trans (N_le_card F))
  obtain ⟨t, _, hm, hpart⟩ := hL (hs.sub hf) (he.sub hf) hl hnL hratio'
    (hgap hl (hg hl hsplit))
  have hp : part F a b c t ⊆ E := (filter_subset _ _).trans hf
  exact ⟨_, hs.sub hp, he.sub hp, hher.sub hp, hm, hpart⟩

end Labels

open Labels

theorem no_hereditary : ¬ hasMany hereditary := by
  intro h
  obtain ⟨δ, hd, hδ⟩ := frequent_of_many h
  let W := {r : ℝ | δ ≤ r ∧ Frequent hereditary r}
  have hn : W.Nonempty := ⟨δ, le_rfl, hδ⟩
  have hb : BddAbove W := ⟨1, fun _ hr => frequent_le_one hr.2⟩
  obtain ⟨ε, he, inc⟩ := improve hd
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ he)
  have hnext : r + ε ∈ W := ⟨hr.1.trans (le_add_of_nonneg_right he.le), inc r hr.1 hr.2⟩
  exact (not_lt_of_ge (le_csSup hb hnext)) (sub_lt_iff_lt_add.mp hlt)

theorem fiber_many {P : System → Prop} (h : hasMany (fun E => ∃ a b c, labels a b c E ∧
    ∀ t ∈ E.image (tag a b c), P (part E a b c t))) : hasMany P := by
  obtain ⟨r, hr, H⟩ := frequent_of_many h
  have hq : 0 < r / 2 := by positivity
  refine ⟨(r / 2)^3, by positivity, fun M => ?_⟩
  obtain ⟨L, hL⟩ := large_part hr hq (B := 1) (by rw [mul_one]; exact half_lt_self hr) M
  obtain ⟨E, hs, he, ⟨a, b, c, hl, hp⟩, hn, hratio⟩ := H L
  obtain ⟨t, ht, hm, hq'⟩ := hL hs he hl hn hratio (by rw [one_mul]; exact weight_sum hl)
  have hsub : part E a b c t ⊆ E := Finset.filter_subset _ _
  exact ⟨_, hs.sub hsub, he.sub hsub, hp t ht, hm, ratio_large hq (hs.sub hsub) hq'⟩

end Erdos104.D
