import Submission.D.General

/-!
# Cleaning by restriction to a tag

If a tag misses very few vertices, keep its entire part. Every discarded edge uses
at least two of the missing vertices, so the loss of edges is quadratic in their
number. The relative loss of weight, on the other hand, is at least linear.
-/

noncomputable section
namespace Erdos104.D
open Finset

namespace Clean

variable {E F : System}

lemma proj_le (h : F ⊆ E) (f : Edge → ℕ) : #(F.image f) ≤ #(E.image f) :=
  card_le_card (image_subset_image h)

lemma size_le (h : F ⊆ E) : size F ≤ size E :=
  Nat.add_le_add (Nat.add_le_add (proj_le h fst) (proj_le h mid)) (proj_le h lst)

lemma N_le (h : F ⊆ E) : N F ≤ N E :=
  max_le_max (proj_le h fst) (max_le_max (proj_le h mid) (proj_le h lst))

/-- Edges whose two indicated vertices are outside the projections of `F`. -/
def outside (E F : System) (f g : Edge → ℕ) :=
  E.filter fun e => f e ∉ F.image f ∧ g e ∉ F.image g

lemma outside_bound (f g : Edge → ℕ) (h : Set.InjOn (fun e => (f e, g e)) ↑E)
    {d : ℕ} (hf : #(E.image f \ F.image f) ≤ d) (hg : #(E.image g \ F.image g) ≤ d) :
    #(outside E F f g) ≤ d ^ 2 := by
  calc
    _ ≤ #((E.image f \ F.image f) ×ˢ (E.image g \ F.image g)) := by
      apply card_le_card_of_injOn (fun e => (f e, g e)) _ (h.mono (filter_subset _ _))
      intro e he
      obtain ⟨he, hf, hg⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem f he, hf⟩,
        mem_sdiff.mpr ⟨mem_image_of_mem g he, hg⟩⟩
    _ ≤ d ^ 2 := by rw [card_product, sq]; exact Nat.mul_le_mul hf hg

lemma missing {f : Edge → ℕ} {a : ℕ → ℝ} {x : ℝ} (h : ∀ u ∈ F, a (f u) = x)
    {e : Edge} (hne : a (f e) ≠ x) : f e ∉ F.image f := by
  intro he
  obtain ⟨u, hu, he⟩ := mem_image.mp he
  exact hne ((congrArg a he).symm.trans (h u hu))

/-- The additive relation determines the remaining label from any two. -/
lemma cover {a b c : ℕ → ℝ} (h : labels a b c E) {t : Tag}
    (ht : t ∈ E.image (tag a b c)) :
    let P := part E a b c t
    E \ P ⊆ outside E P fst mid ∪ outside E P mid lst ∪ outside E P lst fst := by
  intro P
  have hadd : t.1 + t.2.1 = t.2.2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact h u hu
  have hp : ∀ u ∈ P, tag a b c u = t := fun _ hu => (mem_filter.mp hu).2
  intro e he
  obtain ⟨he, hne⟩ := mem_sdiff.mp he
  have hx : a (fst e) ≠ t.1 → fst e ∉ P.image fst :=
    missing (a := a) (fun u hu => congrArg Prod.fst (hp u hu))
  have hy : b (mid e) ≠ t.2.1 → mid e ∉ P.image mid :=
    missing (a := b) (fun u hu => congrArg (fun s : Tag => s.2.1) (hp u hu))
  have hz : c (lst e) ≠ t.2.2 → lst e ∉ P.image lst :=
    missing (a := c) (fun u hu => congrArg (fun s : Tag => s.2.2) (hp u hu))
  have hab : a (fst e) = t.1 → b (mid e) ≠ t.2.1 := by
    intro ha hb
    have hc : c (lst e) = t.2.2 := by rw [← h e he, ha, hb, hadd]
    exact hne (mem_filter.mpr ⟨he, Prod.ext ha (Prod.ext hb hc)⟩)
  simp only [mem_union, outside, mem_filter, he, true_and]
  by_cases ha : a (fst e) = t.1
  · have hb := hab ha
    exact .inl (.inr ⟨hy hb, hz (fun hc => hb (by linarith only [hadd, h e he, ha, hc]))⟩)
  by_cases hb : b (mid e) = t.2.1
  · exact .inr ⟨hz (fun hc => ha (by linarith only [hadd, h e he, hb, hc])), hx ha⟩
  · exact .inl (.inl ⟨hx ha, hy hb⟩)

lemma edge_loss (hs : Slim E) {a b c : ℕ → ℝ} (h : labels a b c E) {t : Tag}
    (ht : t ∈ E.image (tag a b c)) :
    let P := part E a b c t
    (E.card : ℝ) - P.card ≤ 3 * ((size E : ℝ) - size P)^2 := by
  intro P
  have hp : P ⊆ E := filter_subset _ _
  let d := size E - size P
  have sum (f : Edge → ℕ) := card_sdiff_add_card_eq_card
    (image_subset_image (f := f) hp)
  have hx : #(E.image fst \ P.image fst) ≤ d := by
    unfold d size; have := sum fst; have := proj_le hp mid; have := proj_le hp lst; omega
  have hy : #(E.image mid \ P.image mid) ≤ d := by
    unfold d size; have := sum mid; have := proj_le hp fst; have := proj_le hp lst; omega
  have hz : #(E.image lst \ P.image lst) ≤ d := by
    unfold d size; have := sum lst; have := proj_le hp fst; have := proj_le hp mid; omega
  have hcard : #(E \ P) ≤ 3 * d^2 := by
    refine (card_le_card (cover h ht)).trans ((card_union_le _ _).trans ?_)
    rw [show 3 * d^2 = d^2 + d^2 + d^2 by ring]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (outside_bound _ _ hs.1 hx hy) (outside_bound _ _ hs.2.1 hy hz)))
      (outside_bound _ _ hs.2.2 hz hx)
  rw [card_sdiff_of_subset hp] at hcard
  rw [← Nat.cast_sub (card_le_card hp), ← Nat.cast_sub (size_le hp)]
  exact_mod_cast hcard

lemma weight_nn (E : System) : 0 ≤ weight E :=
  gm_nn (by positivity) (by positivity) (by positivity)

lemma weight_le (h : F ⊆ E) : weight F ≤ weight E := by
  unfold weight gm
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have hx := proj_le h fst
  have hy := proj_le h mid
  have hz := proj_le h lst
  gcongr

/-- Losing a fraction of one projection loses at least that fraction of the
cube of the weight. This version also works with an empty projection. -/
lemma proj_drop {x y z X Y Z n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ X) (hy' : y ≤ Y) (hz' : z ≤ Z) (hn : X ≤ n) :
    (X - x) * (X * Y * Z)^2 ≤ n * ((X * Y * Z)^2 - (x * y * z)^2) := by
  have hX := hx.trans hx'
  have hY := hy.trans hy'
  have hZ := hz.trans hz'
  have h : X * (x * y * z)^2 ≤ x * (X * Y * Z)^2 := by
    calc
      _ = X * x * (x * y^2 * z^2) := by ring
      _ ≤ X * x * (X * Y^2 * Z^2) := by gcongr
      _ = _ := by ring
  have hdiff : 0 ≤ (X * Y * Z)^2 - (x * y * z)^2 := sub_nonneg.mpr (by gcongr)
  exact le_trans (by linarith only [h]) (mul_le_mul_of_nonneg_right hn hdiff)

lemma weight_loss (h : F ⊆ E) (hw : 0 < weight E) :
    ((size E : ℝ) - size F) * weight E ≤ 9 * (N E : ℝ) * (weight E - weight F) := by
  have hc : ((size E : ℝ) - size F) * weight E ^ 3 ≤
      3 * (N E : ℝ) * (weight E ^ 3 - weight F ^ 3) := by
    have drop (f g k : Edge → ℕ) (hf : #(E.image f) ≤ N E) :=
      proj_drop (by positivity) (by positivity) (by positivity)
        (Nat.cast_le.mpr (proj_le h f)) (Nat.cast_le.mpr (proj_le h g))
        (Nat.cast_le.mpr (proj_le h k)) (Nat.cast_le.mpr hf)
    have hx := drop fst mid lst (le_max_left _ _)
    have hy := drop mid lst fst (le_max_of_le_right (le_max_left _ _))
    have hz := drop lst fst mid (le_max_of_le_right (le_max_right _ _))
    simp only [size, Nat.cast_add, weight, cube (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)]
    linarith only [hx, hy, hz]
  have hd : weight E ^ 3 - weight F ^ 3 ≤ 3 * (weight E - weight F) * weight E ^ 2 := by
    linarith only [mul_nonneg (sq_nonneg (weight E - weight F))
      (add_nonneg (add_nonneg hw.le hw.le) (weight_nn F))]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
  linarith only [hc, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (N E))]

/-- A budget for edge loss per missing vertex. -/
def Loss (δ : ℝ) (E F : System) : Prop :=
  9 * ((E.card : ℝ) - F.card) ≤ δ^3 * (N E : ℝ) * ((size E : ℝ) - size F)

lemma Loss.trans {δ : ℝ} {G : System} (h₁ : Loss δ E F) (h₂ : Loss δ F G)
    (hd : 0 < δ) (hf : F ⊆ E) (hg : G ⊆ F) : Loss δ E G := by
  have hn : δ^3 * (N F : ℝ) ≤ δ^3 * (N E : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (N_le hf)) (by positivity)
  have hs : 0 ≤ (size F : ℝ) - size G := sub_nonneg.mpr (Nat.cast_le.mpr (size_le hg))
  unfold Loss at *
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hn hs]

lemma part_loss (hs : Slim E) {a b c : ℕ → ℝ} (h : labels a b c E) {t : Tag}
    (ht : t ∈ E.image (tag a b c)) {δ : ℝ}
    (hgap : ((size E : ℝ) - size (part E a b c t)) < (δ^3/100) * N E) :
    Loss δ E (part E a b c t) := by
  have hn : 0 ≤ (size E : ℝ) - size (part E a b c t) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (size_le (filter_subset _ _)))
  unfold Loss
  linarith only [edge_loss hs h ht, mul_le_mul_of_nonneg_right hgap.le hn,
    sq_nonneg ((size E : ℝ) - size (part E a b c t))]

/-- The lost fraction of edges is at most the lost fraction of weight. -/
lemma keep_ratio {δ r : ℝ} (hd : 0 < δ) (hf : F ⊆ E) (hw : 0 < weight E)
    (hl : Large (δ^3) E) (hr : r * weight E ≤ E.card) (hloss : Loss δ E F) :
    r * weight F ≤ F.card := by
  unfold Large at hl
  unfold Loss at hloss
  apply le_of_mul_le_mul_right _ hw
  have hm : 0 ≤ δ^3 * (N E : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hloss hw.le,
    mul_le_mul_of_nonneg_left (weight_loss hf hw) hm,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (weight_le hf)),
    mul_le_mul_of_nonneg_right hr (weight_nn F)]

def Gaps (δ : ℝ) (F : System) : Prop :=
  ∀ {a b c : ℕ → ℝ}, labels a b c F → 1 < (F.image (tag a b c)).card →
    ∀ t ∈ F.image (tag a b c), ((size F : ℝ) - size (part F a b c t)) ≥
      (δ^3/100) * N F

/-- Restrict to a bad tag until none remains. The tag must be a strict
subsystem since the labeling is nonconstant. -/
lemma prune {δ r : ℝ} (hd : 0 < δ) (hdr : δ ≤ r) (hs : Slim E)
    (hr : r * weight E ≤ E.card) :
    ∃ F ⊆ E, Loss δ E F ∧ r * weight F ≤ F.card ∧ Gaps δ F := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hg : Gaps δ E
    · exact ⟨E, Subset.rfl, by simp [Loss], hr, hg⟩
    unfold Gaps at hg
    push Not at hg
    obtain ⟨a, b, c, hl, hm, t, ht, hgap⟩ := hg
    let P := part E a b c t
    obtain ⟨v, hv, hne⟩ := exists_mem_ne hm t
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    have hP : P ⊂ E := filter_ssubset.mpr ⟨e, he, hne⟩
    have hw : 0 < weight E := lt_of_lt_of_le
      (Nat.cast_pos.mpr (card_pos.mpr ⟨e, he⟩)) (ratio_bounds hs).1
    have hlarge := ratio_large hd hs ((mul_le_mul_of_nonneg_right hdr hw.le).trans hr)
    have hstep : Loss δ E P := part_loss hs hl ht hgap
    have hratio := keep_ratio hd hP.1 hw hlarge hr hstep
    obtain ⟨F, hf, hloss, hr', hg'⟩ := ih P hP (hs.sub hP.1) hratio
    exact ⟨F, hf.trans hP.1, hstep.trans hloss hd hP.1 hf, hr', hg'⟩

lemma remaining {δ : ℝ} (hd : 0 < δ) (hl : Large (δ^3) E) (hloss : Loss δ E F) :
    δ^3 * (N E : ℝ)^2 ≤ 2 * (F.card : ℝ) := by
  have hsize : (size E : ℝ) - size F ≤ 3 * (N E : ℝ) := by
    apply le_trans (sub_le_self _ (Nat.cast_nonneg _))
    exact_mod_cast (show size E ≤ 3 * N E by unfold size N; omega)
  unfold Large at hl
  unfold Loss at hloss
  have hm : 0 ≤ δ^3 * (N E : ℝ) := by positivity
  linarith only [hl, hloss, mul_le_mul_of_nonneg_left hsize hm,
    (Nat.cast_nonneg F.card : (0 : ℝ) ≤ _)]

end Clean

open Clean

theorem cleaned {δ : ℝ} (hd : 0 < δ) (L : ℕ) : ∃ M : ℕ, ∀ {E : System},
  Slim E → M ≤ N E → δ * weight E ≤ E.card → ∀ {r : ℝ}, δ ≤ r → r * weight E ≤ E.card →
    ∃ F ⊆ E, L ≤ N F ∧ r * weight F ≤ F.card ∧
      ∀ {a b c : ℕ → ℝ}, labels a b c F → 1 < (F.image (tag a b c)).card →
        ∀ t ∈ F.image (tag a b c), ((size F : ℝ) - size (part F a b c t)) ≥
          (δ^3/100) * N F := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (L : ℝ)^2 / δ^3)
  refine ⟨M, ?_⟩
  intro E hs hn he r hdr hr
  obtain ⟨F, hf, hloss, hr', hg⟩ := prune hd hdr hs hr
  refine ⟨F, hf, ?_, hr', hg⟩
  have hn' : (M : ℝ) ≤ (N E : ℝ)^2 := by
    exact_mod_cast hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) (N E))
  have hL := (div_le_iff₀' (by positivity : 0 < δ^3)).mp (hM.le.trans hn')
  have hrem := remaining hd (ratio_large hd hs he) hloss
  have hb := ratio_bounds (hs.sub hf)
  apply (Nat.cast_le (α := ℝ)).mp
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
  linarith only [hL, hrem, hb.1.trans hb.2]

end Erdos104.D
