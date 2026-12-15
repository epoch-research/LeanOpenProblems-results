import Submission.M.Base

/-!
# Shrinking a system in a chart

A fine grid has only linearly many occupied cells by `Local`. For each pair
of roles, `Spread` bounds the number of cells containing two prescribed
indices, even when they are witnessed by different edges. The resulting
quadratic bound on the total weight of the cells is independent of the mesh.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu

namespace ShrinkAux
open Finset

abbrev Color := ℤ × ℤ

def shade (s : ℝ) (P : Edge → Pt) (e : Edge) : Color :=
  (⌊(P e).1 / s⌋, ⌊(P e).2 / s⌋)

def offsets (C : ℝ) : Finset Color :=
  Icc (-⌈C⌉) ⌈C⌉ ×ˢ Icc (-⌈C⌉) ⌈C⌉

variable {E : System} {P : Edge → Pt} {e f : Edge} {s C L ε T : ℝ}

lemma scaled {x y : ℝ} (hs : 0 < s) :
    dist (x/s) (y/s) ≤ C ↔ |x-y| ≤ C*s := by
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]

lemma diam (hs : 0 < s) (h : shade s P e = shade s P f) : ‖P e - P f‖ ≤ s := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    ← one_mul s]
  exact max_le ((scaled hs).mp (Mosaic.dist_of_floor_eq hx))
    ((scaled hs).mp (Mosaic.dist_of_floor_eq hy))

lemma offset (hs : 0 < s) (h : ‖P e - P f‖ ≤ C*s) :
    shade s P e - shade s P f ∈ offsets C := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff] at h
  exact mem_product.mpr
    ⟨Mosaic.floor_offset (((scaled hs).mpr h.1).trans (Int.le_ceil C)),
     Mosaic.floor_offset (((scaled hs).mpr h.2).trans (Int.le_ceil C))⟩

/-- Count incidences by the object, translating its incident cells into the
same finite set of offsets. -/
lemma incidence {β : Type} [DecidableEq β] {S : Finset Color} {B : Finset β}
    (A : Color → Finset β) (hm : ∀ t, A t ⊆ B)
    (ho : ∀ t u b, b ∈ A t → b ∈ A u → t - u ∈ offsets C) :
    (∑ t ∈ S, #(A t)) ≤ #(offsets C) * #B := by
  let U (b : β) := S.filter fun t => b ∈ A t
  have hU (b : β) : #(U b) ≤ #(offsets C) := by
    rcases (U b).eq_empty_or_nonempty with h | ⟨u,hu⟩
    · simp [h]
    · exact card_le_card_of_injOn (fun t => t - u)
        (fun t ht => ho t u b (mem_filter.mp ht).2 (mem_filter.mp hu).2)
        sub_left_injective.injOn
  calc
    _ = ∑ b ∈ B, #(U b) := by
      simp only [card_eq_sum_ones]
      apply sum_comm' (f := fun _ _ => (1 : ℕ))
      intro t b
      simp only [U, mem_filter]
      exact ⟨fun ⟨ht,hb⟩ => ⟨⟨ht,hb⟩,hm t hb⟩, fun h => h.1⟩
    _ ≤ _ := (sum_le_sum (fun b _ => hU b)).trans_eq (by simp [mul_comm])

def cell (E : System) (c : Edge → Color) (t : Color) : System := E.filter fun e => c e = t

def ids (i : R) (E : System) := E.image fun e => idx e i

lemma ids_bound (i : R) (E : System) : #(ids i E) ≤ N E := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

lemma witness {i : R} {c : Edge → Color} {t : Color} {a : ℕ}
    (h : a ∈ ids i (cell E c t)) : ∃ e ∈ E, c e = t ∧ idx e i = a := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,rfl⟩

lemma count_cells (hε : 0 < ε) (ht : 0 < T) (h : Local T E P) :
    #(E.image (shade (ε*T) P)) ≤ #(offsets (1/ε)) * N E := by
  obtain ⟨i,hi⟩ := h
  let c := shade (ε*T) P
  let A (t : Color) := ids i (cell E c t)
  calc
    #(E.image c) = ∑ _ ∈ E.image c, 1 := card_eq_sum_ones _
    _ ≤ ∑ t ∈ E.image c, #(A t) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      have he' : e ∈ cell E c (c e) := mem_filter.mpr ⟨he,rfl⟩
      exact card_pos.mpr ⟨_,mem_image_of_mem _ he'⟩
    _ ≤ #(offsets (1/ε)) * #(ids i E) := by
      refine incidence A (fun _ => image_subset_image (filter_subset _ _)) ?_
      intro t u a ha hb
      obtain ⟨e,he,rfl,ea⟩ := witness ha
      obtain ⟨f,hf,rfl,fa⟩ := witness hb
      apply offset (mul_pos hε ht)
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hε.ne', one_mul]
      exact hi e he f hf (ea.trans fa.symm)
    _ ≤ _ := Nat.mul_le_mul_left _ (ids_bound i E)

def area (i j : R) (E : System) : ℝ := (#(ids i E) : ℝ) * #(ids j E)

/-- Here `e,f` witness a pair of indices in cell `t`, and `g,h` witness
the same pair in cell `u`. -/
lemma area_sum (hs : 0 < s) (hl : 1 ≤ L) (hp : Spread L E P) {i j : R} (hij : i ≠ j) :
    (∑ t ∈ E.image (shade s P), area i j (cell E (shade s P) t)) ≤
      (#(offsets (2*L)) : ℝ) * (N E : ℝ)^2 := by
  let c := shade s P
  let A (t : Color) := ids i (cell E c t) ×ˢ ids j (cell E c t)
  have hm (t : Color) : A t ⊆ ids i E ×ˢ ids j E :=
    product_subset_product (image_subset_image (filter_subset _ _))
      (image_subset_image (filter_subset _ _))
  have ho : ∀ t u b, b ∈ A t → b ∈ A u → t - u ∈ offsets (2*L) := by
    intro t u b ht hu
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    obtain ⟨hi',hj'⟩ := mem_product.mp hu
    obtain ⟨e,he,et,ei⟩ := witness hi
    obtain ⟨f,hf,ft,fj⟩ := witness hj
    obtain ⟨g,hg,gu,gi⟩ := witness hi'
    obtain ⟨h,hh,hu,hj⟩ := witness hj'
    rw [← et, ← gu]
    apply offset hs
    apply (hp i j hij e he f hf g hg h hh (ei.trans gi.symm) (fj.trans hj.symm)).trans
    have hef := diam hs (et.trans ft.symm)
    have hgh := diam hs (gu.trans hu.symm)
    exact (mul_le_mul_of_nonneg_left (add_le_add hef hgh) (zero_le_one.trans hl)).trans_eq
      (by ring)
  have h : (∑ t ∈ E.image c, #(A t)) ≤ #(offsets (2*L)) * (N E)^2 := by
    apply (incidence A hm ho).trans
    rw [card_product, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (ids_bound _ _) (ids_bound _ _))
  simp only [A, card_product] at h
  unfold area
  exact_mod_cast h

/-- The weight is the geometric mean of the three pair areas. -/
lemma weight_area (F : System) :
    3 * weight F ≤ area 0 1 F + area 1 2 F + area 2 0 F := by
  apply Young.amgm (Clean.weight_nn _) (by unfold area; positivity)
    (by unfold area; positivity) (by unfold area; positivity)
  unfold weight
  rw [D.cube (by positivity) (by positivity) (by positivity)]
  let a := (#(F.image fst) : ℝ)
  let b := (#(F.image mid) : ℝ)
  let c := (#(F.image lst) : ℝ)
  change (a*b*c)^2 ≤ a*b*(b*c)*(c*a)
  exact le_of_eq (by ring)

lemma weight_sum (hs : 0 < s) (hl : 1 ≤ L) (hp : Spread L E P) :
    (∑ t ∈ E.image (shade s P), weight (cell E (shade s P) t)) ≤
      (#(offsets (2*L)) : ℝ) * (N E : ℝ)^2 := by
  have h := sum_le_sum (s := E.image (shade s P))
    (fun t _ => weight_area (cell E (shade s P) t))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at h
  linarith only [h, area_sum hs hl hp (by decide : (0 : R) ≠ 1),
    area_sum hs hl hp (by decide : (1 : R) ≠ 2), area_sum hs hl hp (by decide : (2 : R) ≠ 0)]

/-- Charge every occupied cell `n²` extra, so any cell paying its charge
has the desired size. This costs only linearly many edges overall. -/
lemma extract {δ q : ℝ} {B D : ℕ} (hq : 0 < q) (heq : q * ((B : ℝ) + 1) = δ)
    (n : ℕ) : ∃ m : ℕ, ∀ {E : System} {c : Edge → Color},
    Slim E → Large δ E → m ≤ N E → #(E.image c) ≤ D * N E →
    (∑ t ∈ E.image c, weight (cell E c t)) ≤ (B : ℝ) * (N E : ℝ)^2 →
    ∃ t, n ≤ N (cell E c t) ∧ Large (q^3) (cell E c t) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((D : ℝ) * (n : ℝ)^2 / q)
  refine ⟨m, ?_⟩
  intro E c hs hE hn hc hw
  have h₁ := hm.trans_le (Nat.cast_le.mpr hn)
  have hN : (0 : ℝ) < N E := lt_of_le_of_lt (by positivity) h₁
  have h₂ : (#(E.image c) : ℝ) * (n : ℝ)^2 < q * (N E : ℝ)^2 := by
    have hc' : (#(E.image c) : ℝ) ≤ D * (N E : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ D * (N E : ℝ) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
      _ = (D : ℝ) * (n : ℝ)^2 * N E := by ring
      _ < (N E : ℝ) * q * N E := mul_lt_mul_of_pos_right ((div_lt_iff₀ hq).mp h₁) hN
      _ = q * (N E : ℝ)^2 := by ring
  have hedge : (∑ t ∈ E.image c, ((cell E c t).card : ℝ)) = E.card := by
    unfold cell
    rw [← Nat.cast_sum, ← card_eq_sum_card_image]
  have hsum : (∑ t ∈ E.image c, ((n : ℝ)^2 + q * weight (cell E c t))) <
      ∑ t ∈ E.image c, ((cell E c t).card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hedge]
    calc
      _ < q * (N E : ℝ)^2 + q * ((B : ℝ) * (N E : ℝ)^2) :=
        add_lt_add_of_lt_of_le h₂ (mul_le_mul_of_nonneg_left hw hq.le)
      _ = δ * (N E : ℝ)^2 := by rw [← heq]; ring
      _ ≤ _ := hE
  obtain ⟨t,_,ht⟩ := exists_lt_of_sum_lt hsum
  have hs' : Slim (cell E c t) := hs.sub (filter_subset _ _)
  refine ⟨t, ?_, ratio_large hq hs' ((le_add_of_nonneg_left (sq_nonneg _)).trans ht.le)⟩
  have hle : (n : ℝ)^2 ≤ ((cell E c t).card : ℝ) :=
    (le_add_of_nonneg_right (mul_nonneg hq.le (Clean.weight_nn _))).trans ht.le
  obtain ⟨ha,hb⟩ := ratio_bounds hs'
  exact Nat.cast_le.mp (le_of_sq_le_sq (hle.trans (ha.trans hb)) (by positivity))

end ShrinkAux

open ShrinkAux in
theorem shrink {L δ : ℝ} (hl : 1 ≤ L) (hd : 0 < δ) : ∃ η : ℝ, 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ m : ℕ,
    ∀ {E P T}, Slim E → Large δ E → m ≤ N E → 0 < T →
      Local T E P → Spread L E P → ∃ F ⊆ E, n ≤ N F ∧ Large η F ∧
        ∀ e ∈ F, ∀ f ∈ F, ‖P e - P f‖ ≤ ε*T := by
  let B := (offsets (2*L)).card
  let q := δ / ((B : ℝ) + 1)
  have hq : 0 < q := by unfold q; positivity
  have hδ : q * ((B : ℝ) + 1) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨q^3, by positivity, fun ε hε n => ?_⟩
  obtain ⟨m,hm⟩ := extract (D := (offsets (1/ε)).card) hq hδ n
  refine ⟨m, ?_⟩
  intro E P T hs hE hn ht hu hp
  have hpos := mul_pos hε ht
  obtain ⟨t,htN,htL⟩ := hm hs hE hn (count_cells hε ht hu) (weight_sum hpos hl hp)
  refine ⟨cell E (shade (ε*T) P) t, Finset.filter_subset _ _, htN, htL, ?_⟩
  intro e he f hf
  exact diam hpos ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

end Erdos104.M
