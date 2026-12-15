import Submission.Base

/-! A polynomial Balog–Szemerédi–Gowers lemma for a dense graph of restricted sums. -/

noncomputable section
open Finset
open scoped BigOperators Pointwise

namespace Moat

variable {G : Type} [DecidableEq G] [AddCommGroup G]

/-- Representations of a difference by pairs from `S`. -/
private def reps (S : Finset G) (d : G) : Finset (G × G) :=
  (S ×ˢ S).filter fun p ↦ p.1 - p.2 = d

/-- Count a family of popular differences by summing over its fibers. -/
private lemma popular_bound (D S : Finset G) {t : ℝ}
    (h : ∀ d ∈ D, t ≤ ((reps S d).card : ℝ)) :
    (D.card : ℝ) * t ≤ (S.card : ℝ) ^ 2 := by
  let f : G × G → G := fun p ↦ p.1 - p.2
  calc
    _ = ∑ _ ∈ D, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, (↑((S ×ˢ S).filter fun p ↦ f p = d).card : ℝ) := sum_le_sum h
    _ = (↑((S ×ˢ S).filter fun p ↦ f p ∈ D).card : ℝ) := by
      rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter (S ×ˢ S) D f]
    _ ≤ ((S ×ˢ S).card : ℝ) := Nat.cast_le.mpr (card_filter_le ..)
    _ = _ := by rw [card_product, Nat.cast_mul, sq]

private def neighbors (X S : Finset G) (y : G) : Finset G :=
  X.filter fun x ↦ x + y ∈ S

private def badPairs (W D : Finset G) : Finset (G × G) :=
  (W ×ˢ W).filter fun p ↦ p.1 - p.2 ∉ D

/-- Each common neighbor of `x,u` represents `x - u` as a difference from `S`.
Thus an unpopular pair survives in few neighborhoods. -/
private lemma sum_badPairs (X Y S D : Finset G) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ d ∈ X - X, d ∉ D → ((reps S d).card : ℝ) ≤ t) :
    (∑ y ∈ Y, ((badPairs (neighbors X S y) D).card : ℝ)) ≤ (X.card : ℝ)^2 * t := by
  let C (p : G × G) := Y.filter fun y ↦ (p.1 + y ∈ S ∧ p.2 + y ∈ S) ∧ p.1 - p.2 ∉ D
  calc
    _ = ∑ p ∈ X ×ˢ X, ((C p).card : ℝ) := by
      simp only [badPairs, neighbors, ← filter_product, filter_filter, C, natCast_card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ X ×ˢ X, t := by
      refine sum_le_sum fun p hp ↦ ?_
      by_cases hd : p.1 - p.2 ∈ D
      · simpa [C, hd] using ht
      obtain ⟨hx, hu⟩ := mem_product.mp hp
      refine le_trans (Nat.cast_le.mpr ?_) (hD _ (sub_mem_sub hx hu) hd)
      refine card_le_card_of_injOn (fun y ↦ (p.1 + y, p.2 + y)) ?_ ?_
      · intro y hy
        obtain ⟨ha, hb⟩ := (mem_filter.mp hy).2.1
        exact mem_filter.mpr ⟨mk_mem_product ha hb, add_sub_add_right_eq_sub ..⟩
      · exact fun _ _ _ _ h ↦ add_left_cancel (Prod.ext_iff.mp h).1
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq]

/-- Discard vertices missing more than a quarter of the possible partners. Every
remaining pair then has at least `#W / 2` representations of its difference from `D`. -/
private lemma prune_pairs (W D : Finset G) (hw : 0 < (W.card : ℝ))
    (hbad : ((badPairs W D).card : ℝ) ≤ (W.card : ℝ)^2 / 8) :
    ∃ A ⊆ W, (W.card : ℝ) / 2 ≤ A.card ∧
      (↑(A - A).card : ℝ) * (W.card / 2 : ℝ) ≤ (D.card : ℝ)^2 := by
  let B (a : G) := W.filter fun u ↦ a - u ∉ D
  let U := W.filter fun a ↦ (W.card : ℝ) / 4 < (B a).card
  have hU : (U.card : ℝ) * (W.card / 4 : ℝ) ≤ (W.card : ℝ)^2 / 8 := by
    calc
      _ = ∑ _ ∈ U, (W.card : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ U, ((B a).card : ℝ) := sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2.le
      _ ≤ ∑ a ∈ W, ((B a).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = ((badPairs W D).card : ℝ) := by simp only [B, badPairs, natCast_card_filter, sum_product]
      _ ≤ _ := hbad
  have hsmall : (U.card : ℝ) ≤ (W.card : ℝ) / 2 := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [hU]
  refine ⟨W \ U, sdiff_subset, ?_, ?_⟩
  · have h : ((W \ U).card : ℝ) + U.card = W.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show U ⊆ W from filter_subset ..)
    linarith only [h, hsmall]
  have good (a : G) (ha : a ∈ W \ U) : ((B a).card : ℝ) ≤ (W.card : ℝ) / 4 := by
    obtain ⟨ha, hnot⟩ := mem_sdiff.mp ha
    exact le_of_not_gt fun h ↦ hnot (mem_filter.mpr ⟨ha, h⟩)
  apply popular_bound
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  let V := W \ (B a ∪ B b)
  have hv : (W.card : ℝ) / 2 ≤ V.card := by
    have h₁ : (W.card : ℝ) ≤ V.card + (↑(B a ∪ B b).card : ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := W) (t := B a ∪ B b))
    have h₂ : (↑(B a ∪ B b).card : ℝ) ≤ (B a).card + ((B b).card : ℝ) := by
      exact_mod_cast card_union_le (B a) (B b)
    linarith only [good a ha, good b hb, h₁, h₂]
  refine hv.trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun u ↦ (a - u, b - u)) ?_ ?_
  · intro u hu
    obtain ⟨huw, hun⟩ := mem_sdiff.mp hu
    refine mem_filter.mpr ⟨mk_mem_product ?_ ?_, sub_sub_sub_cancel_right ..⟩
    · exact by_contra fun h ↦ hun (mem_union.mpr (Or.inl (mem_filter.mpr ⟨huw, h⟩)))
    · exact by_contra fun h ↦ hun (mem_union.mpr (Or.inr (mem_filter.mpr ⟨huw, h⟩)))
  · exact fun _ _ _ _ h ↦ sub_right_injective (Prod.ext_iff.mp h).1

/-- Dependent random choice. Weight the size of a neighborhood by `r` and
subtract its number of bad pairs. Some neighborhood scores more than `8*r^2`;
this simultaneously controls its size and the proportion of bad pairs. -/
private lemma dense_neighborhood (X Y S D : Finset G) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hD : ∀ d ∈ X - X, d ∉ D → ((reps S d).card : ℝ) ≤ t)
    (hsize : (X.card : ℝ)^2 * t + Y.card * (8*r^2) <
      (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ S).card : ℝ) * r) :
    ∃ W ⊆ X, 8*r ≤ (W.card : ℝ) ∧ ((badPairs W D).card : ℝ) ≤ (W.card : ℝ)^2 / 8 := by
  have edges : (∑ y ∈ Y, ((neighbors X S y).card : ℝ)) =
      (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ S).card : ℝ) := by
    simp only [neighbors, natCast_card_filter, sum_product_right]
  have havg : (∑ y ∈ Y, (((badPairs (neighbors X S y) D).card : ℝ) + 8*r^2)) <
      ∑ y ∈ Y, ((neighbors X S y).card : ℝ) * r := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, edges]
    exact lt_of_le_of_lt (add_le_add (sum_badPairs X Y S D ht hD) le_rfl) hsize
  obtain ⟨y, _, hy⟩ := exists_lt_of_sum_lt havg
  let W := neighbors X S y
  change ((badPairs W D).card : ℝ) + 8*r^2 < (W.card : ℝ) * r at hy
  have hw : 8*r ≤ (W.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hy, Nat.cast_nonneg (α := ℝ) (badPairs W D).card]
  refine ⟨W, filter_subset .., hw, ?_⟩
  calc
    _ ≤ (W.card : ℝ) * r := by linarith only [hy, sq_nonneg r]
    _ ≤ (W.card : ℝ)^2 / 8 := by
      linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg W.card)]

/-- If many edges of `X × Y` have sums in `S`, some large subset of `X` has
small difference set. We count popular differences twice, first in `S - S` and
then among those differences, rather than enumerating length-four paths. -/
theorem rich_graph {X Y S : Finset G} {N K : ℝ} (hn : 0 < N) (hk : 2 ≤ K)
    (hx : (X.card : ℝ) ≤ K*N) (hy : (Y.card : ℝ) ≤ K*N) (hs : (S.card : ℝ) ≤ K*N)
    (he : N^2/K ≤ (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ S).card : ℝ)) :
    ∃ A ⊆ X, N/K^200 ≤ (A.card : ℝ) ∧ (↑(A - A).card : ℝ) ≤ K^200 * N := by
  have hk₀ : 0 < K := by linarith
  have hk₁ : 1 ≤ K := by linarith
  let t := N / K^15
  let r := N / K^7
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < r := by unfold r; positivity
  let D := (X - X).filter fun d ↦ t ≤ ((reps S d).card : ℝ)
  have hD : (D.card : ℝ) ≤ K^17*N := by
    apply le_of_mul_le_mul_right _ ht
    calc
      _ ≤ (S.card : ℝ)^2 := popular_bound D S fun _ hd ↦ (mem_filter.mp hd).2
      _ ≤ (K*N)^2 := by gcongr
      _ = K^17*N * t := by unfold t; field_simp
  have hsize : (X.card : ℝ)^2 * t + Y.card * (8*r^2) <
      (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ S).card : ℝ) * r := by
    calc
      _ ≤ (K*N)^2 * t + K*N * (8*r^2) := by gcongr
      _ = 9 * (N^3 / K^13) := by unfold t r; field_simp; ring
      _ < K^5 * (N^3 / K^13) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact lt_of_lt_of_le (by norm_num : (9:ℝ) < 2^5) (pow_le_pow_left₀ (by norm_num) hk 5)
      _ = N^2/K * r := by unfold r; field_simp
      _ ≤ _ := by gcongr
  have hmiss (d : G) (hd : d ∈ X - X) (hd' : d ∉ D) : ((reps S d).card : ℝ) ≤ t :=
    le_of_not_gt fun h ↦ hd' (mem_filter.mpr ⟨hd, h.le⟩)
  obtain ⟨W, hwX, hw, hbad⟩ := dense_neighborhood X Y S D ht.le hr hmiss hsize
  obtain ⟨A, haW, ha, hdiff⟩ := prune_pairs W D (by linarith only [hw, hr]) hbad
  have hwr : r ≤ (W.card : ℝ) / 2 := by linarith only [hw, hr]
  refine ⟨A, haW.trans hwX, ?_, ?_⟩
  · refine le_trans ?_ (hwr.trans ha)
    unfold r
    gcongr
    norm_num
  · apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ (↑(A - A).card : ℝ) * (W.card / 2 : ℝ) := by gcongr
      _ ≤ (D.card : ℝ)^2 := hdiff
      _ ≤ (K^17*N)^2 := by gcongr
      _ = K^41*N * r := by unfold r; field_simp
      _ ≤ _ := by gcongr; norm_num

/-- Sumset variant of `rich_graph`, by Ruzsa's commutative triangle inequality. -/
theorem rich_graph_add {X Y S : Finset G} {N K : ℝ} (hn : 0 < N) (hk : 2 ≤ K)
    (hx : (X.card : ℝ) ≤ K*N) (hy : (Y.card : ℝ) ≤ K*N) (hs : (S.card : ℝ) ≤ K*N)
    (he : N^2/K ≤ (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ S).card : ℝ)) :
    ∃ A ⊆ X, N/K^200 ≤ (A.card : ℝ) ∧ (↑(A + A).card : ℝ) ≤ K^1000 * N := by
  obtain ⟨A, haX, ha, hd⟩ := rich_graph hn hk hx hy hs he
  have hk₀ : 0 < K := by linarith
  have hk₁ : 1 ≤ K := by linarith
  refine ⟨A, haX, ha, le_of_mul_le_mul_right ?_ (by positivity : 0 < N/K^200)⟩
  calc
    _ ≤ (↑(A + A).card : ℝ) * A.card := by gcongr
    _ ≤ (↑(A - A).card : ℝ) * (A - A).card := by
      exact_mod_cast ruzsa_triangle_inequality_add_sub_sub A A A
    _ ≤ K^200*N * (K^200*N) := by gcongr
    _ = K^600*N * (N/K^200) := by field_simp
    _ ≤ _ := by gcongr; norm_num

end Moat
