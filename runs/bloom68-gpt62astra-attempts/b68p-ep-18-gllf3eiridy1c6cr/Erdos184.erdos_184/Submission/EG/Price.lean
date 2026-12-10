import Submission.EG.Interface
import Submission.EG.Sparse
import Submission.EG.PriceBudget
import Submission.EG.PriceRates

/-! # From eventual dense steps to linear covers

Induct with budget `C * g n * n`. Dense nodes use the same unit price `C * g n`
for every smaller graph. At sparse nodes the two balanced children cost strictly
less per vertex, paying both for their overlap and for the long cycles.
-/

namespace EG
open Finset
namespace Price

private theorem edges_le_sq {V : Vs} {E : Ed} (hon : On V E) : E.card ≤ V.card^2 := by
  let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1,p.2)
  have h : E ⊆ (V ×ˢ V).image f := by
    intro e he
    induction e using Sym2.inductionOn with | _ x y =>
      obtain ⟨hx,hy,_⟩ := hon x y he
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  simpa only [card_product,pow_two] using (card_le_card h).trans card_image_le

private theorem le_unit {a C : ℕ} (ha : 2*a ≤ C) (n : ℕ) : (a : ℝ) ≤ C*g n := calc
  _ ≤ (C : ℝ)*(1/2) := by
    have h : 2*(a : ℝ) ≤ C := by exact_mod_cast ha
    linarith only [h]
  _ ≤ _ := mul_le_mul_of_nonneg_left (half_le_g n) (Nat.cast_nonneg _)

private theorem small_node {V : Vs} {E : Ed} {C n : ℕ} (hV : V.card = n) (hon : On V E)
    (hC : 2*n ≤ C) : RB E ((C : ℝ)*g n*n) := by
  have he : E.card ≤ n*n := by simpa only [hV,pow_two] using edges_le_sq hon
  refine ⟨E.card,covers_singles E,?_⟩
  exact (show (E.card : ℝ) ≤ (n : ℝ)*n by exact_mod_cast he).trans
    (mul_le_mul_of_nonneg_right (le_unit hC n) (Nat.cast_nonneg _))

private theorem sparse_node {V : Vs} {E : Ed} {n : ℕ} {C : ℝ} (hV : V.card = n)
    (hon : On V E) (hn : 2^20 ≤ n) (hC : 5000 ≤ C) (hs : E.card*(lg n)^4 < n^2)
    (ih : ∀ {W : Vs} {F : Ed}, W.card < n → On W F → RB F (C*g W.card*W.card)) :
    RB E (C*g n*n) := by
  have ht := threshold_pos hn
  obtain ⟨U,W,L,H,sp⟩ := Sparse.sparse_step hon ht
  have hmax := sp.four_fifths (by rw [hV]; exact bag_small ht)
  have hsum := sp.sum_le
  rw [hV] at hmax hsum
  have hm : max U.card W.card < n := by omega
  obtain ⟨l,hl,hlcost⟩ := ih ((le_max_left ..).trans_lt hm) sp.left_on
  obtain ⟨r,hr,hrcost⟩ := ih ((le_max_right ..).trans_lt hm) sp.right_on
  refine ⟨l+r+E.card/(threshold n + 1),?_,?_⟩
  · have cov := (hl.union hr sp.disjoint).union sp.covered disjoint_sdiff
    simpa only [union_sdiff_of_subset sp.subset] using cov
  · simp only [Nat.cast_add]
    exact (add_le_add (add_le_add hlcost hrcost) le_rfl).trans
      (budget_split hC (by omega) hsum hmax (bag_rate ht) (piece_rate hs))

end Price

open Price in
/-- An eventual dense step at any unit price above `c` suffices for a uniform
linear cover bound. No dense-step construction is assumed at small orders. -/
theorem linear_covers_of_dense {c : ℕ} (hdense : ∀ᶠ n : ℕ in Filter.atTop, DenseStepAt n c) :
    ∃ C : ℕ, ∀ (V : Vs) (E : Ed), On V E → Covers E (C * V.card) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hdense.and (Filter.eventually_ge_atTop (2^20 : ℕ)))
  let C := 2*(N+c) + 5000
  have hC : (5000 : ℝ) ≤ C := by exact_mod_cast (show 5000 ≤ C by dsimp [C]; omega)
  have hrec (n : ℕ) : ∀ {V : Vs} {E : Ed}, V.card = n → On V E → RB E ((C : ℝ)*g n*n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E hV hon
      by_cases hlarge : N ≤ n
      · obtain ⟨dense,hn⟩ := hN n hlarge
        have hchild : ∀ {W : Vs} {F : Ed}, W.card < n → On W F →
            RB F ((C : ℝ)*g W.card*W.card) := by
          intro W F hw hof
          exact ih W.card hw rfl hof
        by_cases hd : n^2 ≤ E.card*(lg n)^4
        · refine dense hV hon hd _ (le_unit (by dsimp [C]; omega) n) ?_
          intro W F hw hof
          obtain ⟨k,hk,hr⟩ := hchild hw hof
          exact ⟨k,hk,hr.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (g_mono hw.le) (Nat.cast_nonneg C)) (Nat.cast_nonneg _))⟩
        · exact sparse_node hV hon hn hC (lt_of_not_ge hd) hchild
      · exact small_node hV hon (by dsimp [C]; omega)
  refine ⟨C, fun V E hon => ?_⟩
  obtain ⟨k,hk,hr⟩ := hrec V.card rfl hon
  apply hk.mono
  have hunit : (C : ℝ)*g V.card ≤ C := by
    simpa using mul_le_mul_of_nonneg_left (g_le_one V.card) (Nat.cast_nonneg C)
  exact_mod_cast hr.trans (mul_le_mul_of_nonneg_right hunit (Nat.cast_nonneg V.card))

end EG
