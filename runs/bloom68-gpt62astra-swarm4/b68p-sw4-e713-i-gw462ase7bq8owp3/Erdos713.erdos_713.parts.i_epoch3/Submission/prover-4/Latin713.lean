import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A packing lemma for the characteristic-two partial Latin square argument

`separated_word_packing` is the random-column step.  The completed rows and the
words need only be functions.  Separation means any two distinct representatives
agree on at most `a` inputs.  Per word, at most `E` row-column pairs are holes
or fail the commutation identity.  If `2*b + a < |R|`, then

  `|W| * (|X| - E/b) ≤ |X|²`.

In the stability argument `|X|=m`, `|R|≥0.9*m`, `a≤0.3201*m`, `b=m/4`, and
`E≤(ε+60*τ)*m²`.  This file does not assume or prove a graph extremal result.
-/

namespace Erdos713.Latin

open Finset
open scoped BigOperators Classical

variable {X R W : Type*}

/-- A row is unusable for propagation of equality from column `x` by the word `w`
if its entry there was missing, or if the row and word fail to commute at `x`. -/
noncomputable def badRows [Fintype R] (p : R → X → X) (w : X → X)
    (filled : R → X → Prop) (x : X) : Finset R :=
  univ.filter fun i => ¬ (filled i x ∧ w (p i x) = p i (w x))

/-- The good representatives in a fixed column have different values there. -/
theorem eval_injOn [Fintype X] [Fintype R] [Fintype W]
    (p : R → X → X) (w : W → X → X) (filled : R → X → Prop)
    (hLatin : ∀ x i j, filled i x → filled j x → p i x = p j x → i = j)
    (a b : ℝ) (hroom : 2 * b + a < Fintype.card R)
    (hsep : ∀ u v, u ≠ v → ((univ.filter fun x => w u x = w v x).card : ℝ) ≤ a)
    (x : X) :
    Set.InjOn (fun u => w u x)
      (↑(univ.filter fun u => ((badRows p (w u) filled x).card : ℝ) ≤ b) : Set W) := by
  let B (u : W) := badRows p (w u) filled x
  intro u hub v hvb heq
  change w u x = w v x at heq
  have hu : ((B u).card : ℝ) ≤ b := (mem_filter.mp hub).2
  have hv : ((B v).card : ℝ) ≤ b := (mem_filter.mp hvb).2
  by_contra huv
  let D : Finset R := univ \ (B u ∪ B v)
  have both {i : R} (hi : i ∈ D) :
      filled i x ∧ w u (p i x) = p i (w u x) ∧ w v (p i x) = p i (w v x) := by
    have hnot : i ∉ B u ∪ B v := (mem_sdiff.mp hi).2
    have hnu : i ∉ B u := fun h => hnot (mem_union_left _ h)
    have hnv : i ∉ B v := fun h => hnot (mem_union_right _ h)
    have hgu : filled i x ∧ w u (p i x) = p i (w u x) := by
      simpa [B, badRows] using hnu
    have hgv : filled i x ∧ w v (p i x) = p i (w v x) := by
      simpa [B, badRows] using hnv
    exact ⟨hgu.1, hgu.2, hgv.2⟩
  have hD : D.card ≤ (univ.filter fun y => w u y = w v y).card := by
    apply card_le_card_of_injOn (fun i => p i x)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [(both hi).2.1, (both hi).2.2, heq]⟩
    · intro i hi j hj hij
      exact hLatin x i j (both hi).1 (both hj).1 hij
  have ht : D.card + (B u ∪ B v).card = Fintype.card R :=
    card_sdiff_add_card_eq_card (subset_univ _)
  have hut := card_union_le (B u) (B v)
  have hl : Fintype.card R ≤ D.card + (B u).card + (B v).card := by omega
  have hl' : (Fintype.card R : ℝ) ≤ (D.card : ℝ) + ((B u).card : ℝ) + ((B v).card : ℝ) := by
    exact_mod_cast hl
  have hD' : (D.card : ℝ) ≤ ((univ.filter fun y => w u y = w v y).card : ℝ) := by
    exact_mod_cast hD
  linarith [hsep u v huv]

/-- Double count good (representative,column) pairs.  The estimate is useful when
`E / b` is small compared to the column count; no uniform-in-column hole bound is needed. -/
theorem separated_word_packing [Fintype X] [Fintype R] [Fintype W]
    (p : R → X → X) (w : W → X → X) (filled : R → X → Prop)
    (hLatin : ∀ x i j, filled i x → filled j x → p i x = p j x → i = j)
    (a b E : ℝ) (hb : 0 < b) (hroom : 2 * b + a < Fintype.card R)
    (hsep : ∀ u v, u ≠ v → ((univ.filter fun x => w u x = w v x).card : ℝ) ≤ a)
    (herr : ∀ u, (∑ x, ((badRows p (w u) filled x).card : ℝ)) ≤ E) :
    (Fintype.card W : ℝ) * (Fintype.card X - E / b) ≤ (Fintype.card X : ℝ)^2 := by
  let good (u : W) (x : X) : Prop := ((badRows p (w u) filled x).card : ℝ) ≤ b
  have hc (u : W) : (Fintype.card X : ℝ) - E / b ≤ ((univ.filter (good u)).card : ℝ) := by
    let H := univ.filter fun x => ¬ good u x
    have hbad : (H.card : ℝ) * b ≤ E := calc
      _ = ∑ x ∈ H, b := by simp
      _ ≤ ∑ x ∈ H, ((badRows p (w u) filled x).card : ℝ) := by
        apply sum_le_sum
        intro x hx
        exact le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ ∑ x, ((badRows p (w u) filled x).card : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intros; positivity
      _ ≤ E := herr u
    have h := (le_div_iff₀ hb).mpr hbad
    have ht : (univ.filter (good u)).card + H.card = Fintype.card X :=
      card_filter_add_card_filter_not _
    have ht' : ((univ.filter (good u)).card : ℝ) + (H.card : ℝ) = (Fintype.card X : ℝ) := by
      exact_mod_cast ht
    linarith
  have hr (x : X) : (univ.filter (fun u => good u x)).card ≤ Fintype.card X :=
    card_le_card_of_injOn (fun u => w u x) (fun _ _ => mem_univ _)
      (eval_injOn p w filled hLatin a b hroom hsep x)
  have hdc : (∑ u, (univ.filter (good u)).card) = ∑ x, (univ.filter (fun u => good u x)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  calc
    _ = ∑ _u : W, ((Fintype.card X : ℝ) - E / b) := by simp [mul_sub]
    _ ≤ ∑ u, ((univ.filter (good u)).card : ℝ) := sum_le_sum (fun u _ => hc u)
    _ = ∑ x, ((univ.filter (fun u => good u x)).card : ℝ) := by exact_mod_cast hdc
    _ ≤ ∑ _x : X, (Fintype.card X : ℝ) := by
      apply sum_le_sum
      intro x _
      exact_mod_cast hr x
    _ = _ := by simp [pow_two]

end Erdos713.Latin
