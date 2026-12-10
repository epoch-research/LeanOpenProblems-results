import Submission.Proof713.Latin713.Basic
import Submission.Proof713.Latin713.CTransport

/-! Approximate closure of the rows. The estimate is uniform in the left factor:
by padding the row labels and completing each column, there is no need to
remove any rows in `row_prune`. -/

namespace Erdos713.Latin
open Finset
open scoped BigOperators Classical

namespace RowClosure.Columns

variable {X : Type*} [Fintype X] [Nonempty X] {θ : ℝ} {R : RowSystem X θ}

/-- Markov's inequality for the unmatched rows. Original rows each have at
least one padded label, and the candidate is always an actual row of `R.S`. -/
lemma bad_mass (C : Columns R) (hθ0 : 0 ≤ θ) (p : Equiv.Perm X) (hp : p ∈ R.S)
    {e : ℝ} (he : 0 ≤ e) :
    e * ((R.S \ matchingRows R.S p e).card : ℝ) / Fintype.card X ≤ 19 * θ := by
  let M := matchingRows R.S p e
  let B := univ.filter fun i : X => C.perm i ∉ M
  have cover : R.S \ M ⊆ B.image C.perm := by
    intro s hs
    obtain ⟨hsS, hsM⟩ := mem_sdiff.mp hs
    let a : ↥R.S := ⟨s, hsS⟩
    have ha : C.perm (C.label a) = s := congrArg Subtype.val (C.row_label a)
    exact mem_image.mpr ⟨C.label a, mem_filter.mpr ⟨mem_univ _, ha ▸ hsM⟩, ha⟩
  have card_bd : (R.S \ M).card ≤ B.card := (card_le_card cover).trans card_image_le
  have per (x i : X) : e * flag (C.perm i ∉ M) ≤ hd (p * C.perm i) (C.perm (C.relabel p x i)) := by
    by_cases hb : C.perm i ∉ M
    · rw [flag, if_pos hb, mul_one]
      apply le_of_lt; apply lt_of_not_ge; intro h
      exact hb (mem_filter.mpr ⟨(C.row i).property, C.perm (C.relabel p x i),
        (C.row (C.relabel p x i)).property, h⟩)
    · rw [flag, if_neg hb, mul_zero]; apply hd_nonneg
  have havg := avg_mono fun x => avg_mono (per x)
  rw [Fintype.expect_const] at havg
  calc
    _ = e * (((R.S \ M).card : ℝ) / Fintype.card X) := mul_div_assoc _ _ _
    _ ≤ e * ((B.card : ℝ) / Fintype.card X) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast card_bd) (by positivity)) he
    _ = e * 𝔼 i, flag (C.perm i ∉ M) := by rw [avg_flag]
    _ = 𝔼 i, (e * flag (C.perm i ∉ M)) := mul_expect _ _ _
    _ ≤ 𝔼 x, 𝔼 i, hd (p * C.perm i) (C.perm (C.relabel p x i)) := havg
    _ ≤ 19 * θ := C.mean_match hθ0 p hp

end RowClosure.Columns

/-- In fact every left factor already matches at least 99% of all the rows. -/
theorem row_matching_full {X : Type*} [Fintype X] [Nonempty X] {θ : ℝ}
    (R : RowSystem X θ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / (10^16 : ℝ))
    (p : Equiv.Perm X) (hp : p ∈ R.S) :
    99 * R.S.card ≤ 100 * (matchingRows R.S p (1/1000)).card := by
  let M := matchingRows R.S p (1/1000)
  obtain ⟨C⟩ := RowClosure.columns_exist R ⟨p, hp⟩
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm := C.bad_mass hθ0 p hp (show 0 ≤ (1/1000 : ℝ) by norm_num)
  rw [div_le_iff₀ hn] at hm
  change (1/1000 : ℝ) * (R.S \ M).card ≤ (19 * θ) * Fintype.card X at hm
  have hsum : (R.S \ M).card + M.card = R.S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hsum' : ((R.S \ M).card : ℝ) + M.card = R.S.card := by exact_mod_cast hsum
  have hθn := mul_le_mul_of_nonneg_right hθ hn.le
  have bound : 99 * (R.S.card : ℝ) ≤ 100 * M.card := by
    linarith only [hm, hsum', R.size_lo, hθn, hn]
  exact_mod_cast bound

/-- Prune to a uniformly approximately closed row system, retaining at least
99% of the rows. The uniform estimate above allows the witness `R.S` itself. -/
theorem row_prune {X : Type*} [Fintype X] [Nonempty X] {θ : ℝ}
    (R : RowSystem X θ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / (10^16 : ℝ)) :
    ∃ S' ⊆ R.S, 99 * R.S.card ≤ 100 * S'.card ∧
      ∀ p ∈ S', 99 * S'.card ≤ 100 * (matchingRows S' p (1/1000)).card := by
  exact ⟨R.S, Subset.rfl, by omega, row_matching_full R hθ0 hθ⟩

end Erdos713.Latin
