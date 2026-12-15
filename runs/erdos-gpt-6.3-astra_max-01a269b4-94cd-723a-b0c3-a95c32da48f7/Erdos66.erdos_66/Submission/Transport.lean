import Submission.Carry
import Submission.Digits

/-! # Transport of coordinates across adjacent windows -/

namespace Erdos66.Book
open Finset

variable {B : Book} {q : Params} {a b : ℕ}

-- At a crossing the old section vanishes modulo the new prime, so the
-- old high coordinate determines the new digit.
private lemma same_new_of_high (h : B.Adjacent q a b) {x x' : ℤ}
    (hh : B.high a x = B.high a x') :
    B.Same (Ico (B.hi a) (B.hi b)) x x' := by
  intro i hi
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  have hc := (hl.trans_lt hu).ne'
  have hz (z : ℤ) : (B.sect a z : ZMod (B.D i)) = 0 := by
    rw [sect, Int.cast_sum]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [part_cross h hc hj', B.atom_mod _ _ _ (hj'.trans_le h.hi) hu, if_neg (hj'.trans_le hl).ne']
  rw [B.coord a x, B.coord a x', Int.cast_add, Int.cast_add, hz, hz, hh]

-- Below `hi a` the three sections combine digit by digit into the carries.
-- Only the two sections at `b` have terms beyond this cutoff.
private lemma high_delta (h : B.Aligned a b) (n x : ℤ) :
    (B.P b : ℤ) * B.high b (n-x) =
      (B.P b : ℤ) * B.high b n - (B.P a : ℤ) * B.high a x -
        (∑ i ∈ range (B.hi a), B.delta a b i n x) -
        ∑ i ∈ Ico (B.hi a) (B.hi b), (B.part b i (n-x) - B.part b i n) := by
  have hn := B.coord b n
  have hx := B.coord a x
  have hy := B.coord b (n-x)
  rw [sum_Ico_eq_sub _ h.hi]
  simp only [sect, delta, sum_add_distrib, sum_sub_distrib] at hn hx hy ⊢
  linear_combination hn - hx - hy

/-- The header, the retained coordinates of the first endpoint and the common
carries determine the missing coordinates of the second endpoint. -/
theorem transport {B : Book} {q : Params} {a b : ℕ} (h : B.Adjacent q a b) : B.Transport q a b := by
  constructor
  intro n n' x x' he hl hh hd
  simp only [header, Prod.mk.injEq, low_eq] at he hl
  obtain ⟨hnl, hnh, hlast⟩ := he
  have hyl := hnl.sdiff hl
  have hn : B.Same (Ico (B.hi a) (B.hi b)) n n' := by
    intro i hi
    have : i = B.hi b - 1 := by
      have := h.right
      rw [mem_Ico] at hi
      omega
    subst i
    exact ZMod.val_injective _ hlast
  have hy := hn.sdiff (same_new_of_high h hh)
  have hsub : B.active b \ B.common a b ⊆ Ico (B.hi a) (B.hi b) := by
    simp only [active, common, subset_iff, mem_sdiff, mem_Ico]
    omega
  refine ⟨?_, (B.low_eq _ _ _).mpr hyl, hy.mono hsub⟩
  apply mul_left_cancel₀ (Int.natCast_pos.mpr (B.P_pos b)).ne'
  rw [high_delta h.toAligned, high_delta h.toAligned, hnh, hh]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rcases lt_or_ge i (B.lo b) with hlt | hge
    · have hi' := mem_range.mpr hlt
      rw [delta, delta, B.part_same a i (hl i hi'), B.part_same b i (hyl i hi'),
        B.part_same b i (hnl i hi')]
    · exact hd i (mem_Ico.mpr ⟨hge, mem_range.mp hi⟩)
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [B.part_same b i (hy i hi), B.part_same b i (hn i hi)]

end Erdos66.Book
