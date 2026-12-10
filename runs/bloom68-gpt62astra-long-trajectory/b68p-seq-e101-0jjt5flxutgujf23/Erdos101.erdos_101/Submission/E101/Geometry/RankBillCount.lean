import Submission.E101.Geometry.RankAreaBasic

/-!
# Integer addresses and the middle count

The point of a rank pair is `WireBank.meetPoint` (time, *slow* quantile height).
Quantile knots are zero-based, whereas the number of middle labels at or below a
site is one-based there. We use the **last** occupied knot at a tie. This gives
an address to a physical site without making any general-position assumption;
it does not assert that different rank addresses always give different points.
-/

namespace E101
noncomputable section
open Finset

namespace WireBank

variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- At least one *physical label* has this height. -/
def Hits (z : ℝ × ℝ) : Prop := ∃ i, A.height i z.1 = z.2

theorem countLE_le_size (t y : ℝ) : A.countLE t y ≤ n + 1 := by
  simpa [countLE] using (card_le_card (filter_subset (fun i => A.height i t ≤ y) univ))

theorem countLT_lt_countLE_of_hits {z : ℝ × ℝ} (hz : A.Hits z) :
    A.countLT z.1 z.2 < A.countLE z.1 z.2 := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := A.exists_Y_eq_height i z.1
  obtain ⟨hl, hu⟩ := (A.Y_eq_iff j z.1 z.2).1 (hj.trans hi)
  exact hl.trans_lt hu

/-- Last zero-based rank at a site, with a totalized value also off the wires. -/
def upperKnot (z : ℝ × ℝ) : Fin (n+1) :=
  ⟨A.countLE z.1 z.2 - 1, by have := A.countLE_le_size z.1 z.2; omega⟩

theorem countLE_eq_upperKnot_add_one {z : ℝ × ℝ} (hz : A.Hits z) :
    A.countLE z.1 z.2 = (A.upperKnot z).val + 1 := by
  have := A.countLT_lt_countLE_of_hits hz
  simp only [upperKnot]; omega

theorem Y_upperKnot {z : ℝ × ℝ} (hz : A.Hits z) : A.Y (A.upperKnot z) z.1 = z.2 := by
  apply (A.Y_eq_iff ..).2
  have := A.countLT_lt_countLE_of_hits hz
  simp only [upperKnot]; omega

/-- Unpadded (slow,fast) integer address of a physical meeting, independent of
which of several tied wire labels was reported. -/
def knotAddress (z : ℝ × ℝ) : ℕ × ℕ := ((A.upperKnot z).val, (B.upperKnot z).val)

theorem meetPoint_knotAddress {z : ℝ × ℝ} (ha : A.Hits z) (hb : B.Hits z) :
    A.meetPoint B gap ((A.knotAddress B z).1, (A.knotAddress B z).2) = z :=
  (A.meetPoint_natCast_eq_iff B gap _ _ _).2 ⟨A.Y_upperKnot ha, B.Y_upperKnot hb⟩

include gap in
theorem knotAddress_injOn : Set.InjOn (A.knotAddress B) {z | A.Hits z ∧ B.Hits z} := by
  intro z hz z' hz' he
  rw [← A.meetPoint_knotAddress B gap hz.1 hz.2, he, A.meetPoint_knotAddress B gap hz'.1 hz'.2]

include gap in
/-- A bit at each designated address counts actual sites with no multiplicity loss. -/
theorem card_knotAddress_image (sites : Finset (ℝ × ℝ))
    (hs : ∀ z ∈ sites, A.Hits z ∧ B.Hits z) : (sites.image (A.knotAddress B)).card = sites.card :=
  card_image_of_injOn ((A.knotAddress_injOn B gap).mono (fun z hz => hs z hz))

/-- Count physical middle-bank labels weakly below the common height. -/
def middleCount (r : ℝ × ℝ) : ℕ :=
  C.countLE (A.meetPoint B gap r).1 (A.meetPoint B gap r).2

theorem middleCount_le_size (r : ℝ × ℝ) : A.middleCount B gap C r ≤ k+1 := C.countLE_le_size ..

theorem middleCount_at_site {z : ℝ × ℝ} (ha : A.Hits z) (hb : B.Hits z) (hc : C.Hits z) :
    A.middleCount B gap C ((A.knotAddress B z).1, (A.knotAddress B z).2) =
      (C.upperKnot z).val + 1 := by
  rw [middleCount, A.meetPoint_knotAddress B gap ha hb, C.countLE_eq_upperKnot_add_one hc]

private theorem countLE_mono_of_labels {s t u v : ℝ}
    (h : ∀ i, C.height i s ≤ u → C.height i t ≤ v) : C.countLE s u ≤ C.countLE t v :=
  card_le_card (monotone_filter_right _ fun i _ hi => h i hi)

/-- Moving forwards along the fixed fast quantile, no label initially below it is lost. -/
theorem monotone_middleCount_left (hCB : cHi ≤ bLo) (y : ℝ) :
    Monotone (fun x => A.middleCount B gap C (x,y)) := by
  intro x x' hx
  have ht := A.monotone_meetTime_left B gap y hx
  simp only [middleCount]
  rw [← A.realY_meetPoint_right B gap (x,y), ← A.realY_meetPoint_right B gap (x',y)]
  apply countLE_mono_of_labels
  intro i hi
  have hc := (C.height_secant i ht).2
  have hb := (B.realY_secant y ht).1
  have hs := mul_le_mul_of_nonneg_right hCB (sub_nonneg.mpr ht)
  simp only [meetPoint_fst] at *
  linarith only [hc, hb, hs, hi]

/-- Moving *backwards* along the fixed slow quantile has the same effect. -/
theorem monotone_middleCount_right (hAC : aHi ≤ cLo) (x : ℝ) :
    Monotone (fun y => A.middleCount B gap C (x,y)) := by
  intro y y' hy
  have ht := A.antitone_meetTime_right B gap x hy
  apply countLE_mono_of_labels
  intro i hi
  have hc := (C.height_secant i ht).1
  have ha := (A.realY_secant x ht).2
  have hs := mul_le_mul_of_nonneg_right hAC (sub_nonneg.mpr ht)
  change C.height i (A.meetTime B gap x y) ≤ A.realY x (A.meetTime B gap x y) at hi
  change C.height i (A.meetTime B gap x y') ≤ A.realY x (A.meetTime B gap x y')
  linarith only [hc, ha, hs, hi]

/-- Product order, *not* the time order: increasing both ranks increases the count. -/
theorem monotone_middleCount (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) :
    Monotone (A.middleCount B gap C) := fun r r' h =>
  (A.monotone_middleCount_left B gap C hCB r.2 h.1).trans
    (A.monotone_middleCount_right B gap C hAC r'.1 h.2)

end WireBank

namespace RankBill

/-- Put knot zero at `origin`. Below the knots use knot zero; above them use knot `n`. -/
def clampRank (n origin x : ℕ) : Fin (n+1) :=
  ⟨min (x-origin) n, Nat.lt_succ_of_le (min_le_right ..)⟩

theorem monotone_clampRank (n origin : ℕ) : Monotone (clampRank n origin) :=
  fun _ _ h => min_le_min_right _ (Nat.sub_le_sub_right h origin)

@[simp] theorem clampRank_knot (origin : ℕ) {n : ℕ} (i : Fin (n+1)) :
    clampRank n origin (origin+i.val) = i := by
  apply Fin.ext; simp [clampRank, min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem clampRank_of_le {n o x : ℕ} (hx : x ≤ o) : clampRank n o x = 0 := by
  apply Fin.ext; simp [clampRank, Nat.sub_eq_zero_of_le hx]

theorem clampRank_of_last_le {n o x : ℕ} (hx : o+n ≤ x) : clampRank n o x = Fin.last n := by
  apply Fin.ext; simp [clampRank, min_eq_right (show n ≤ x-o by omega)]

end RankBill

namespace WireBank
open RankBill
variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- The clamped count on all lower-left-corner addresses. Taking `o=(1,1)`
implements the one-based board of the audit; `(0,0)` keeps Quantile's convention.
The same function gives the value at the extra endpoint of a final forward edge. -/
def paddedCount (o z : ℕ × ℕ) : ℕ :=
  A.middleCount B gap C ((clampRank n o.1 z.1).val, (clampRank m o.2 z.2).val)

theorem monotone_paddedCount (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) :
    Monotone (A.paddedCount B gap C o) := by
  intro z z' hz
  apply A.monotone_middleCount B gap C hAC hCB
  constructor
  · exact Nat.cast_le.mpr (monotone_clampRank n o.1 hz.1)
  · exact Nat.cast_le.mpr (monotone_clampRank m o.2 hz.2)

theorem paddedCount_le_size (o z : ℕ × ℕ) : A.paddedCount B gap C o z ≤ k+1 :=
  A.middleCount_le_size B gap C _

@[simp] theorem paddedCount_knot (o : ℕ × ℕ) (i : Fin (n+1)) (j : Fin (m+1)) :
    A.paddedCount B gap C o (o.1+i.val, o.2+j.val) =
      C.countLE (A.meetTime B gap i.val j.val) (A.Y i (A.meetTime B gap i.val j.val)) := by
  simp [paddedCount, middleCount, meetPoint]

theorem paddedCount_at_site (o : ℕ × ℕ) {z : ℝ × ℝ} (ha : A.Hits z) (hb : B.Hits z) :
    A.paddedCount B gap C o (o + A.knotAddress B z) = C.countLE z.1 z.2 := by
  simp only [paddedCount, Prod.fst_add, Prod.snd_add, knotAddress, clampRank_knot, middleCount]
  rw [show A.meetPoint B gap ((A.upperKnot z).val, (B.upperKnot z).val) = z from
    A.meetPoint_knotAddress B gap ha hb]

end WireBank
end
end E101
