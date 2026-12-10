import Submission.E101.Geometry.RankBillBoard
import Submission.E101.Geometry.RankBillOscillation

/-!
# Rank-board bills for the finite restart

* `WireBank.meetPoint_knotAddress` recovers a physical site from its integer
  address. `paddedCount_at_site` recovers its actual middle `countLE`.
* `WireBank.monotone_paddedCount`, `WireBank.paddedCount_bill_dyadic`: clamping
  preserves coordinatewise monotonicity, and the padded board pays `≤ 2 P n_C`.
* `RankBill.oscillation_on_rect`, `oscillation_near`, `short_oscillation`:
  half-open tile tests control differences of counts on **closed** rectangles.
* `WireBank.paddedCount_short_oscillation` uses a possibly larger tested bill
  (e.g. with extra wire-vertex tokens). `countLE_short_oscillation_of_sites`
  states the conclusion entirely at physical slow-fast sites.

`a` below is the southwest **tile address of `3S`**, `o` is the **unit address
of knot `(0,0)`**. Neither index is a physical wire label. There is no dyadic
restriction on the local argument, nor any bound on a single unit-cell cost.
-/

namespace E101.WireBank
noncomputable section
open RankBill

variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- Conversely, every unpadded pair of knots is an actual meeting of labels,
possibly one of several pairs of knots representing a tied height. -/
theorem hits_meetPoint_knots (i : Fin (n+1)) (j : Fin (m+1)) :
    let z := A.meetPoint B gap (i.val,j.val)
    A.Hits z ∧ B.Hits z := by
  intro z
  obtain ⟨ha,hb⟩ := (A.meetPoint_natCast_eq_iff B gap i j z).1 rfl
  obtain ⟨u,hu⟩ := A.exists_height_eq_Y i z.1
  obtain ⟨v,hv⟩ := B.exists_height_eq_Y j z.1
  exact ⟨⟨u,hu.trans ha⟩,v,hv.trans hb⟩

/-- In a port with a unique label through the site the recorded upper knot
is exactly that label's position in the sorted permutation. -/
theorem upperKnot_eq_rank_of_unique {z : ℝ × ℝ} {i : Fin (n+1)} (hi : A.height i z.1 = z.2)
    (hu : ∀ j, A.height j z.1 = z.2 → j = i) : A.upperKnot z = (A.labelAt z.1).symm i := by
  apply (A.labelAt z.1).injective
  rw [Equiv.apply_symm_apply]
  exact hu _ ((A.height_labelAt ..).trans (A.Y_upperKnot ⟨i,hi⟩))

/-- Count threshold at any meet, also when several middle labels tie. -/
theorem middleY_le_iff (r : ℝ × ℝ) (u : Fin (k+1)) :
    C.Y u (A.meetPoint B gap r).1 ≤ (A.meetPoint B gap r).2 ↔ u.val < A.middleCount B gap C r :=
  C.Y_le_iff ..

/-- The geometric input is just the ordered speed intervals. All other inputs
are integer window memberships, a distance test, and full aligned tile sums. -/
theorem paddedCount_short_oscillation (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o a : ℕ × ℕ)
    {q h : ℕ} (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U) {w : ℕ × ℕ → ℝ}
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h w U)
    (hw : ∀ z ∈ ((Rect.square a.1 a.2 (3*q)).scale h).cells,
      (bill (A.paddedCount B gap C o) z : ℝ) ≤ w z)
    {p s : ℕ × ℕ} (hp : p ∈ ((Rect.center a q).scale h).vertices)
    (hs : s ∈ ((Rect.center a q).scale h).vertices)
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ 3*h) :
    |(A.paddedCount B gap C o p : ℝ) - A.paddedCount B gap C o s| ≤ 10*U*h :=
  short_oscillation (A.monotone_paddedCount B gap C hAC hCB o) hq hh hU (ht.of_le hw) hp hs hd

/-- Short oscillation for the middle labels counted at two *actual physical*
slow-fast sites. No middle hit or tie hypothesis is needed. At a middle hit
`countLE_eq_upperKnot_add_one` identifies this count as a one-based rank. -/
theorem countLE_short_oscillation_of_sites (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o a : ℕ × ℕ)
    {q h : ℕ} (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U) {w : ℕ × ℕ → ℝ}
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h w U)
    (hw : ∀ z ∈ ((Rect.square a.1 a.2 (3*q)).scale h).cells,
      (bill (A.paddedCount B gap C o) z : ℝ) ≤ w z)
    {z z' : ℝ × ℝ} (hz : A.Hits z ∧ B.Hits z) (hz' : A.Hits z' ∧ B.Hits z')
    (hp : o + A.knotAddress B z ∈ ((Rect.center a q).scale h).vertices)
    (hs : o + A.knotAddress B z' ∈ ((Rect.center a q).scale h).vertices)
    (hd : let p := o + A.knotAddress B z
          let s := o + A.knotAddress B z'
          max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ 3*h) :
    |(C.countLE z.1 z.2 : ℝ) - C.countLE z'.1 z'.2| ≤ 10*U*h := by
  have H := A.paddedCount_short_oscillation B gap C hAC hCB o a hq hh hU ht hw hp hs hd
  rwa [A.paddedCount_at_site B gap C o hz.1 hz.2, A.paddedCount_at_site B gap C o hz'.1 hz'.2] at H

end
end E101.WireBank
