import Submission.E101.Geometry.RankBillCount
import Submission.E101.Geometry.RankBillRect

/-! # The finite rank board, padded with constant counts and zero site bits -/

namespace E101
noncomputable section
open Finset RankBill

/-- The closed real rank rectangle corresponding to an unpadded integer window. -/
def RankBill.Rect.toRankRect (R : Rect) (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : RankRect :=
  ⟨R.xLo,R.xHi,R.yLo,R.yHi,Nat.cast_le.mpr hx,Nat.cast_le.mpr hy⟩

@[simp] theorem RankBill.Rect.mem_toRankRect {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi)
    {z : ℕ × ℕ} : ((z.1 : ℝ), (z.2 : ℝ)) ∈ (R.toRankRect hx hy).carrier ↔ z ∈ R.vertices := by
  simp only [RankRect.carrier, RankBill.Rect.toRankRect, Set.mem_prod, Set.mem_Icc, Nat.cast_le,
    RankBill.Rect.mem_vertices]

/-- A convenient explicit padded side for a population bound `n`. -/
def RankBill.paddedSide (n : ℕ) : ℕ := 2 ^ Nat.clog 2 (n+2)

theorem RankBill.paddedSide_bounds (n : ℕ) : n+2 ≤ paddedSide n ∧ paddedSide n < 2*(n+2) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n+2) (by omega)
  unfold paddedSide
  cases he : Nat.clog 2 (n+2) with
  | zero => simp; omega
  | succ e => rw [he] at hp; rw [pow_succ]; simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2)

namespace WireBank
variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- Address set for designated sites. Unlike the counts, the bits do **not**
replicate along a clamped edge. -/
def paddedSites (o : ℕ × ℕ) (sites : Finset (ℝ × ℝ)) : Finset (ℕ × ℕ) :=
  sites.image fun z => o + A.knotAddress B z

include gap in
theorem card_paddedSites (o : ℕ × ℕ) (sites : Finset (ℝ × ℝ))
    (hs : ∀ z ∈ sites, A.Hits z ∧ B.Hits z) : (A.paddedSites B o sites).card = sites.card := by
  apply card_image_of_injOn
  intro z hz z' hz' he
  exact A.knotAddress_injOn B gap (hs z hz) (hs z' hz') (add_left_cancel he)

theorem paddedSites_subset {o : ℕ × ℕ} {P : ℕ} (hx : o.1+n < P) (hy : o.2+m < P)
    (sites : Finset (ℝ × ℝ)) : A.paddedSites B o sites ⊆ (Rect.square 0 0 P).cells := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  have hi := (A.upperKnot z).isLt
  have hj := (B.upperKnot z).isLt
  simp only [Rect.mem_cells, Rect.square, zero_add, Prod.fst_add, Prod.snd_add, knotAddress]; omega

/-- Total forward bill on *all* cells of the padded square, including the last
row and column. `k+1` is the number of physical middle-bank wires. -/
theorem paddedCount_bill_le (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) (P : ℕ) :
    (Rect.square 0 0 P).mass (bill (A.paddedCount B gap C o)) ≤ 2*P*(k+1) :=
  mass_square_bill_le (A.monotone_paddedCount B gap C hAC hCB o) (A.paddedCount_le_size B gap C o) ..

/-- Product-of-ranges form, directly on the dyadic lower-left-corner board. -/
theorem paddedCount_bill_dyadic (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) (L : ℕ) :
    ∑ z ∈ range (2^L) ×ˢ range (2^L), bill (A.paddedCount B gap C o) z ≤ 2*(2^L)*(k+1) := by
  simpa [Rect.mass, Rect.cells, Rect.square, Nat.Ico_zero_eq_range] using
    A.paddedCount_bill_le B gap C hAC hCB o (2^L)

end WireBank
end
end E101
