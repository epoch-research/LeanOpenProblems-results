import Submission.E101.Bridge.LocalCover

/-! # A second grid can cross the first grid

An origin-centered first crop of physical side `n` fits in a deterministic
second index square. Its total tiled area is at most `25 n²` as soon as
`n ≥ s₂`; no divisibility or alignment of the sides is imposed. -/
namespace E101.Bridge.Local
open Camera Process Weld MeasureTheory Filter Finset
open scoped Classical
noncomputable section

def coverRadius (n s : ℕ) := ⌈(n:ℝ)/s⌉₊

theorem cover_area {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) :
    (s:ℝ)^2 * (square (0,0) (coverRadius n s)).card ≤ 25*(n:ℝ)^2 := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have le : ((coverRadius n s):ℝ)*s ≤ (n:ℝ)+s := by
    have ceil := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le)).le pos.le
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at ceil; exact ceil
  have scaled : (2*(coverRadius n s:ℝ)+1)*s ≤ 5*(n:ℝ) := by linarith [Nat.cast_le (α := ℝ) |>.mpr hn]
  rw [card_square]; push_cast; nlinarith only [mul_self_le_mul_self (by positivity) scaled]

theorem first_inside_second (x : Code) {t s : ℕ} (ht : 0 < t) (hs : 0 < s) (R : ℕ) :
    (square (0,0) R).biUnion (fun u => rows t u x) ⊆
    (square (0,0) (coverRadius (side t R) s)).biUnion (fun u => rows s u x) := by
  intro p hp; obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  obtain ⟨live,eqn⟩ := (mem_rows ht u x p).mp hp
  let n := side t R; let K := coverRadius n s
  have bound := within ht (eqn ▸ hu : addr t (x.pos p) ∈ square (0,0) R)
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have size : (n:ℝ)/s ≤ K := Nat.le_ceil _
  have axis {r : ℝ} (h : |r| ≤ n) : (0:ℤ)-K ≤ ⌊r/s⌋ ∧ ⌊r/s⌋ ≤ (0:ℤ)+K := by
    have l := (div_le_div_of_nonneg_right (abs_le.mp h).2 pos.le).trans size
    have b : -(K:ℝ) ≤ r/s := by have := div_le_div_of_nonneg_right (abs_le.mp h).1 pos.le; rw [neg_div] at this; linarith
    exact ⟨Int.le_floor.mpr (by simpa using b),Int.cast_le (R := ℝ) |>.mp (by simpa using (Int.floor_le _).trans l)⟩
  have addr : addr s (x.pos p) ∈ square (0,0) K := by
    exact mem_square.mpr ⟨axis (by simpa using bound.1),axis (by simpa using bound.2)⟩
  exact mem_biUnion.mpr ⟨_,addr,(mem_rows hs _ _ _).mpr ⟨live,rfl⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ}
namespace Data

/-- On this one event the miss plus the maximum load charge for `places`
exceptional slices per second tile is small in units of the **first** crop
area. The rows to be retained by a first weld may be chosen on this event. -/
theorem second_event (d : Data L A a B ε β s) {t R : ℕ} (ht : 0 < t) (big : s ≤ side t R) (places : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) :
    let n := side t R
    let H := square (0,0) (coverRadius n s)
    ∃ E : Set Ω, MeasurableSet E ∧ 1-β/γ ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E → d.At z ∧
      (square (0,0) R).biUnion (fun u => rows t u (X z)) ⊆ d.miss H z ∪ (d.goodTiles H z).biUnion (fun u => rows s u (X z)) ∧
      ((d.miss H z).card:ℝ) + (d.goodTiles H z).card * ((places:ℝ)*d.b*s) ≤ 25*(γ+places*ε)*(n:ℝ)^2 := by
  intro n H; obtain ⟨E,mE,pE,hE⟩ := d.cover_event H hγ hβ
  refine ⟨E,mE,pE,?_⟩; filter_upwards [hE] with z pass h
  obtain ⟨hz,miss⟩ := pass h
  refine ⟨hz,(first_inside_second _ ht d.hs R).trans (d.covered H z),?_⟩
  have sPos : (0:ℝ) < s := Nat.cast_pos.mpr d.hs
  have ePos : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) d.b).trans d.few) sPos
  have coeff : 0 ≤ γ+places*ε := add_nonneg hγ.le (mul_nonneg (Nat.cast_nonneg _) ePos)
  have cells : ((d.goodTiles H z).card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_filter_le ..)
  have price : (places:ℝ)*d.b*s ≤ (places:ℝ)*ε*s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg (α := ℝ) places)) sPos.le]
  have area := cover_area d.hs big
  change (s:ℝ)^2 * H.card ≤ 25*(n:ℝ)^2 at area
  linarith only [miss,mul_le_mul cells price (by positivity) (Nat.cast_nonneg (α := ℝ) H.card),mul_le_mul_of_nonneg_left area coeff]

end Data
end
end E101.Bridge.Local
