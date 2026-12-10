import Submission.E773.WeylDiff

/-!
# Three interval slices of a bivariate quadratic wave

A large sum on a finite subset of the integer box has a large fiber in each of the
horizontal, vertical, and diagonal directions. If all those fibers are intervals,
`sliceInverse_of_intervalLaw` transfers a one-dimensional inverse estimate to all five
nonconstant coefficients with one denominator. The interval estimate is an argument.
-/

noncomputable section

namespace E773.Weyl25

open Finset
open scoped BigOperators

inductive Dir | horiz | vert | diag

/-- In direction `d`, `t` specifies the line and `n` parametrizes the line. -/
def Dir.pt : Dir → ℤ → ℤ → ℤ × ℤ
  | .horiz, t, n => (n, t)
  | .vert, t, n => (t, n)
  | .diag, t, n => (n, n + t)

/-- All three families of integer line sections are intervals (possibly empty). -/
def sliceIntervals (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ (d : Dir) (t : ℤ), ∃ lo hi : ℤ, ∀ n : ℤ, d.pt t n ∈ S ↔ n ∈ Icc lo hi

/-- A quadratic exponential wave in the two ambient coordinates. -/
def wave (A B C F G H : ℝ) (w : ℤ × ℤ) : ℂ :=
  E (A * (w.1 : ℝ) ^ 2 + B * w.1 * w.2 + C * (w.2 : ℝ) ^ 2 + F * w.1 + G * w.2 + H)

/-- The one-dimensional inverse estimate needed on each selected interval. -/
def IntervalLaw : Prop := ∀ {X K : ℕ} {lo hi : ℤ} {a b c : ℝ},
  8 ≤ K → K ^ 8 ≤ X → (Icc lo hi).card ≤ X → (∀ n ∈ Icc lo hi, |n| ≤ (X : ℤ)) →
  (X : ℝ) ≤ (K : ℝ) * ‖∑ n ∈ Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n + c)‖ →
  ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 4 ∧
    (∃ z : ℤ, |(q : ℝ) * a - z| * (X : ℝ) ^ 2 ≤ (K : ℝ) ^ 13) ∧
    (∃ z : ℤ, |(q : ℝ) * b - z| * (X : ℝ) ≤ (K : ℝ) ^ 16)

/-- Closeness to an integer, with a multiplicative scale on the error. -/
def Near (q : ℕ) (θ scale budget : ℝ) : Prop :=
  ∃ z : ℤ, |(q : ℝ) * θ - z| * scale ≤ budget

/-- Line coordinate transverse to the direction. -/
def Dir.offset : Dir → ℤ × ℤ → ℤ
  | .horiz, w => w.2
  | .vert, w => w.1
  | .diag, w => w.2 - w.1

/-- Coordinate along a line. -/
def Dir.param : Dir → ℤ × ℤ → ℤ
  | .horiz, w => w.1
  | .vert, w => w.2
  | .diag, w => w.1

@[simp] lemma Dir.offset_pt (d : Dir) (t n : ℤ) : d.offset (d.pt t n) = t := by
  cases d <;> simp [Dir.pt, Dir.offset]

@[simp] lemma Dir.param_pt (d : Dir) (t n : ℤ) : d.param (d.pt t n) = n := by
  cases d <;> rfl

@[simp] lemma Dir.pt_offset_param (d : Dir) (w : ℤ × ℤ) : d.pt (d.offset w) (d.param w) = w := by
  rcases w with ⟨x, y⟩
  cases d <;> simp [Dir.pt, Dir.offset, Dir.param]

private lemma Dir.abs_offset_le (d : Dir) {w : ℤ × ℤ} {X : ℕ}
    (hw : |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) : |d.offset w| ≤ 2 * (X : ℤ) := by
  cases d with
  | horiz => change |w.2| ≤ _; omega
  | vert => change |w.1| ≤ _; omega
  | diag => exact (abs_sub ..).trans (by omega)

private lemma Dir.abs_param_le (d : Dir) {w : ℤ × ℤ} {X : ℕ}
    (hw : |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) : |d.param w| ≤ (X : ℤ) := by
  cases d with
  | horiz | diag => exact hw.1
  | vert => exact hw.2

/-- Grouping by parallel lines, for arbitrary complex weights. The factor `5*X`
accounts also for the diagonal offsets, which lie between `-2*X` and `2*X`. -/
theorem exists_large_slice {S : Finset (ℤ × ℤ)} {X K : ℕ} {f : ℤ × ℤ → ℂ}
    (hX : 0 < X) (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ))
    (hconv : sliceIntervals S) (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, f w‖) (d : Dir) :
    ∃ t lo hi : ℤ, |t| ≤ 2 * (X : ℤ) ∧ (∀ n, d.pt t n ∈ S ↔ n ∈ Icc lo hi) ∧
      (Icc lo hi).card ≤ 5 * X ∧ (∀ n ∈ Icc lo hi, |n| ≤ (X : ℤ)) ∧
      5 * (X : ℝ) ≤ 25 * (K : ℝ) * ‖∑ n ∈ Icc lo hi, f (d.pt t n)‖ := by
  classical
  let T := Icc (-(2 * (X : ℤ))) (2 * (X : ℤ))
  let W (t : ℤ) := ∑ w ∈ S with d.offset w = t, f w
  have maps : ∀ w ∈ S, d.offset w ∈ T := fun w hw =>
    mem_Icc.mpr (abs_le.mp (d.abs_offset_le (hbox w hw)))
  have groupSum : ∑ u ∈ T, W u = ∑ w ∈ S, f w := sum_fiberwise_of_maps_to maps f
  have hT : T.Nonempty := ⟨0, mem_Icc.mpr (by omega)⟩
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun u => ‖W u‖) hT
  have hcard : T.card ≤ 5 * X := by
    rw [Int.card_Icc, Int.toNat_le]; omega
  have hmass : (X : ℝ) ^ 2 ≤ K * ((5 * (X : ℝ)) * ‖W t‖) := calc
    _ ≤ K * ‖∑ u ∈ T, W u‖ := groupSum.symm ▸ hbig
    _ ≤ K * ∑ u ∈ T, ‖W u‖ := mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ K * ((T.card : ℝ) * ‖W t‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul T _ _ hmax
    _ ≤ _ := by gcongr; exact_mod_cast hcard
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hlarge : (X : ℝ) ≤ 5 * (K : ℝ) * ‖W t‖ := (mul_le_mul_iff_left₀ hx).mp (by
    linarith only [hmass])
  obtain ⟨lo, hi, hI⟩ := hconv d t
  have hcoord (n : ℤ) (hn : n ∈ Icc lo hi) : |n| ≤ (X : ℤ) := by
    simpa only [Dir.param_pt] using d.abs_param_le (hbox _ ((hI n).mpr hn))
  have hsub : Icc lo hi ⊆ Icc (-(X : ℤ)) (X : ℤ) := fun n hn => mem_Icc.mpr (abs_le.mp (hcoord n hn))
  have hfib {w : ℤ × ℤ} (hw : w ∈ S.filter (fun p => d.offset p = t)) :
      d.pt t (d.param w) = w := by rw [← (mem_filter.mp hw).2, Dir.pt_offset_param]
  have hline : W t = ∑ n ∈ Icc lo hi, f (d.pt t n) := by
    refine sum_nbij' d.param (d.pt t) ?_ ?_ (fun _ hw => hfib hw) (fun n _ => d.param_pt t n) ?_
    · intro w hw
      exact (hI _).mp ((hfib hw).symm ▸ (mem_filter.mp hw).1)
    · intro n hn
      exact mem_filter.mpr ⟨(hI n).mpr hn, d.offset_pt t n⟩
    · intro w hw
      exact congrArg f (hfib hw).symm
  refine ⟨t, lo, hi, abs_le.mpr (mem_Icc.mp ht), hI, (card_le_card hsub).trans ?_, hcoord, ?_⟩
  · rw [Int.card_Icc, Int.toNat_le]; omega
  · rw [← hline]; linarith only [hlarge]

/-- Decrease the scale and/or increase the allowed error. -/
lemma Near.weaken {q : ℕ} {θ s s' D D' : ℝ} (h : Near q θ s D) (hs : s' ≤ s) (hD : D ≤ D') :
    Near q θ s' D' := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (hz.trans hD)⟩

/-- Pass to a multiple of a denominator. -/
lemma Near.amplify {q : ℕ} {θ s D : ℝ} (h : Near q θ s D) (m : ℕ) :
    Near (m * q) θ s ((m : ℝ) * D) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(m : ℤ) * z, ?_⟩
  push_cast
  rw [show (m : ℝ) * q * θ - m * z = m * ((q : ℝ) * θ - z) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg m), mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m)

/-- Subtract two approximations at the same denominator and scale. -/
lemma Near.sub {q : ℕ} {θ φ s D D' : ℝ} (h : Near q θ s D) (h' : Near q φ s D')
    (hs : 0 ≤ s) : Near q (θ - φ) s (D + D') := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := h'
  refine ⟨z - w, ?_⟩
  rw [Int.cast_sub, show (q : ℝ) * (θ - φ) - (z - w) = (q * θ - z) - (q * φ - w) by ring]
  calc
    _ ≤ (|q * θ - z| + |q * φ - w|) * s := mul_le_mul_of_nonneg_right (abs_sub ..) hs
    _ ≤ _ := by rw [add_mul]; exact add_le_add hz hw

/-- Multiplying a quadratic-scale coefficient by the offset costs one power of the scale. -/
private lemma Near.mul_offset {q : ℕ} {θ X D : ℝ} {t : ℤ} (h : Near q θ (X ^ 2) D)
    (ht : |(t : ℝ)| ≤ 2 * X) (hX : 0 ≤ X) : Near q (θ * t) X (2 * D) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * t, ?_⟩
  rw [Int.cast_mul, show (q : ℝ) * (θ * t) - z * t = (q * θ - z) * t by ring, abs_mul]
  calc
    _ ≤ |q * θ - z| * (2 * X) * X := by gcongr
    _ = 2 * (|q * θ - z| * X ^ 2) := by ring
    _ ≤ _ := by linarith only [hz]

/- The coefficients of the one-variable restrictions. The diagonal is `y = x+t`,
so its leading coefficient is `A+B+C`, with no factor of two on `B`. -/
private def Dir.lead (d : Dir) (A B C : ℝ) : ℝ :=
  match d with
  | .horiz => A
  | .vert => C
  | .diag => A + B + C

private def Dir.lin (d : Dir) (B C F G : ℝ) (t : ℤ) : ℝ :=
  match d with
  | .horiz => B * t + F
  | .vert => B * t + G
  | .diag => B * t + 2 * C * t + F + G

private def Dir.constTerm (d : Dir) (A C F G H : ℝ) (t : ℤ) : ℝ :=
  match d with
  | .horiz | .diag => C * (t : ℝ) ^ 2 + G * t + H
  | .vert => A * (t : ℝ) ^ 2 + F * t + H

private lemma wave_pt (d : Dir) (A B C F G H : ℝ) (t n : ℤ) :
    wave A B C F G H (d.pt t n) = E (d.lead A B C * (n : ℝ) ^ 2 +
      d.lin B C F G t * n + d.constTerm A C F G H t) := by
  cases d <;> apply congrArg E <;> simp only [Dir.pt, Dir.lead, Dir.lin, Dir.constTerm,
    Int.cast_add] <;> ring

private lemma near_on_some_slice (inv : IntervalLaw) {X K : ℕ} {S : Finset (ℤ × ℤ)}
    {A B C F G H : ℝ} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, wave A B C F G H w‖) (d : Dir) :
    ∃ t : ℤ, |(t : ℝ)| ≤ 2 * X ∧ ∃ r : ℕ, 0 < r ∧ r ≤ K ^ 12 ∧
      Near r (d.lead A B C) ((X : ℝ) ^ 2) ((K : ℝ) ^ 48) ∧
      Near r (d.lin B C F G t) (X : ℝ) ((K : ℝ) ^ 48) := by
  have hXpos : 0 < X := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < K)) hX
  obtain ⟨t, lo, hi, ht, _, hc, hn, hsum⟩ := exists_large_slice hXpos hbox hconv hbig d
  simp_rw [wave_pt] at hsum
  have hk : 25 * K ≤ K ^ 3 := calc
    _ ≤ K ^ 2 * K := Nat.mul_le_mul_right _ ((by decide : 25 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left hK _))
    _ = _ := by ring
  have hp (e : ℕ) : (25 * K) ^ e ≤ K ^ (3 * e) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hk _
  have hcoord (n : ℤ) (h : n ∈ Icc lo hi) : |n| ≤ ((5 * X : ℕ) : ℤ) := by
    have := hn n h; omega
  obtain ⟨r, hr, hr', ha, hb⟩ := inv (K := 25 * K) (X := 5 * X) (by omega)
    ((hp 8).trans (hX.trans (by omega))) hc hcoord (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsum)
  refine ⟨t, by exact_mod_cast ht, r, hr, hr'.trans (hp 4), ?_, ?_⟩
  · apply Near.weaken ha
    · apply pow_le_pow_left₀ (Nat.cast_nonneg X)
      exact_mod_cast (show X ≤ 5 * X by omega)
    · exact_mod_cast (hp 13).trans (Nat.pow_le_pow_right (by omega) (by decide : 3 * 13 ≤ 48))
  · apply Near.weaken hb
    · exact_mod_cast (show X ≤ 5 * X by omega)
    · exact_mod_cast hp 16

/-- Simultaneous inverse theorem in the integer box. The three leading terms give
`A`, `C`, and `A+B+C`; the horizontal and vertical linear terms then recover `F`
and `G` after subtracting the bounded offset times `B`. No control of `H` is needed. -/
theorem sliceInverse_of_intervalLaw (inv : IntervalLaw) {X K : ℕ} {S : Finset (ℤ × ℤ)}
    {A B C F G H : ℝ} (hK : 8 ≤ K) (hX : K ^ 24 ≤ X)
    (hbox : ∀ w ∈ S, |w.1| ≤ (X : ℤ) ∧ |w.2| ≤ (X : ℤ)) (hconv : sliceIntervals S)
    (hbig : (X : ℝ) ^ 2 ≤ (K : ℝ) * ‖∑ w ∈ S, wave A B C F G H w‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 36 ∧
      Near q A ((X : ℝ) ^ 2) ((K : ℝ) ^ 100) ∧ Near q B ((X : ℝ) ^ 2) ((K : ℝ) ^ 100) ∧
      Near q C ((X : ℝ) ^ 2) ((K : ℝ) ^ 100) ∧ Near q F (X : ℝ) ((K : ℝ) ^ 100) ∧
      Near q G (X : ℝ) ((K : ℝ) ^ 100) := by
  obtain ⟨t, ht, a, ha, ha', hA, hFt⟩ := near_on_some_slice inv hK hX hbox hconv hbig .horiz
  obtain ⟨u, hu, b, hb, hb', hC, hGu⟩ := near_on_some_slice inv hK hX hbox hconv hbig .vert
  obtain ⟨_, _, c, hc, hc', hD, _⟩ := near_on_some_slice inv hK hX hbox hconv hbig .diag
  dsimp only [Dir.lead, Dir.lin] at hA hFt hC hGu hD
  let q := a * b * c
  let R := (K : ℝ) ^ 72
  have hprod {i j : ℕ} (hi : i ≤ K ^ 12) (hj : j ≤ K ^ 12) : i * j ≤ K ^ 24 := calc
    _ ≤ K ^ 12 * K ^ 12 := Nat.mul_le_mul hi hj
    _ = _ := by ring
  have hq : q ≤ K ^ 36 := calc
    _ ≤ K ^ 24 * K ^ 12 := Nat.mul_le_mul (hprod ha' hb') hc'
    _ = _ := by ring
  have liftToQ {i m : ℕ} {θ s : ℝ} (heq : m * i = q) (hm : m ≤ K ^ 24)
      (h : Near i θ s ((K : ℝ) ^ 48)) : Near q θ s R := by
    rw [← heq]
    apply (h.amplify m).weaken le_rfl
    calc
      _ ≤ (K : ℝ) ^ 24 * K ^ 48 := by gcongr; exact_mod_cast hm
      _ = R := by dsimp only [R]; ring
  have liftA {θ s : ℝ} := liftToQ (θ := θ) (s := s) (m := b * c) (i := a) (by dsimp only [q]; ac_rfl) (hprod hb' hc')
  have liftB {θ s : ℝ} := liftToQ (θ := θ) (s := s) (m := a * c) (i := b) (by dsimp only [q]; ac_rfl) (hprod ha' hc')
  have liftC {θ s : ℝ} := liftToQ (θ := θ) (s := s) (m := a * b) (i := c) rfl (hprod ha' hb')
  have hAq := liftA hA
  have hCq := liftB hC
  have hDq := liftC hD
  have hBq : Near q B ((X : ℝ) ^ 2) (R + R + R) := by
    rw [← show A + B + C - C - A = B by ring]
    exact (hDq.sub hCq (sq_nonneg _)).sub hAq (sq_nonneg _)
  have recover {v : ℤ} {L : ℝ} (hv : |(v : ℝ)| ≤ 2 * X) (h : Near q (B * v + L) X R) :
      Near q L X (R + 2 * (R + R + R)) := by
    simpa only [add_sub_cancel_left] using h.sub (hBq.mul_offset hv (Nat.cast_nonneg X)) (Nat.cast_nonneg X)
  have hFq := recover ht (liftA hFt)
  have hGq := recover hu (liftB hGu)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h7 : 7 * R ≤ (K : ℝ) ^ 100 := calc
    _ ≤ (K : ℝ) * R := by gcongr; exact_mod_cast (show 7 ≤ K by omega)
    _ = (K : ℝ) ^ 73 := by dsimp only [R]; ring
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (by decide)
  exact ⟨q, Nat.mul_pos (Nat.mul_pos ha hb) hc, hq,
    hAq.weaken le_rfl (by linarith only [hR, h7]), hBq.weaken le_rfl (by linarith only [hR, h7]),
    hCq.weaken le_rfl (by linarith only [hR, h7]), hFq.weaken le_rfl (by linarith only [h7]),
    hGq.weaken le_rfl (by linarith only [h7])⟩

end E773.Weyl25
