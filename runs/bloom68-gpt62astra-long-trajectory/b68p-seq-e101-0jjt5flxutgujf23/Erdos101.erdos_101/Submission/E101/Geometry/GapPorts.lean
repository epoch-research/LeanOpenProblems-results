import Submission.E101.Geometry.GapPortsGauge

/-!
# Normalized comparable-gap ports

`FourDiagram.exists_gap_ports` returns one off-pole reciprocal gauge, a
nonempty sub-finset of the marked rows, and four fixed ordered closed ports
in `[-1,1]`. The ports are represented by a tuple `q` of grid indices:
`lo = binLo ∘ q`, `hi = binHi ∘ q`. The pole, the winning tuple, the row
permutations and the retained rows may depend on the data; the grid does not.
For `K = 4d + 10` and post-chart separation `s = 1/(2dK²)`, the grid has
`N = ⌈8/s⌉₊ + 1` cells. The endpoint gap is `kappa d = s/2` and the row loss
is `rowLoss d = 2N⁴`. The count uses **real** division, without rounding down.

Sort the four transformed speeds at each retained row, then pigeonhole the
entire tuple of bin indices. A single row of the winning fiber certifies
the gaps between the closed bins, losing at most two bin widths per gap.
-/

namespace E101

open Finset
noncomputable section

namespace GapPorts

/-- Last bin index; there are `lastBin d + 1` bins of equal positive width. -/
def lastBin (d : ℝ) : ℕ := ⌈8 / separation d⌉₊

/-- Endpoint gap after accounting for both bin widths. -/
def kappa (d : ℝ) : ℝ := separation d / 2

/-- Two test poles and at most `(lastBin d + 1)^4` four-bin signatures. -/
def rowLoss (d : ℝ) : ℕ := 2 * (lastBin d + 1) ^ 4

theorem kappa_pos {d : ℝ} (hd : 1 ≤ d) : 0 < kappa d := half_pos (separation_pos hd)

theorem rowLoss_pos (d : ℝ) : 0 < rowLoss d := by unfold rowLoss; positivity

/-- Left endpoint of a closed cell in the fixed regular grid on `[-1,1]`. -/
def binLo {n : ℕ} (k : Fin (n + 1)) : ℝ := 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 1

/-- Right endpoint, including `1` in the last cell. -/
def binHi {n : ℕ} (k : Fin (n + 1)) : ℝ := 2 * ((k.val : ℝ) + 1) / ((n : ℝ) + 1) - 1

theorem bin_width {n : ℕ} (k : Fin (n + 1)) : binHi k - binLo k = 2 / ((n : ℝ) + 1) := by
  dsimp [binHi, binLo]; ring

theorem bin_bounds {n : ℕ} (k : Fin (n + 1)) :
    -1 ≤ binLo k ∧ binLo k ≤ binHi k ∧ binHi k ≤ 1 := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show k.val + 1 ≤ n + 1 from k.isLt)
  refine ⟨?_, ?_, ?_⟩
  · unfold binLo; rw [le_sub_iff_add_le]; norm_num; positivity
  · rw [← sub_nonneg, bin_width]; positivity
  · rw [binHi, sub_le_iff_le_add, div_le_iff₀ hN]; linarith only [hk]

private theorem width_le {d : ℝ} (hd : 1 ≤ d) :
    2 / ((lastBin d : ℝ) + 1) ≤ separation d / 4 := by
  have h := (div_le_iff₀ (separation_pos hd)).mp (Nat.le_ceil (8 / separation d))
  change 8 ≤ (lastBin d : ℝ) * separation d at h
  rw [div_le_iff₀ (by positivity : 0 < (lastBin d : ℝ) + 1)]
  linarith only [h, separation_pos hd]

/-- Floor binning, clamped at the right endpoint so that `x = 1` needs no extra bin. -/
private def pickBin (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min ⌊(x + 1) * ((n : ℝ) + 1) / 2⌋₊ n, Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem mem_pickBin (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    x ∈ Set.Icc (binLo (pickBin n x)) (binHi (pickBin n x)) := by
  let t := (x + 1) * ((n : ℝ) + 1) / 2
  let k := pickBin n x
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by linarith only [hx.1]) hN.le) (by norm_num)
  have hlo : (k.val : ℝ) ≤ t :=
    (Nat.cast_le.mpr (min_le_left ⌊t⌋₊ n)).trans (Nat.floor_le ht)
  have hhi : t ≤ (k.val : ℝ) + 1 := by
    change t ≤ ((min ⌊t⌋₊ n : ℕ) : ℝ) + 1
    rcases le_total ⌊t⌋₊ n with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h]; dsimp [t]
      linarith only [mul_le_mul_of_nonneg_right (show x + 1 ≤ 2 by linarith only [hx.2]) hN.le]
  change binLo k ≤ x ∧ x ≤ binHi k
  constructor
  · rw [binLo, sub_le_iff_le_add, div_le_iff₀ hN]
    dsimp [t] at hlo; linarith only [hlo]
  · rw [binHi, le_sub_iff_add_le, le_div_iff₀ hN]
    dsimp [t] at hhi; linarith only [hhi]

/-- Bin a bounded, pairwise-separated family of quadruples. A row permutation
is free; the ordered tuple of grid cells must be shared by all retained rows. -/
theorem exists_sorted_bins {R : Type*} (B : Finset R) (hB : B.Nonempty) (u : R → Fin 4 → ℝ)
    (n : ℕ) {δ : ℝ} (hw : 2 / ((n : ℝ) + 1) ≤ δ / 4)
    (hbdd : ∀ r ∈ B, ∀ i, |u r i| ≤ 1)
    (hsep : ∀ r ∈ B, ∀ i j, i ≠ j → δ ≤ |u r i - u r j|) :
    ∃ (A' : Finset R) (q : Fin 4 → Fin (n + 1)) (π : R → Equiv.Perm (Fin 4)),
      A' ⊆ B ∧ A'.Nonempty ∧ B.card ≤ (n + 1)^4 * A'.card ∧
      (∀ i j, i < j → binHi (q i) + δ / 2 ≤ binLo (q j)) ∧
      ∀ r ∈ A', ∀ i, u r (π r i) ∈ Set.Icc (binLo (q i)) (binHi (q i)) := by
  classical
  let π (r : R) := Tuple.sort (u r)
  let key (r : R) (i : Fin 4) := pickBin n (u r (π r i))
  obtain ⟨q, hq⟩ := exists_large_fiber B key
  let A' := B.filter fun r => key r = q
  have sub : A' ⊆ B := filter_subset _ _
  have count : B.card ≤ (n + 1)^4 * A'.card := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hq
  have ha : A'.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hB.card_pos.trans_le count))
  have hit r (hr : r ∈ A') i : u r (π r i) ∈ Set.Icc (binLo (q i)) (binHi (q i)) := by
    rw [← congrFun (mem_filter.mp hr).2 i]
    exact mem_pickBin n (abs_le.mp (hbdd r (sub hr) _))
  refine ⟨A', q, π, sub, ha, count, ?_, hit⟩
  obtain ⟨r, hr⟩ := ha
  intro i j hij
  have ord : u r (π r i) ≤ u r (π r j) := Tuple.monotone_sort (u r) hij.le
  have dist := hsep r (sub hr) (π r j) (π r i) ((π r).injective.ne hij.ne.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr ord)] at dist
  linarith only [dist, (hit r hr i).1, (hit r hr j).2, bin_width (q i), bin_width (q j), hw]

end GapPorts

namespace FourDiagram

open GapPorts

/-- Normalized comparable-gap branch. For each marked row, only three speeds
must be bounded, but **every** pair must meet the input gap bound. The output
`q` gives explicit rational grid endpoints `lo, hi`; `π r` indexes the
original slots of `r`, not four freely chosen names. The same gauge is valid
on the entire diagram, even on wires not incident to any retained row. -/
theorem exists_gap_ports {W R : Type*} [Fintype W] (D : FourDiagram W R)
    (A : Finset R) (hA : A.Nonempty) {d : ℝ} (hd : 1 ≤ d)
    (hthree : ∀ r ∈ A, 3 ≤ (univ.filter fun i => |D.vel (D.slot r i)| ≤ d).card)
    (hgap : ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |D.vel (D.slot r i) - D.vel (D.slot r j)|) :
    ∃ (β : ℝ) (hn : ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0)
      (A' : Finset R) (q : Fin 4 → Fin (lastBin d + 1)) (π : R → Equiv.Perm (Fin 4)),
      let lo := binLo ∘ q
      let hi := binHi ∘ q
      A' ⊆ A ∧ A'.Nonempty ∧ (A.card : ℝ) / (rowLoss d : ℝ) ≤ A'.card ∧
      (∀ i, -1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1) ∧
      (∀ i j, i < j → hi i + kappa d ≤ lo j) ∧
      ∀ r ∈ A', ∀ i, (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r (π r i)) ∈
        Set.Icc (lo i) (hi i) := by
  obtain ⟨β, hn, B, hBA, half, hbdd, hsep⟩ := D.exists_gap_gauge A hd hthree hgap
  have hB := card_pos.mp (Nat.pos_of_mul_pos_left (hA.card_pos.trans_le half))
  let u (r : R) (i : Fin 4) := (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i)
  obtain ⟨A', q, π, sub, ha, count, gaps, hit⟩ :=
    exists_sorted_bins B hB u (lastBin d) (width_le hd) hbdd hsep
  refine ⟨β, hn, A', q, π, sub.trans hBA, ha, ?_, fun i => bin_bounds (q i), gaps, hit⟩
  have hc : A.card ≤ rowLoss d * A'.card := by
    simpa only [rowLoss, Nat.mul_assoc] using half.trans (Nat.mul_le_mul_left 2 count)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (rowLoss_pos d))).mpr
  rw [mul_comm]; exact_mod_cast hc

end FourDiagram
end
end E101
