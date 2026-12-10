import Submission.E101.Additive.PacketBound
import Submission.E101.Bridge.RunNamed
import Submission.E101.Bridge.RunRedraw

/-! # Terminal exclusion of the exact-Code finite physical outputs

Width and density use physical side in `Crop`; the terminal size parameter
is instead the common linear upper bound on each name bank. The threshold
below is uniform in the exact code; the redraw precision is *not*. -/
namespace E101.Bridge.Run
open Process Terminal.Packet Filter Finset
open scoped Classical Topology
noncomputable section

private theorem inhabited_sites {x : Code} {δ B : ℝ} {n : ℕ} {word : Word ℝ}
    (C : Crop x δ B n word) (hδ : 0 < δ) (hn : 0 < n) : C.sites.Nonempty :=
  card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hδ (sq_pos_of_pos (Nat.cast_pos.mpr hn))).trans_le C.count))

/-- No arbitrarily large finite simultaneous two-law crops in valid metric
patch-liftable codes. All names and all points are those of one given
finite patch. In particular the cap on the redraw at a new point of the
plane is a genuine `FourDiagram.cap`, not a cap asserted of `x`. -/
theorem crop_bound {gap δ B : ℝ} (hg : 0 < gap) (hd : 0 < δ) (word : Word ℝ) (nonzero : ∀ j l, word j l ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : Code, Valid gap x → PatchLiftable x → Crop x δ B n word → False := by
  let w : Word ℝˣ := fun j l => Units.mk0 (word j l) (nonzero j l)
  by_cases h₁ : (Banks.ratio w : ℝ) = 1
  · refine ⟨1,?_⟩; intro n hn x valid _ C
    obtain ⟨p,hp⟩ := inhabited_sites C hd hn; obtain ⟨s,laws⟩ := C.laws
    exact Banks.ratio_ne_one valid hg C.live ⟨p,hp⟩ w s (laws p hp) h₁
  let b := ⌈B⌉₊+1
  let k := ⌈(b:ℝ)^2/δ⌉₊+1
  have size : B ≤ b := (Nat.le_ceil _).trans (by simp [b])
  have rate : (b:ℝ)^2 ≤ (k:ℝ)*δ := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by simp [k]))
  obtain ⟨M,exclude⟩ := terminal_bound (Banks.ratio w).ne_zero h₁ (Nat.zero_lt_succ _ : 0 < k)
  refine ⟨max 1 M,?_⟩; intro n large x valid lift C
  have enough : M ≤ b*n := (le_max_right 1 M).trans (large.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)))
  obtain ⟨p,hp⟩ := inhabited_sites C hd ((le_max_left 1 M).trans large)
  obtain ⟨s,laws⟩ := C.laws
  have wid : (names x C.sites).card ≤ b*n := by
    apply Nat.cast_le (α := ℝ) |>.mp; rw [Nat.cast_mul]; exact C.width.trans (mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _))
  have mass : b*n*(b*n) ≤ k*C.sites.card := by
    apply Nat.cast_le (α := ℝ) |>.mp; push_cast
    linarith only [mul_le_mul_of_nonneg_right rate (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left C.count (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨T,read,cover⟩ := Banks.named valid hg C.live lift ⟨p,hp⟩ w s (fun q => laws q q.property) wid mass
  have ban := exclude (b*n) enough _ T (fun r => (read r) ▸ Banks.label_inj valid hg C.live w s r)
  obtain ⟨Y,⟨draw,cap⟩,bad⟩ := ((Banks.redraw valid C.live lift w s T read cover).and_eventually ban).exists
  exact bad draw cap

end
end E101.Bridge.Run
