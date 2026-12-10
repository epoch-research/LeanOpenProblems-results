import Submission.RadixSlope773
import Mathlib

/-!
# Amplification of returns to short arcs

Two nearby return times give a coarse circle estimate at a small positive gap `s`.
Looking for a difference divisible by `s * ⌊T / (8K²)⌋` forces a second test at a
large multiple `u * s`. Both endpoints are actual return times, so `u ≤ T` and the
smallness hypothesis prevents wrapping. The versions with one center and with a
finite list of centers use the same real-lift convention as `RadixSlope773.Near`.
-/

namespace Erdos773.ReturnArc

open Finset RadixSlope773

/-- Pigeonhole the return times into consecutive blocks of length `4*K`. -/
private lemma short_gap {T K : ℕ} {B : Finset ℤ}
    (hbox : B ⊆ Icc 0 ((T : ℤ) - 1)) (hdens : T ≤ K * B.card)
    (hK : 0 < K) (hc : 2 ≤ B.card) :
    ∃ (s : ℕ) (a b : ℤ), 0 < s ∧ s ≤ 4 * K ∧ a ∈ B ∧ b ∈ B ∧ a - b = (s : ℤ) := by
  let L := 4 * K
  have hL : 0 < L := Nat.mul_pos (by decide) hK
  let f (t : ℤ) := t.toNat / L
  have hcap : T ≤ B.card / 2 * L := calc
    T ≤ K * B.card := hdens
    _ ≤ K * (4 * (B.card / 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by dsimp [L]; ring
  have hmap : Set.MapsTo f B (range (B.card / 2)) := by
    intro t ht
    have ht' := mem_Icc.mp (hbox ht)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr ((by omega : t.toNat < T).trans_le hcap))
  have hcount : (range (B.card / 2)).card < B.card := by rw [card_range]; omega
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcount hmap
  have hp : ∃ a ∈ B, ∃ b ∈ B, b < a ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b, hb, a, ha, h, he.symm⟩
    · exact ⟨a, ha, b, hb, h, he⟩
  obtain ⟨a, ha, b, hb, hba, he⟩ := hp
  have hau : a.toNat < (f a + 1) * L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_add_one (f a))
  rw [he, add_mul, one_mul] at hau
  have hbl : f b * L ≤ b.toNat := Nat.div_mul_le_self b.toNat L
  have hb0 := (mem_Icc.mp (hbox hb)).1
  exact ⟨(a - b).toNat, a, b, by omega, by change _ ≤ L; omega, ha, hb, by omega⟩

/-- Subtract the two integer witnesses; the common real center cancels exactly. -/
private lemma near_gap {a b : ℤ} {x z w : ℝ}
    (ha : Near ((a : ℝ) * x - z) w) (hb : Near ((b : ℝ) * x - z) w) :
    Near (((a - b : ℤ) : ℝ) * x) (2 * w) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i - j, ?_⟩
  push_cast
  calc
    _ = |((a : ℝ) * x - z - i) - ((b : ℝ) * x - z - j)| := by ring_nf
    _ ≤ |(a : ℝ) * x - z - i| + |(b : ℝ) * x - z - j| := abs_sub _ _
    _ ≤ 2 * w := by linarith only [hi, hj]

/-- Dense returns to one arc give an origin return with radius `32*K²*w/T`
    and denominator at most `4*K`. No nonzero-width or separate `K > 0` hypothesis. -/
theorem amplify {T K : ℕ} {B : Finset ℤ} {x z w : ℝ}
    (hbox : B ⊆ Icc 0 ((T : ℤ) - 1)) (hdens : T ≤ K * B.card)
    (hT : 0 < T) (hw : 0 ≤ w) (hlarge : 16 * K ^ 2 ≤ T)
    (hsmall : (T : ℝ) * w ≤ 1 / 32) (hhit : ∀ t ∈ B, Near ((t : ℝ) * x - z) w) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 4 * K ∧ Near ((s : ℝ) * x) (32 * (K : ℝ) ^ 2 * w / T) := by
  have hK := Nat.pos_of_mul_pos_right (hT.trans_le hdens)
  have hcard : 16 * K ≤ B.card := Nat.le_of_mul_le_mul_left (calc
    K * (16 * K) = 16 * K ^ 2 := by ring
    _ ≤ K * B.card := hlarge.trans hdens) hK
  obtain ⟨s, a, b, hs, hsK, ha, hb, hab⟩ := short_gap hbox hdens hK (by omega)
  have hcoarse := near_gap (hhit a ha) (hhit b hb)
  rw [hab, Int.cast_natCast] at hcoarse
  let M := T / (8 * K ^ 2)
  have hdiv : 0 < 8 * K ^ 2 := by positivity
  have hM : 0 < M := Nat.div_pos (by omega) hdiv
  have hfit : 2 * (s * M) ≤ B.card := Nat.le_of_mul_le_mul_left (calc
    K * (2 * (s * M)) ≤ K * (2 * ((4 * K) * M)) := by gcongr
    _ = M * (8 * K ^ 2) := by ring
    _ ≤ T := Nat.div_mul_le_self _ _
    _ ≤ K * B.card := hdens) hK
  have hsize (t : ℤ) (ht : t ∈ B) : |t| ≤ (T : ℤ) := by
    have ht' := mem_Icc.mp (hbox ht)
    rw [abs_of_nonneg ht'.1]; omega
  -- A collision at scale s*M is in particular in one residue class modulo s,
  -- and the resulting nonzero multiplier of s is automatically at least M.
  obtain ⟨n, c, d, hn, _, hc, hd, hcd⟩ :=
    gap_at_scale (Nat.mul_pos hs hM) hfit hdens hsize
  let u := n * M
  have hu : 0 < u := Nat.mul_pos hn hM
  have hdiff : c - d = (u : ℤ) * s := by rw [hcd]; dsimp [u]; ring
  have hus : u * s ≤ T := by
    have hc' := (mem_Icc.mp (hbox hc)).2
    have hd' := (mem_Icc.mp (hbox hd)).1
    exact_mod_cast (show (u : ℤ) * s ≤ (T : ℤ) by omega)
  have huT : u ≤ T := (Nat.le_mul_of_pos_right _ hs).trans hus
  have hfine := near_gap (hhit c hc) (hhit d hd)
  rw [hdiff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_assoc] at hfine
  have hnowrap : (u : ℝ) * (2 * w) + 2 * w < 1 := by
    have hr : (u : ℝ) ≤ T := by exact_mod_cast huT
    have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith only [mul_le_mul_of_nonneg_right hr hw, mul_le_mul_of_nonneg_right ht hw, hsmall]
  have hround : T ≤ u * (16 * K ^ 2) := calc
    T ≤ (M + 1) * (8 * K ^ 2) := ((Nat.div_lt_iff_lt_mul hdiv).mp (Nat.lt_add_one M)).le
    _ ≤ (2 * M) * (8 * K ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = M * (16 * K ^ 2) := by ring
    _ ≤ u * (16 * K ^ 2) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn)
  refine ⟨s, hs, hsK, (Near.sharpen hu hcoarse hfine hnowrap).mono ?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast hu : (0 : ℝ) < u) (by exact_mod_cast hT)).mpr
  have hr : (T : ℝ) ≤ u * (16 * (K : ℝ) ^ 2) := by exact_mod_cast hround
  linarith only [mul_le_mul_of_nonneg_right hr hw]

/-- Allow each return time its own center in `Z`. The density denominator is
    multiplied by exactly `Z.card`, not by the number of return times. -/
theorem amplify_list {T K : ℕ} {B : Finset ℤ} {Z : Finset ℝ} {x w : ℝ}
    (hbox : B ⊆ Icc 0 ((T : ℤ) - 1)) (hdens : T ≤ K * B.card)
    (hT : 0 < T) (hw : 0 ≤ w) (hlarge : 16 * (K * Z.card) ^ 2 ≤ T)
    (hsmall : (T : ℝ) * w ≤ 1 / 32)
    (hhit : ∀ t ∈ B, ∃ z ∈ Z, Near ((t : ℝ) * x - z) w) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 4 * (K * Z.card) ∧
      Near ((s : ℝ) * x) (32 * ((K * Z.card : ℕ) : ℝ) ^ 2 * w / T) := by
  classical
  let F (z : ℝ) : Finset ℤ := B.filter (fun t : ℤ ↦ Near ((t : ℝ) * x - z) w)
  have hZ : Z.Nonempty := by
    obtain ⟨t, ht⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hT.trans_le hdens))
    obtain ⟨z, hz, _⟩ := hhit t ht
    exact ⟨z, hz⟩
  obtain ⟨z, _, hmax⟩ := Z.exists_max_image (fun y ↦ (F y).card) hZ
  have hcover : B ⊆ Z.biUnion F := by
    intro t ht
    obtain ⟨y, hy, hh⟩ := hhit t ht
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨ht, hh⟩⟩
  have hcnt : B.card ≤ Z.card * (F z).card := calc
    B.card ≤ (Z.biUnion F).card := card_le_card hcover
    _ ≤ ∑ y ∈ Z, (F y).card := card_biUnion_le
    _ ≤ Z.card * (F z).card := Z.sum_le_card_nsmul _ _ hmax
  have hnew : T ≤ (K * Z.card) * (F z).card := by
    rw [mul_assoc]; exact hdens.trans (Nat.mul_le_mul_left _ hcnt)
  exact amplify (B := F z) (z := z) ((filter_subset ..).trans hbox) hnew hT hw hlarge hsmall
    (fun _ ht ↦ (mem_filter.mp ht).2)

end Erdos773.ReturnArc
