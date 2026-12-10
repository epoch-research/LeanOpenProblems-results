/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-!
# Diophantine approximation from dense returns of a linear phase

Two packing arguments on the integers turn many returns of `h * t` at scale `1 / X`
into one return of `q * t` at scale `1 / X²`.
-/

namespace E773.Weyl25

open Finset

/-- Packing translates of `S` by the offsets `0, …, D` produces a close pair in `S`. -/
theorem exists_close_pair_Icc {S : Finset ℤ} {lo hi : ℤ} {D : ℕ}
    (hS : S ⊆ Icc lo hi) (hpack : (Icc lo (hi + D)).card < S.card * (D + 1)) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a ≤ (D : ℤ) := by
  let f (p : ℤ × ℕ) : ℤ := p.1 + p.2
  have hmap : Set.MapsTo f (S ×ˢ range (D + 1) : Finset (ℤ × ℕ)) (Icc lo (hi + D) : Finset ℤ) := by
    rintro ⟨a, i⟩ h
    obtain ⟨ha, hi'⟩ := mem_product.mp h
    obtain ⟨hal, har⟩ := mem_Icc.mp (hS ha)
    have hiD := mem_range.mp hi'
    change a + (i : ℤ) ∈ Icc lo (hi + D)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (Icc lo (hi + D)).card < (S ×ˢ range (D + 1)).card := by
    simpa only [card_product, card_range] using hpack
  obtain ⟨⟨a, i⟩, hai, ⟨b, j⟩, hbj, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmap
  obtain ⟨ha, hi'⟩ := mem_product.mp hai
  obtain ⟨hb, hj'⟩ := mem_product.mp hbj
  have hiD := mem_range.mp hi'
  have hjD := mem_range.mp hj'
  change a + (i : ℤ) = b + (j : ℤ) at heq
  have hab : a ≠ b := by
    rintro rfl
    exact hne (congrArg (Prod.mk a) (by omega : i = j))
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, ha, b, hb, h, by omega⟩
  · exact ⟨b, hb, a, ha, h, by omega⟩

/-- One fiber of a coloring of a nonempty finite integer set has inclusive diameter at least
`S.card / U.card`. The estimate is stated without division, including for singleton fibers. -/
theorem exists_wide_fiber {α : Type*} {S : Finset ℤ} {U : Finset α} {v : ℤ → α}
    (hS : S.Nonempty) (hv : ∀ h ∈ S, v h ∈ U) :
    ∃ a ∈ S, ∃ b ∈ S, v a = v b ∧ a ≤ b ∧ (S.card : ℤ) ≤ (b - a + 1) * U.card := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hU : U.Nonempty := ⟨v x, hv x hx⟩
  have hweight : U.card • S.card ≤ ∑ _h ∈ S, U.card := by simp [Nat.mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hv hU hweight
  let T := S.filter (fun h => v h = c)
  have hcount : S.card ≤ T.card * U.card := by simpa [T] using hc
  have hT : T.Nonempty := by
    apply card_pos.mp
    have hpos := (card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)).trans_le hcount
    exact Nat.pos_of_mul_pos_right hpos
  let a := T.min' hT
  let b := T.max' hT
  have ha : a ∈ T := T.min'_mem _
  have hb : b ∈ T := T.max'_mem _
  have hab : a ≤ b := T.min'_le_max' _
  have hsub : T ⊆ Icc a b := fun n hn => mem_Icc.mpr ⟨T.min'_le n hn, T.le_max' n hn⟩
  have hlen : (T.card : ℤ) ≤ b - a + 1 := calc
    _ ≤ ((Icc a b).card : ℤ) := by exact_mod_cast card_le_card hsub
    _ = _ := by rw [Int.card_Icc_of_le a b (by omega)]; ring
  have hcount' : (S.card : ℤ) ≤ (T.card : ℤ) * U.card := by exact_mod_cast hcount
  obtain ⟨haS, hac⟩ := mem_filter.mp ha
  obtain ⟨hbS, hbc⟩ := mem_filter.mp hb
  exact ⟨a, haS, b, hbS, hac.trans hbc.symm, hab,
    hcount'.trans (mul_le_mul_of_nonneg_right hlen (by positivity))⟩

private lemma card_lower_of_density {n X K : ℕ} (hK : 0 < K) (hX : 8 * K ^ 2 ≤ X)
    (hd : X ≤ K * n) : 8 * K ≤ n := by
  apply Nat.le_of_mul_le_mul_left (c := K) _ hK
  calc K * (8 * K) = 8 * K ^ 2 := by ring
       _ ≤ K * n := hX.trans hd

/-- Density in `[-X, X]` yields a positive difference at most `2K`. -/
theorem exists_close_pair_of_density {S : Finset ℤ} {X K : ℕ} (hK : 0 < K)
    (hX : 8 * K ^ 2 ≤ X) (hS : S ⊆ Icc (-(X : ℤ)) (X : ℤ)) (hd : X ≤ K * S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a ≤ 2 * (K : ℤ) := by
  have hcard := card_lower_of_density hK hX hd
  have hlen : (Icc (-(X : ℤ)) ((X : ℤ) + (2 * K : ℕ))).card = 2 * X + 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  have hpack : (Icc (-(X : ℤ)) ((X : ℤ) + (2 * K : ℕ))).card < S.card * (2 * K + 1) := by
    rw [hlen]
    nlinarith only [hK, hcard, hd]
  exact_mod_cast exists_close_pair_Icc hS hpack

/-- A coloring of a dense set by integers of absolute value at most `2K` takes the same value
at two indices separated by at least `X / (10K²)`. No interval constraint on `S` is needed. -/
theorem exists_far_pair_of_density {S : Finset ℤ} {X K : ℕ} {v : ℤ → ℤ} (hK : 0 < K)
    (hX : 8 * K ^ 2 ≤ X) (hd : X ≤ K * S.card) (hv : ∀ h ∈ S, |v h| ≤ 2 * (K : ℤ)) :
    ∃ a ∈ S, ∃ b ∈ S, v a = v b ∧ a < b ∧ (X : ℤ) ≤ (b - a) * (10 * (K : ℤ) ^ 2) := by
  let U := Icc (-(2 * (K : ℤ))) (2 * (K : ℤ))
  have hmap : ∀ h ∈ S, v h ∈ U := fun h hh => mem_Icc.mpr (abs_le.mp (hv h hh))
  have hcard := card_lower_of_density hK hX hd
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, b, hb, heq, hab, hf⟩ := exists_wide_fiber hS hmap
  have hU : (U.card : ℤ) = 4 * (K : ℤ) + 1 := by
    dsimp only [U]
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  rw [hU] at hf
  have hab' : a < b := by
    by_contra! hba
    obtain rfl := le_antisymm hab hba
    simp only [sub_self, zero_add, one_mul] at hf
    omega
  refine ⟨a, ha, b, hb, heq, hab', ?_⟩
  calc (X : ℤ) ≤ (K : ℤ) * S.card := by exact_mod_cast hd
       _ ≤ (K : ℤ) * ((b - a + 1) * (4 * (K : ℤ) + 1)) :=
         mul_le_mul_of_nonneg_left hf (by positivity)
       _ ≤ (K : ℤ) * ((2 * (b - a)) * (5 * (K : ℤ))) := by gcongr <;> omega
       _ = _ := by ring

private lemma scaled_sub_bound {u v X A : ℝ} (hX : 0 ≤ X)
    (hu : |u| * X ≤ A) (hv : |v| * X ≤ A) : |u - v| * X ≤ 2 * A := calc
  _ ≤ (|u| + |v|) * X := mul_le_mul_of_nonneg_right (abs_sub _ _) hX
  _ ≤ _ := by rw [add_mul, two_mul]; exact add_le_add hu hv

/-- Dense returns at scale `K / X` give a return with denominator at most `2K`
and error at most `40K⁴ / X²`. Only `8K² ≤ X` is required. -/
theorem return_of_many_hits_explicit {S : Finset ℤ} {X K : ℕ} {t : ℝ} (hK : 0 < K)
    (hX : 8 * K ^ 2 ≤ X) (hS : S ⊆ Icc (-(X : ℤ)) (X : ℤ)) (hd : X ≤ K * S.card)
    (hhit : ∀ h ∈ S, ∃ z : ℤ, |(h : ℝ) * t - z| * (X : ℝ) ≤ K) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 * K ∧ ∃ z : ℤ,
      |(q : ℝ) * t - z| * (X : ℝ) ^ 2 ≤ 40 * (K : ℝ) ^ 4 := by
  classical
  choose! w hw using hhit
  obtain ⟨a, ha, b, hb, hab, hgap⟩ := exists_close_pair_of_density hK hX hS hd
  let q := (b - a).toNat
  have hqi : (q : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab.le)
  have hq : 0 < q := by omega
  have hqK : q ≤ 2 * K := by omega
  let z := w b - w a
  let r := (q : ℝ) * t - z
  let e (h : ℤ) : ℝ := (h : ℝ) * t - w h
  have hr_eq : r = e b - e a := by
    dsimp only [r, e, z]
    push_cast
    rw [show (q : ℝ) = (b : ℝ) - a by exact_mod_cast hqi]
    ring
  have hr : |r| * (X : ℝ) ≤ 2 * (K : ℝ) := by
    rw [hr_eq]
    exact scaled_sub_bound (by positivity) (hw b hb) (hw a ha)
  have hxN : 0 < X := lt_of_lt_of_le (by positivity : 0 < 8 * K ^ 2) hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast hxN
  have hqKX : (q : ℝ) * K < X := by
    have h : q * K < X := calc
      _ ≤ (2 * K) * K := Nat.mul_le_mul_right _ hqK
      _ < 8 * K ^ 2 := by nlinarith only [pow_pos hK 2]
      _ ≤ X := hX
    exact_mod_cast h
  -- The integer label records the near-integral part of `h * r`.
  let v (h : ℤ) : ℤ := (q : ℤ) * w h - h * z
  have hvnear (h : ℤ) (hh : h ∈ S) : |(h : ℝ) * r - v h| * (X : ℝ) ≤ (q : ℝ) * K := by
    have hid : (h : ℝ) * r - v h = (q : ℝ) * e h := by
      dsimp only [r, v, e]
      push_cast
      ring
    rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw h hh) (by positivity)
  have hv (h : ℤ) (hh : h ∈ S) : |v h| ≤ 2 * (K : ℤ) := by
    have hbound : |(h : ℝ)| ≤ X := by
      exact_mod_cast (abs_le.mpr (mem_Icc.mp (hS hh)) : |h| ≤ (X : ℤ))
    have hhr : |(h : ℝ) * r| ≤ 2 * (K : ℝ) := calc
      _ = |(h : ℝ)| * |r| := abs_mul ..
      _ ≤ (X : ℝ) * |r| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
      _ = |r| * (X : ℝ) := mul_comm ..
      _ ≤ _ := hr
    have hunit : |(h : ℝ) * r - v h| < 1 := by
      apply (mul_lt_mul_iff_left₀ hx).mp
      simpa only [one_mul] using (hvnear h hh).trans_lt hqKX
    have hlbl : |(v h : ℝ)| < 2 * (K : ℝ) + 1 := calc
      _ = |(h : ℝ) * r - ((h : ℝ) * r - v h)| := by rw [sub_sub_cancel]
      _ ≤ |(h : ℝ) * r| + |(h : ℝ) * r - v h| := abs_sub ..
      _ < _ := add_lt_add_of_le_of_lt hhr hunit
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hlbl)
  obtain ⟨c, hc, d, hdS, hvcd, hcd, hwidth⟩ := exists_far_pair_of_density hK hX hd hv
  -- On a single label the integer terms cancel, now over a *long* difference.
  have hdiff : ((d : ℝ) - c) * r = ((d : ℝ) * r - v d) - ((c : ℝ) * r - v c) := by
    rw [hvcd]
    ring
  have hdc : 0 ≤ (d : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hcd.le)
  have hspan : ((d : ℝ) - c) * |r| * (X : ℝ) ≤ 2 * ((q : ℝ) * K) := calc
    _ = |((d : ℝ) - c) * r| * (X : ℝ) := by rw [abs_mul, abs_of_nonneg hdc]
    _ ≤ _ := by rw [hdiff]; exact scaled_sub_bound hx.le (hvnear d hdS) (hvnear c hc)
  have hwidth' : (X : ℝ) ≤ ((d : ℝ) - c) * (10 * (K : ℝ) ^ 2) := by exact_mod_cast hwidth
  refine ⟨q, hq, hqK, z, ?_⟩
  calc |r| * (X : ℝ) ^ 2 = (|r| * (X : ℝ)) * X := by ring
       _ ≤ (|r| * (X : ℝ)) * (((d : ℝ) - c) * (10 * (K : ℝ) ^ 2)) :=
         mul_le_mul_of_nonneg_left hwidth' (by positivity)
       _ = (((d : ℝ) - c) * |r| * X) * (10 * (K : ℝ) ^ 2) := by ring
       _ ≤ (2 * ((q : ℝ) * K)) * (10 * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hspan (by positivity)
       _ ≤ (2 * ((2 * (K : ℝ)) * K)) * (10 * (K : ℝ) ^ 2) := by gcongr; exact_mod_cast hqK
       _ = _ := by ring

/-- Many `K / X`-returns for `t` give one `K⁶ / X²`-return with positive denominator at most `K⁶`. -/
theorem return_of_many_hits {S : Finset ℤ} {X K : ℕ} {t : ℝ} (hK : 8 ≤ K) (hX : K ^ 4 ≤ X)
    (hS : S ⊆ Icc (-(X : ℤ)) (X : ℤ)) (hd : X ≤ K * S.card)
    (hhit : ∀ h ∈ S, ∃ z : ℤ, |(h : ℝ) * t - z| * (X : ℝ) ≤ K) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ^ 6 ∧ ∃ z : ℤ, |(q : ℝ) * t - z| * (X : ℝ) ^ 2 ≤ (K : ℝ) ^ 6 := by
  have hK0 : 0 < K := by omega
  have h64 : 64 ≤ K ^ 2 := by simpa using Nat.pow_le_pow_left hK 2
  have hsize : 8 * K ^ 2 ≤ X := calc
    _ ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = K ^ 4 := by ring
    _ ≤ X := hX
  obtain ⟨q, hq, hqK, z, hz⟩ := return_of_many_hits_explicit hK0 hsize hS hd hhit
  have hsmall : 2 * K ≤ K ^ 2 := by simpa only [sq] using Nat.mul_le_mul_right K (by omega : 2 ≤ K)
  have h40 : (40 : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast (show 40 ≤ K ^ 2 by omega)
  refine ⟨q, hq, hqK.trans (hsmall.trans (Nat.pow_le_pow_right hK0 (by decide))), z, hz.trans ?_⟩
  calc 40 * (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h40 (by positivity)
       _ = _ := by ring

end E773.Weyl25
