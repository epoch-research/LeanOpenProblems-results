import Mathlib

/-! # Large common divisors of two differences of squares

A common divisor larger than `G^4` forces a pair of linear factors to have gcd
larger than `G`. For a fixed divisor `d`, the possible columns are covered by
three translates or reflections of the positive multiples of `d` up to `2*Y`.
Summing the squares of their cardinalities uses a telescoping rational bound.
-/

namespace E773.ColumnGcd
open Finset

private lemma large_factor_gcd {a b c e G : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : G ^ 4 < (a*b).gcd (c*e)) :
    ∃ x ∈ ({a, b} : Finset ℕ), ∃ y ∈ ({c, e} : Finset ℕ), G < x.gcd y := by
  by_contra! hs
  have split_left (t : ℕ) : (a*b).gcd t ∣ a.gcd t * b.gcd t := by
    simpa only [Nat.gcd_comm t] using
      (show t.gcd (a*b) ∣ t.gcd a * t.gcd b from gcd_mul_dvd_mul_gcd t a b)
  have hd := (show (a*b).gcd (c*e) ∣ (a*b).gcd c * (a*b).gcd e from
    gcd_mul_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (split_left c) (split_left e))
  have hp (t : ℕ) : 0 < a.gcd t * b.gcd t :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb)
  have hle (y : ℕ) (hy : y ∈ ({c, e} : Finset ℕ)) : a.gcd y * b.gcd y ≤ G*G :=
    Nat.mul_le_mul (hs a (by simp) y hy) (hs b (by simp) y hy)
  apply hg.not_ge
  calc
    _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (hp c) (hp e)) hd
    _ ≤ (G*G)*(G*G) := Nat.mul_le_mul (hle c (by simp)) (hle e (by simp))
    _ = G ^ 4 := by ring

private def gap (n h : ℕ) : ℕ := ((n : ℤ) - h).natAbs

private lemma sqdiff_factor (n h : ℕ) :
    ((n : ℤ)^2 - (h : ℤ)^2).natAbs = gap n h * (n+h) := by
  rw [sq_sub_sq, Int.natAbs_mul, Nat.mul_comm]
  rfl

private lemma factor_info {Y n h t : ℕ} (hnY : n ≤ Y) (hh : h ≤ Y) (hn : n ≠ h)
    (ht : t ∈ ({gap n h, n+h} : Finset ℕ)) :
    (0 < t ∧ t ≤ 2*Y) ∧ (n = h+t ∨ n = h-t ∨ n = t-h) := by
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · unfold gap
    rcases le_total h n with hle | hle
    · rw [Int.natAbs_natCast_sub_natCast_of_ge hle]; omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le hle]; omega
  · omega

private def multiples (M d : ℕ) : Finset ℕ :=
  (range M.succ).filter fun k => k ≠ 0 ∧ d ∣ k

private def columns (M h d : ℕ) : Finset ℕ :=
  let T := multiples M d
  T.image (h + ·) ∪ T.image (h - ·) ∪ T.image (· - h)

private lemma mem_columns {M h n d t : ℕ} (ht : 0 < t ∧ t ≤ M) (hd : d ∣ t)
    (hn : n = h+t ∨ n = h-t ∨ n = t-h) : n ∈ columns M h d := by
  have hm : t ∈ multiples M d := mem_filter.mpr ⟨mem_range.mpr (by omega), ht.1.ne', hd⟩
  simp only [columns, mem_union]
  rcases hn with rfl | rfl | rfl
  · exact Or.inl (Or.inl (mem_image_of_mem _ hm))
  · exact Or.inl (Or.inr (mem_image_of_mem _ hm))
  · exact Or.inr (mem_image_of_mem _ hm)

private lemma card_columns (M h d : ℕ) : (columns M h d).card ≤ 3 * (M / d) := by
  unfold columns
  grw [card_union_le, card_union_le, card_image_le, card_image_le, card_image_le]
  rw [show (multiples M d).card = M / d from Nat.card_multiples' M d]
  omega

private lemma telescope_step (X : ℚ) {t : ℚ} (ht : 0 < t) :
    (X / (t+1))^2 ≤ X^2/t - X^2/(t+1) := by
  have ht' : 0 < t+1 := by linarith
  field_simp
  nlinarith [sq_nonneg X]

private lemma floor_square_tail (M G L : ℕ) (hG : 0 < G) :
    (∑ k ∈ range L, (M / (G+k+1))^2) * G ≤ M^2 := by
  let F (k : ℕ) : ℚ := (M : ℚ)^2 / ((G : ℚ) + k)
  have hb (k : ℕ) : ((M / (G+k+1) : ℕ) : ℚ)^2 ≤ F k - F (k+1) := by
    calc
      _ ≤ ((M : ℚ) / ((G+k+1 : ℕ) : ℚ))^2 :=
        pow_le_pow_left₀ (by positivity) Nat.cast_div_le 2
      _ ≤ _ := by
        simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc] using
          telescope_step (M : ℚ) (t := (G : ℚ) + k) (by positivity)
  have hs := sum_le_sum (s := range L) fun k _ => hb k
  rw [sum_range_sub' F L] at hs
  have hp : 0 ≤ F L := by dsimp [F]; positivity
  have hs' : (∑ k ∈ range L, ((M / (G+k+1) : ℕ) : ℚ)^2) ≤ (M : ℚ)^2 / G := by
    simpa only [F, Nat.cast_zero, add_zero] using hs.trans (sub_le_self _ hp)
  exact_mod_cast (le_div_iff₀ (show 0 < (G : ℚ) by exact_mod_cast hG)).mp hs'

/-- The large-gcd exceptional set of ordered columns, with constant `36`. -/
theorem bad_sqdiff_card_36 {Y h G : ℕ} (hh : h ≤ Y) (hG : 0 < G) :
    (((Icc 0 Y) ×ˢ (Icc 0 Y)).filter fun p : ℕ × ℕ =>
      p.1 ≠ h ∧ p.2 ≠ h ∧ G^4 < Nat.gcd ((p.1 : ℤ)^2 - (h : ℤ)^2).natAbs
        ((p.2 : ℤ)^2 - (h : ℤ)^2).natAbs).card * G ≤ 36 * Y^2 := by
  let M := 2*Y
  let C (k : ℕ) := columns M h (G+k+1)
  calc
    _ ≤ ((range M).biUnion fun k => C k ×ˢ C k).card * G := by
      apply Nat.mul_le_mul_right
      apply card_le_card
      rintro ⟨u,v⟩ hp
      simp only [mem_filter, mem_product, mem_Icc, Nat.zero_le, true_and] at hp
      obtain ⟨⟨hu,hv⟩, hu',hv',hg⟩ := hp
      rw [sqdiff_factor, sqdiff_factor] at hg
      have hgap := (factor_info hu hh hu' (t := gap u h) (by simp)).1.1
      obtain ⟨x,hx,y,hy,hxy⟩ := large_factor_gcd hgap (by omega) hg
      have hi := factor_info hu hh hu' hx
      have hj := factor_info hv hh hv' hy
      have hd : x.gcd y ≤ M := (Nat.gcd_le_left y hi.1.1).trans hi.1.2
      refine mem_biUnion.mpr ⟨x.gcd y - (G+1), mem_range.mpr (by omega), ?_⟩
      dsimp only [C]
      rw [show G + (x.gcd y - (G+1)) + 1 = x.gcd y by omega]
      exact mem_product.mpr ⟨mem_columns hi.1 (Nat.gcd_dvd_left ..) hi.2,
        mem_columns hj.1 (Nat.gcd_dvd_right ..) hj.2⟩
    _ ≤ (∑ k ∈ range M, (C k ×ˢ C k).card) * G := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ (∑ k ∈ range M, 9 * (M / (G+k+1))^2) * G := by
      apply Nat.mul_le_mul_right
      apply sum_le_sum
      intro k _
      rw [card_product]
      have hc := card_columns M h (G+k+1)
      exact (Nat.mul_le_mul hc hc).trans_eq (by ring)
    _ = 9 * ((∑ k ∈ range M, (M / (G+k+1))^2) * G) := by rw [← mul_sum, mul_assoc]
    _ ≤ 9 * M^2 := Nat.mul_le_mul_left _ (floor_square_tail M G M hG)
    _ = _ := by dsimp [M]; ring

/-- The requested `1024`-constant interface. -/
theorem bad_sqdiff_card {Y h G : ℕ} (hh : h ≤ Y) (hG : 0 < G) :
    (((Icc 0 Y) ×ˢ (Icc 0 Y)).filter fun p : ℕ × ℕ =>
      p.1 ≠ h ∧ p.2 ≠ h ∧ G^4 < Nat.gcd ((p.1 : ℤ)^2 - (h : ℤ)^2).natAbs
        ((p.2 : ℤ)^2 - (h : ℤ)^2).natAbs).card * G ≤ 1024 * Y^2 :=
  (bad_sqdiff_card_36 hh hG).trans (Nat.mul_le_mul_right _ (by decide : 36 ≤ 1024))

/-- The same sieve on the nonnegative integer box, for integer-indexed graphs. -/
theorem bad_sqdiff_int_card {Y G : ℕ} {a : ℤ} (ha : a ∈ Icc (0 : ℤ) Y) (hG : 0 < G) :
    (((Icc (0 : ℤ) Y) ×ˢ (Icc (0 : ℤ) Y)).filter fun p : ℤ × ℤ =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ G^4 < Int.gcd (p.1^2 - a^2) (p.2^2 - a^2)).card * G ≤ 36 * Y^2 := by
  obtain ⟨ha₀,haY⟩ := mem_Icc.mp ha
  apply le_trans ?_ (bad_sqdiff_card_36 (h := a.toNat) (Y := Y) (by omega) hG)
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1.toNat, p.2.toNat))
  · rintro ⟨x,y⟩ hp
    simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hx₀,hxY⟩,hy₀,hyY⟩,hx,hy,hg⟩ := hp
    refine ⟨⟨⟨Nat.zero_le _, by omega⟩, Nat.zero_le _, by omega⟩, by omega, by omega, ?_⟩
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.toNat_of_nonneg hx₀,
      Int.toNat_of_nonneg hy₀, Int.toNat_of_nonneg ha₀] using hg
  · rintro ⟨x₁,y₁⟩ hp ⟨x₂,y₂⟩ hq he
    simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp hq
    simp only [Prod.mk.injEq] at he ⊢
    omega

end E773.ColumnGcd
