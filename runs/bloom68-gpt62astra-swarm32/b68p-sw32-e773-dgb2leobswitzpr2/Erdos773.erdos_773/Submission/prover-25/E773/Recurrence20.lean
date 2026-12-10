import Mathlib

/-!
# A finite Bohr return on the real unit circle

A dense set of integer times in an interval of length `J` hitting a single
arc of radius `eps` forces a short return with error `O(K² * eps / J)`.
The proof counts integer labels and the integer times in each label, using
no division by the return size. In particular `eps = 0` needs no exception.
-/

namespace E773.Ray

open Finset
local notation "𝕋" => AddCircle (1 : ℝ)

/-- Some positive gap is at most `2K`: otherwise the integer translates by
`0, …, 2K` would all be disjoint and would not fit in the enlarged interval. -/
private lemma short_gap {E : Finset ℤ} {s : ℤ} {J K : ℕ}
    (hK : 1 ≤ K) (hJ : 4 * K ≤ J)
    (hE : E ⊆ Icc s (s + (J : ℤ))) (hdens : J ≤ K * E.card) :
    ∃ a ∈ E, ∃ b ∈ E, a < b ∧ b - a ≤ 2 * (K : ℤ) := by
  let P := E ×ˢ range (2 * K + 1)
  let I := Icc s (s + (J : ℤ) + 2 * K)
  let f (p : ℤ × ℕ) : ℤ := p.1 + p.2
  have hcard : I.card < P.card := calc
    I.card = J + 2 * K + 1 := by dsimp only [I]; rw [Int.card_Icc]; omega
    _ < 2 * J := by omega
    _ ≤ E.card * (2 * K + 1) := by nlinarith only [hdens, Nat.zero_le E.card]
    _ = P.card := by simp [P]
  have hmap : Set.MapsTo f P I := by
    rintro ⟨h, i⟩ hhi
    obtain ⟨hh, hi⟩ := mem_product.mp hhi
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hE hh)
    have hi' := mem_range.mp hi
    exact mem_Icc.mpr ⟨by dsimp only [f]; omega, by dsimp only [f]; omega⟩
  obtain ⟨⟨a, i⟩, hai, ⟨b, j⟩, hbj, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨ha, hi⟩ := mem_product.mp hai
  obtain ⟨hb, hj⟩ := mem_product.mp hbj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  change a + (i : ℤ) = b + (j : ℤ) at he
  have hab : a ≠ b := by
    rintro rfl
    exact hne (congrArg (Prod.mk a) (by omega : i = j))
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, ha, b, hb, hab, by omega⟩
  · exact ⟨b, hb, a, ha, hba, by omega⟩

/-- A short difference of two hits is a return of size at most `2 * eps`. -/
private lemma short_return {E : Finset ℤ} {s : ℤ} {J K : ℕ} {θ b : 𝕋} {eps : ℝ}
    (hK : 1 ≤ K) (hJ : 4 * K ≤ J) (hE : E ⊆ Icc s (s + (J : ℤ)))
    (hdens : J ≤ K * E.card) (hhit : ∀ h ∈ E, ‖h • θ - b‖ ≤ eps) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 * K ∧ ‖q • θ‖ ≤ 2 * eps := by
  obtain ⟨u, hu, v, hv, huv, hgap⟩ := short_gap hK hJ hE hdens
  let q := (v - u).toNat
  have hq : (q : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  refine ⟨q, by omega, by omega, ?_⟩
  calc
    ‖q • θ‖ = ‖(v • θ - b) - (u • θ - b)‖ := by
      rw [sub_sub_sub_cancel_right, ← sub_smul, ← hq, natCast_zsmul]
    _ ≤ ‖v • θ - b‖ + ‖u • θ - b‖ := norm_sub_le _ _
    _ ≤ 2 * eps := by linarith only [hhit v hv, hhit u hu]

private lemma exists_norm_lift (x : 𝕋) : ∃ r : ℝ, (r : 𝕋) = x ∧ |r| = ‖x‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t - round t, ?_, UnitAddCircle.norm_eq.symm⟩
  have hzero : (↑(round t : ℝ) : 𝕋) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨round t, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, hzero, sub_zero]

/-- Cardinality times a nonnegative scale is bounded by scaled diameter plus
one copy of the scale. This form also works when the scale is zero. -/
private lemma card_mul_of_span (S : Finset ℤ) {y D : ℝ} (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, ((b : ℝ) - a) * y ≤ D) :
    (S.card : ℝ) * y ≤ D + y := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using add_nonneg hD hy
  let a := S.min' hS
  let b := S.max' hS
  have hab : a ≤ b := S.min'_le_max' hS
  have hsub : S ⊆ Icc a b := fun k hk => mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
  have hc : (S.card : ℤ) ≤ b - a + 1 := calc
    _ ≤ ((Icc a b).card : ℤ) := by exact_mod_cast card_le_card hsub
    _ = b - a + 1 := by rw [Int.card_Icc_of_le _ _ (by omega)]; omega
  calc
    _ ≤ ((b : ℝ) - a + 1) * y := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hy
    _ = ((b : ℝ) - a) * y + y := by ring
    _ ≤ D + y := add_le_add_left (hspan a (S.min'_mem hS) b (S.max'_mem hS)) _

/-- Integer-bin count in a strip around the graph of `h ↦ h*r - c`. In each
integer fiber the scaled diameter is at most `2d`; the labels themselves span
at most `J*|r| + 2d`. There is no division by `|r|`. -/
private lemma strip_count {E : Finset ℤ} {s : ℤ} {J : ℕ} {r c d : ℝ} {v : ℤ → ℤ}
    (hE : E ⊆ Icc s (s + (J : ℤ))) (hd : 0 ≤ d)
    (hnear : ∀ h ∈ E, |(h : ℝ) * r - c - v h| ≤ d) :
    (E.card : ℝ) * |r| ≤ ((J : ℝ) * |r| + 2 * d + 1) * (2 * d + |r|) := by
  have herr (a : ℤ) (ha : a ∈ E) (b : ℤ) (hb : b ∈ E) :
      |((b : ℝ) - a) * r - ((v b : ℝ) - v a)| ≤ 2 * d := calc
    _ = |((b : ℝ) * r - c - v b) - ((a : ℝ) * r - c - v a)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 * d := by linarith only [hnear a ha, hnear b hb]
  have hlabels : ((E.image v).card : ℝ) ≤ (J : ℝ) * |r| + 2 * d + 1 := by
    rw [← mul_one ((E.image v).card : ℝ)]
    apply card_mul_of_span _ zero_le_one (by positivity)
    intro x hx z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    obtain ⟨hal, hau⟩ := mem_Icc.mp (hE ha)
    obtain ⟨hbl, hbu⟩ := mem_Icc.mp (hE hb)
    have hab : |(b : ℝ) - a| ≤ (J : ℝ) := by
      exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |b - a| ≤ (J : ℤ))
    have hl : ((b : ℝ) - a) * r ≤ (J : ℝ) * |r| := calc
      _ ≤ |((b : ℝ) - a) * r| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    linarith only [hl, (abs_le.mp (herr a ha b hb)).1]
  have hfiber (i : ℤ) : ((E.filter (fun h => v h = i)).card : ℝ) * |r| ≤ 2 * d + |r| := by
    apply card_mul_of_span _ (abs_nonneg _) (by positivity)
    intro a ha b hb
    obtain ⟨ha, hai⟩ := mem_filter.mp ha
    obtain ⟨hb, hbi⟩ := mem_filter.mp hb
    have h := herr a ha b hb
    rw [hai, hbi, sub_self, sub_zero, abs_mul] at h
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg r)).trans h
  calc
    _ = ∑ i ∈ E.image v, ((E.filter (fun h => v h = i)).card : ℝ) * |r| := by
      rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_image]
    _ ≤ ∑ _i ∈ E.image v, (2 * d + |r|) := sum_le_sum fun i _ => hfiber i
    _ = ((E.image v).card : ℝ) * (2 * d + |r|) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlabels (by positivity)

private lemma scaled_hit {q : ℕ} {θ b : 𝕋} {r c eps : ℝ}
    (hr : (r : 𝕋) = q • θ) (hc : (c : 𝕋) = q • b) {h : ℤ} (hh : ‖h • θ - b‖ ≤ eps) :
    |(h : ℝ) * r - c - round ((h : ℝ) * r - c)| ≤ (q : ℝ) * eps := by
  have hid : (↑((h : ℝ) * r - c) : 𝕋) = q • (h • θ - b) := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, hr, hc, smul_comm h q, nsmul_sub]
  rw [← UnitAddCircle.norm_eq, hid]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q))

/-- Absorb the term proportional to `J*y` using the smallness of the target arc. -/
private lemma absorb_count {j k n y d eps : ℝ} (hj : 0 < j) (hk : 1 ≤ k)
    (hdens : j ≤ k * n) (heps : 0 ≤ eps) (hsmall : 12 * k ^ 2 * eps ≤ 1)
    (hy : 0 ≤ y) (hshort : y ≤ 2 * eps) (hd : 0 ≤ d) (hd' : d ≤ 2 * k * eps)
    (hcount : n * y ≤ (j * y + 2 * d + 1) * (2 * d + y)) :
    y ≤ 24 * k ^ 2 * eps / j := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hkk : k ≤ k ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_right hk hk0
  have h2d : 2 * d ≤ 1 := calc
    _ ≤ 4 * k * eps := by linarith only [hd']
    _ ≤ 12 * k ^ 2 * eps := mul_le_mul_of_nonneg_right (by linarith only [hkk, hk]) heps
    _ ≤ 1 := hsmall
  have hlast : 2 * d + y ≤ 6 * k * eps := by
    linarith only [hd', hshort, mul_le_mul_of_nonneg_right hk heps]
  have hprod : j * y ≤ (j * y + 2) * (6 * k ^ 2 * eps) := calc
    _ ≤ (k * n) * y := mul_le_mul_of_nonneg_right hdens hy
    _ = k * (n * y) := mul_assoc ..
    _ ≤ k * ((j * y + 2 * d + 1) * (2 * d + y)) := mul_le_mul_of_nonneg_left hcount hk0
    _ ≤ k * ((j * y + 2) * (6 * k * eps)) := by
      apply mul_le_mul_of_nonneg_left _ hk0
      exact mul_le_mul (by linarith only [h2d]) hlast (by positivity) (by positivity)
    _ = _ := by ring
  have hcoeff : 6 * k ^ 2 * eps ≤ 1 / 2 := by linarith only [hsmall]
  have habsorb := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hj.le hy)
  apply (le_div_iff₀ hj).2
  linarith only [hprod, habsorb]

/-- Explicit-constant version of the finite Bohr return: a denominator at most
`2K` suffices, with error at most `24 K² eps / J`. -/
theorem finite_bohr_return_explicit {E : Finset ℤ} {s : ℤ} {J K : ℕ}
    {θ b : 𝕋} {eps : ℝ}
    (hK : 1 ≤ K) (hJ : 4 * K ≤ J)
    (hE : E ⊆ Icc s (s + (J : ℤ))) (hdens : J ≤ K * E.card)
    (heps : 0 ≤ eps) (hsmall : 12 * (K : ℝ) ^ 2 * eps ≤ 1)
    (hhit : ∀ h ∈ E, ‖h • θ - b‖ ≤ eps) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 * K ∧ ‖q • θ‖ ≤ 24 * (K : ℝ) ^ 2 * eps / (J : ℝ) := by
  obtain ⟨q, hq, hqK, hshort⟩ := short_return hK hJ hE hdens hhit
  obtain ⟨r, hr, hrnorm⟩ := exists_norm_lift (q • θ)
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (q • b)
  have hd : 0 ≤ (q : ℝ) * eps := mul_nonneg (Nat.cast_nonneg q) heps
  have hcount := strip_count (v := fun h => round ((h : ℝ) * r - c)) hE hd
    (fun h hh => scaled_hit hr hc (hhit h hh))
  refine ⟨q, hq, hqK, ?_⟩
  rw [← hrnorm]
  exact absorb_count (by exact_mod_cast (show 0 < J by omega)) (by exact_mod_cast hK)
    (by exact_mod_cast hdens) heps hsmall (abs_nonneg r) (hrnorm.trans_le hshort) hd
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) heps) hcount

/-- Polynomial-parameter finite Bohr return, uniform in the starting time `s`
and target `b`. The same absolute exponent `18` works in all four bounds. -/
theorem finite_bohr_return {E : Finset ℤ} {s : ℤ} {J K : ℕ}
    {θ b : AddCircle (1 : ℝ)} {eps : ℝ}
    (hK : 2 ≤ K) (hJ : K ^ 18 ≤ J)
    (hE : E ⊆ Finset.Icc s (s + (J : ℤ))) (hdens : J ≤ K * E.card)
    (heps : 0 ≤ eps) (hsmall : eps ≤ 1 / (K : ℝ) ^ 18)
    (hhit : ∀ h ∈ E, ‖h • θ - b‖ ≤ eps) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ^ 18 ∧ ‖q • θ‖ ≤ (K : ℝ) ^ 18 * eps / (J : ℝ) := by
  have hdom : 24 * K ^ 2 ≤ K ^ 18 := calc
    _ ≤ K ^ 16 * K ^ 2 := Nat.mul_le_mul_right _
      ((by decide : 24 ≤ 2 ^ 16).trans (Nat.pow_le_pow_left hK 16))
    _ = _ := by rw [← pow_add]
  have hK1 : 1 ≤ K := by omega
  have hKK : K ≤ K ^ 2 := by simpa [sq] using Nat.mul_le_mul_right K hK1
  have h4K : 4 * K ≤ K ^ 18 := by omega
  have hsmall' : 12 * (K : ℝ) ^ 2 * eps ≤ 1 := calc
    _ ≤ (K : ℝ) ^ 18 * eps := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 12 * K ^ 2 ≤ K ^ 18 by omega)) heps
    _ ≤ 1 := by
      have hk0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      simpa only [mul_comm] using (le_div_iff₀ (pow_pos hk0 18)).mp hsmall
  obtain ⟨q, hq, hqK, hθ⟩ :=
    finite_bohr_return_explicit hK1 (h4K.trans hJ) hE hdens heps hsmall' hhit
  refine ⟨q, hq, by omega, hθ.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hdom) heps)
    (Nat.cast_nonneg J)

end E773.Ray
