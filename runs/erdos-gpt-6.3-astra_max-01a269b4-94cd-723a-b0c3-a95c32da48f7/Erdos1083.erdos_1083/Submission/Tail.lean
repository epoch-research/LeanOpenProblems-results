import Submission.Bright
/-! # Choosing a signed pivot and an approximating direction in the tail -/
noncomputable section
namespace Erdos1083
open Module

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {F : Subfield K} {a c : ℕ}

/-- The product of the two ratios cancels the difference of squares. Use the
ratio with smaller absolute value to bound its square by the absolute product. -/
private lemma tail_ratio {p q x y : K} (hb : StdBound (p^2 - q^2)) (h : 0 < x^2 - y^2) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ x + ε * y ≠ 0 ∧
      StdBound (((p + ε * q) / (x + ε * y))^2 * (x^2 - y^2)) := by
  have hd := h.ne'
  rw [sq_sub_sq, mul_ne_zero_iff] at hd
  let t₁ := (p + q) / (x + y)
  let t₂ := (p - q) / (x - y)
  have ht : StdBound (t₁ * t₂ * (x^2 - y^2)) := by
    dsimp only [t₁, t₂]
    rw [div_mul_div_comm, ← sq_sub_sq, ← sq_sub_sq, div_mul_cancel₀ _ h.ne']
    exact hb
  have small {r s : K} (hle : |r| ≤ |s|) (hrs : StdBound (r * s * (x^2 - y^2))) :
      StdBound (r^2 * (x^2 - y^2)) := by
    apply hrs.of_abs_le
    simp only [pow_two, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
      (abs_nonneg _)
  rcases le_total |t₁| |t₂| with hle | hle
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_mul] using And.intro hd.1 (small hle ht)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [mul_comm t₁ t₂] at ht
    simpa only [neg_one_mul, ← sub_eq_add_neg] using And.intro hd.2 (small hle ht)

/-- Control the scaled tail even though neither the pivot ratio nor the
individual coordinates of the pivot need be bounded. -/
private lemma tail_pivot (p q x y : Fin a → K) (g : Fin c → K) (ha : 1 ≤ a)
    (hb : ∀ i, StdBound ((p i)^2 - (q i)^2))
    (hwq : ∑ i, ((x i)^2 - (y i)^2) = ∑ j, (g j)^2)
    (hne : (∃ i, x i ≠ 0 ∨ y i ≠ 0) ∨ ∃ j, g j ≠ 0) :
    ∃ (k : Fin a) (ε : K), (ε = 1 ∨ ε = -1) ∧ x k + ε * y k ≠ 0 ∧
      ∀ j, StdBound (((p k + ε * q k) / (x k + ε * y k)) * g j) := by
  let S := ∑ j, (g j)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq (j : Fin c) : (g j)^2 ≤ S :=
    Finset.single_le_sum (f := fun i => (g i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have coeff {t : K} (ht : StdBound (t^2 * S)) (j : Fin c) : StdBound (t * g j) := by
    apply StdBound.of_sq
    rw [mul_pow]
    exact ht.of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hsq j) (sq_nonneg _))
  rcases hS.eq_or_lt with hzero | hpos
  · obtain ⟨k, hk⟩ := hne.resolve_right fun ⟨j, hj⟩ =>
      (sq_pos_of_ne_zero hj).not_ge ((hsq j).trans hzero.ge)
    have choose : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ x k + ε * y k ≠ 0 := by
      by_cases hplus : x k + y k = 0
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_mul]
        intro hminus
        rcases hk with hx | hy
        · exact hx (by linarith only [hplus, hminus])
        · exact hy (by linarith only [hplus, hminus])
      · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hplus⟩
    obtain ⟨ε, hε, hd⟩ := choose
    refine ⟨k, ε, hε, hd, coeff ?_⟩
    rw [← hzero, mul_zero]
    exact StdBound.zero
  · let A (i : Fin a) := (x i)^2 - (y i)^2
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ A
      ⟨⟨0, ha⟩, Finset.mem_univ _⟩
    have hle : S ≤ (a : K) * A k := calc
      S = ∑ i, A i := hwq.symm
      _ ≤ ∑ _i : Fin a, A k := Finset.sum_le_sum hk
      _ = _ := by simp [nsmul_eq_mul]
    have hA : 0 < A k := pos_of_mul_pos_right (hpos.trans_le hle) (Nat.cast_nonneg _)
    obtain ⟨ε, hε, hd, ht⟩ := tail_ratio (hb k) hA
    refine ⟨k, ε, hε, hd, coeff ?_⟩
    have hbound := (StdBound.nat a).mul ht
    rw [mul_left_comm] at hbound
    exact hbound.of_le (mul_nonneg (sq_nonneg _) hS)
      (mul_le_mul_of_nonneg_left hle (sq_nonneg _))

/-- Approximate each bounded coefficient with squared error less than `1/c`. -/
private lemma tail_approx (hF : Euclid F) (hc : 1 ≤ c) (r : Fin c → K)
    (hr : ∀ j, StdBound (r j)) :
    ∃ x : Fin c → K, Over F x ∧ (∑ j, (r j - x j)^2) < 1 := by
  choose x hx hdist using fun j => hF.approx (r j) (hr j) c
  refine ⟨x, hx, ?_⟩
  have hc' : 0 < (c : K) := Nat.cast_pos.mpr hc
  have he (j : Fin c) : (r j - x j)^2 < 1 / (c : K) := by
    have hd : |r j - x j| < 1 / (c : K) :=
      (hdist j).trans (one_div_lt_one_div_of_lt hc' (lt_add_of_pos_right _ zero_lt_one))
    have hl : 1 / (c : K) ≤ 1 := by
      rw [div_le_iff₀ hc', one_mul]
      exact Nat.one_le_cast.mpr hc
    rw [← sq_abs, pow_two]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd.le.trans hl)).trans_lt hd
  calc
    _ < ∑ _j : Fin c, 1 / (c : K) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hc⟩, Finset.mem_univ _⟩ fun j _ => he j
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hc'.ne']

/-- Write an approximation over `F` as a multiple of a unit vector over `F`.
For the zero approximation choose the first coordinate vector. -/
private lemma tail_normalize (hF : Euclid F) (hc : 1 ≤ c) {x : Fin c → K} (hx : Over F x) :
    ∃ (u : Fin c → K) (d : K), Over F u ∧ (∑ j, (u j)^2) = 1 ∧ ∀ j, x j = d * u j := by
  by_cases h0 : (∑ j, (x j)^2) = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h0
    let k : Fin c := ⟨0, hc⟩
    refine ⟨fun j => if j = k then 1 else 0, 0, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = k <;> simp [hj]
    · simp [ite_pow]
    · intro j
      rw [zero_mul]
      exact sq_eq_zero_iff.mp (hz j (Finset.mem_univ _))
  · have hsum : (∑ j, (x j)^2) ∈ F := F.sum_mem fun j _ => F.pow_mem (hx j) _
    obtain ⟨d, hd, hd2⟩ := hF.rootF _ hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hd0 : d ≠ 0 := fun he => h0 (by rw [← hd2, he]; simp)
    refine ⟨fun j => x j / d, d, fun j => F.div_mem (hx j) hd, ?_, ?_⟩
    · simp only [div_pow, ← Finset.sum_div, hd2, div_self h0]
    · exact fun j => (mul_div_cancel₀ (x j) hd0).symm

/-- Completing the square: projecting onto the line through the approximation
can only decrease its squared error. -/
private lemma tail_error (r x u : Fin c → K) (d : K) (hu : (∑ j, (u j)^2) = 1)
    (hxu : ∀ j, x j = d * u j) :
    (∑ j, (r j)^2) - (∑ j, u j * r j)^2 ≤ ∑ j, (r j - x j)^2 := by
  calc
    _ ≤ (∑ j, (r j)^2) - (∑ j, u j * r j)^2 + (d - ∑ j, u j * r j)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (∑ j, (r j)^2) - 2 * d * (∑ j, u j * r j) + d^2 * (∑ j, (u j)^2) := by
      rw [hu]
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hxu j]
      ring

end

/-- Choose the signed pivot so its eliminated residual tail is within squared
error one of a line with a unit direction defined over `F`. -/
lemma Frame.tail_choice {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}
    {z w : I → K} {a c : ℕ}
    (h : Frame F B W z a c) (hF : Euclid F) (hs : B.IsSymm)
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hwq : ∑ i, ((B w (h.e i))^2 - (B w (h.f i))^2) = ∑ j, (B w (h.g j))^2)
    (hne : (∃ i, B w (h.e i) ≠ 0 ∨ B w (h.f i) ≠ 0) ∨ ∃ j, B w (h.g j) ≠ 0) :
    ∃ (k : Fin a) (ε t : K) (u : Fin c → K), (ε = 1 ∨ ε = -1) ∧
      B w (h.e k + ε • h.f k) ≠ 0 ∧ B (z - t • w) (h.e k + ε • h.f k) = 0 ∧
      Over F u ∧ (∑ j, (u j)^2) = 1 ∧
      (∑ j, (B (z-t • w) (h.g j))^2) - (∑ j, u j * B (z-t • w) (h.g j))^2 < 1 := by
  obtain ⟨k, ε, hε, hd, htg⟩ := tail_pivot (fun i => B z (h.e i)) (fun i => B z (h.f i))
    (fun i => B w (h.e i)) (fun i => B w (h.f i)) (fun j => B w (h.g j)) ha h.bound hwq hne
  let t := (B z (h.e k) + ε * B z (h.f k)) / (B w (h.e k) + ε * B w (h.f k))
  have eval (v : I → K) : B (z - t • w) v = B z v - t * B w v := by
    rw [hs.eq, map_sub, map_smul, smul_eq_mul, hs.eq v z, hs.eq v w]
  let r (j : Fin c) := B (z - t • w) (h.g j)
  have hr (j : Fin c) : StdBound (r j) := by
    dsimp only [r]
    rw [eval]
    exact (h.tail j).sub (htg j)
  obtain ⟨x, hx, herr⟩ := tail_approx hF hc r hr
  obtain ⟨u, d, huF, hu, hxu⟩ := tail_normalize hF hc hx
  refine ⟨k, ε, t, u, hε, ?_, ?_, huF, hu, (tail_error r x u d hu hxu).trans_lt herr⟩
  · rw [B.add_right, B.smul_right]
    exact hd
  · simp only [eval, B.add_right, B.smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm

end Erdos1083
