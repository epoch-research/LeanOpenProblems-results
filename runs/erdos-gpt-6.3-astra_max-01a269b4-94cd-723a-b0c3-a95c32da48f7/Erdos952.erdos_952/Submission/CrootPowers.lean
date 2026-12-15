import Submission.Finite

/-! Simultaneous dyadic dilates of one nonzero difference in a dense subset's difference set. -/
noncomputable section
namespace Moat.Croot
open Finset
open scoped BigOperators Pointwise

/-- Dilation, not iterated sumset. -/
private def dilate (A : Finset GaussianInt) (i : ℕ) : Finset GaussianInt :=
  A.image fun x ↦ (2^i:ℕ) • x

/-- Use the doubled copy of `A` as the intermediate set in Ruzsa's triangle inequality.
Doubling both inputs preserves the cardinality of their difference set. -/
private theorem card_dilate_sub {b : ℕ} {A : Finset GaussianInt} (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ E b * A.card) (i : ℕ) :
    ((dilate A i - A).card:ℝ) ≤ (E b ^ 3) ^ (i+1) * A.card := by
  have hpr (n : ℕ) (hn : n ≤ 2) : ((A - n • A).card:ℝ) ≤ E b ^ 3 * A.card := by
    have h := NNRat.cast_mono (K := ℝ)
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha A 1 n)
    rw [one_nsmul] at h
    push_cast at h
    have hr := (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ha))).mpr hd
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact (pow_le_pow_left₀ (by positivity) hr _).trans
      (pow_le_pow_right₀ (one_le_E (by positivity)) (by omega))
  induction i with
  | zero =>
    simpa only [dilate, pow_zero, one_nsmul, image_id', zero_add, pow_one] using hpr 1 (by decide)
  | succ i ih =>
    let d (x : GaussianInt) := (2:ℕ) • x
    have hinj : Function.Injective d := nsmul_right_injective (by decide : 2 ≠ 0)
    have hsub : A.image d ⊆ A+A := image_subset_iff.mpr fun x hx ↦ by
      simpa only [d, two_nsmul] using add_mem_add hx hx
    have hsmall : ((A - A.image d).card:ℝ) ≤ E b ^ 3 * A.card := by
      have h := hpr 2 (by decide)
      rw [two_nsmul] at h
      exact (Nat.cast_le.mpr (card_le_card (Finset.sub_subset_sub_left hsub))).trans h
    have heq : dilate A (i+1) = (dilate A i).image d := by
      simp only [dilate, d, image_image, Function.comp_def, pow_succ', mul_smul]
    have hdiff : (dilate A i - A).image d = (dilate A i).image d - A.image d :=
      image_image₂_distrib (smul_sub (2:ℕ))
    have hcard : (dilate A (i+1) - A.image d).card = (dilate A i - A).card := by
      rw [heq, ← hdiff, card_image_of_injective _ hinj]
    have htri := ruzsa_triangle_inequality_sub_sub_sub (dilate A (i+1)) (A.image d) A
    rw [hcard, card_image_of_injective A hinj] at htri
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (card_pos.mpr ha) : 0 < (A.card:ℝ))
    calc
      _ ≤ ((dilate A i - A).card:ℝ) * (A - A.image d).card := by exact_mod_cast htri
      _ ≤ ((E b ^ 3) ^ (i+1) * A.card) * (E b ^ 3 * A.card) :=
        mul_le_mul ih hsmall (by positivity) (by positivity)
      _ = _ := by rw [pow_succ (E b ^ 3) (i+1)]; ring

/-- Find a translate of `T` containing many dilated points of `X` by counting pairs
`(x,t)` with fixed difference `2^i • x - t`. The first projection is injective there. -/
private theorem restrict_dilate {A T : Finset GaussianInt} (ha : A.Nonempty) (ht : T.Nonempty)
    (i : ℕ) {K : ℝ} (hk : 0 < K) (hc : ((dilate A i - T).card:ℝ) ≤ K * T.card)
    {X : Finset GaussianInt} (hX : X ⊆ A) :
    ∃ Y ⊆ X, (X.card:ℝ) ≤ K * Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, (2^i:ℕ) • (x-y) ∈ T-T := by
  let C := dilate A i - T
  have hC : C.Nonempty := (ha.image _).sub ht
  let f (p : GaussianInt × GaussianInt) := (2^i:ℕ) • p.1 - p.2
  have hmap (p) (hp : p ∈ X ×ˢ T) : f p ∈ C := by
    obtain ⟨hx, ht'⟩ := mem_product.mp hp
    exact sub_mem_sub (mem_image_of_mem _ (hX hx)) ht'
  have hbound : C.card • ((X.card:ℝ) / K) ≤ ((X ×ˢ T).card:ℝ) := by
    rw [card_product, Nat.cast_mul, nsmul_eq_mul, ← mul_div_assoc, mul_comm (C.card:ℝ),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hk).mpr hc) (Nat.cast_nonneg _)
  obtain ⟨z, _, hz⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hC hbound
  let F := (X ×ˢ T).filter fun p ↦ f p = z
  let Y := X.filter fun x ↦ (2^i:ℕ) • x - z ∈ T
  have recover (p) (hp : p ∈ F) : (2^i:ℕ) • p.1 - z = p.2 := by
    rw [← (mem_filter.mp hp).2]
    exact sub_sub_cancel _ _
  have hcard : F.card ≤ Y.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have hm := mem_product.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨hm.1, by rw [recover p hp]; exact hm.2⟩
    · intro p hp q hq he
      exact Prod.ext he (by rw [← recover p hp, ← recover q hq, he])
  refine ⟨Y, filter_subset .., (div_le_iff₀' hk).mp (hz.trans (Nat.cast_le.mpr hcard)), ?_⟩
  intro x hx y hy
  rw [smul_sub, ← sub_sub_sub_cancel_right _ _ z]
  exact sub_mem_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2

private theorem dilation_loss {b i : ℕ} (hb : 100 ≤ b) (hi : i < b^3) :
    (E b ^ 3) ^ (i+1) ≤ E (↑(b^20:ℕ)) := by
  rw [E_pow, E_pow, E_le]
  have h : b * 3 * (i+1) ≤ b^20 := calc
    _ ≤ b * b * b^3 := Nat.mul_le_mul (Nat.mul_le_mul_left b (by omega)) hi
    _ = b^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact_mod_cast h

private theorem total_loss {b : ℕ} (hb : 100 ≤ b) :
    (E (↑(b^20:ℕ)) * E (↑(b^20:ℕ))) ^ (b^3) < E (↑(b^40:ℕ)) := by
  rw [E_mul, E_pow, E_lt]
  have h : (b^20 + b^20) * b^3 < b^40 := calc
    _ = 2 * b^20 * b^3 := by rw [two_mul]
    _ ≤ b * b^20 * b^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = b^24 := by ring
    _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
  exact_mod_cast h

theorem powers {b : ℕ} (hb : 100 ≤ b) (A : Finset GaussianInt)
    (ha : E (↑(b^40:ℕ)) ≤ (A.card:ℝ)) (hd : ((A+A).card:ℝ) ≤ E b * A.card)
    (T : Finset GaussianInt) (ht : T ⊆ A) (ht' : (A.card:ℝ) ≤ E (↑(b^20:ℕ))*T.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∀ i : ℕ, i < b^3 → (2^i:ℕ) • (x-y) ∈ T-T := by
  have ha0 := (E_pos _).trans_le ha
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ha0)
  have hT : T.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (pos_of_mul_pos_right (ha0.trans_le ht') (E_nonneg _)))
  let K := E (↑(b^20:ℕ)) * E (↑(b^20:ℕ))
  have hk : 0 < K := by unfold K; positivity
  have hsize (i : ℕ) (hi : i < b^3) : ((dilate A i - T).card:ℝ) ≤ K * T.card := by
    calc
      _ ≤ ((dilate A i - A).card:ℝ) :=
        Nat.cast_le.mpr (card_le_card (Finset.sub_subset_sub_left ht))
      _ ≤ (E b ^ 3) ^ (i+1) * A.card := card_dilate_sub hA hd i
      _ ≤ E (↑(b^20:ℕ)) * (E (↑(b^20:ℕ)) * T.card) :=
        mul_le_mul (dilation_loss hb hi) ht' (Nat.cast_nonneg _) (E_nonneg _)
      _ = K * T.card := (mul_assoc ..).symm
  -- Restrict successively, keeping all the difference conditions obtained so far.
  have iter (n : ℕ) (hn : n ≤ b^3) :
      ∃ X ⊆ A, (A.card:ℝ) ≤ K^n * X.card ∧
        ∀ x ∈ X, ∀ y ∈ X, ∀ i : ℕ, i < n → (2^i:ℕ) • (x-y) ∈ T-T := by
    induction n with
    | zero => exact ⟨A, Subset.rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨X, hX, hc, hp⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨Y, hY, hc', hp'⟩ := restrict_dilate hA hT n hk (hsize n hn) hX
      refine ⟨Y, hY.trans hX, ?_, ?_⟩
      · rw [pow_succ, mul_assoc]
        exact hc.trans (mul_le_mul_of_nonneg_left hc' (pow_nonneg hk.le _))
      intro x hx y hy i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi'
      · exact hp' x hx y hy
      exact hp x (hY hx) y (hY hy) i hi'
  obtain ⟨X, hX, hc, hp⟩ := iter (b^3) le_rfl
  have htwo : 1 < X.card := by
    apply (Nat.one_lt_cast (α:=ℝ)).mp
    refine lt_of_mul_lt_mul_left ?_ (pow_nonneg hk.le (b^3))
    rw [mul_one]
    exact (total_loss hb).trans_le (ha.trans hc)
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp htwo
  exact ⟨x, hX hx, y, hX hy, hne, hp x hx y hy⟩

end Moat.Croot
