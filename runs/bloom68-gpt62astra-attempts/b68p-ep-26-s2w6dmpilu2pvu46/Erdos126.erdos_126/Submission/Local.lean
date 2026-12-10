import Submission.Base

/-! # The uniform local bound for ordered pairs -/

namespace Erdos126

private noncomputable def colorMult {α γ : Type*} [DecidableEq γ]
    (B : Finset α) (C : α → γ) (c : γ) : ℝ :=
  (B.filter fun x ↦ C x = c).card

private noncomputable def orderedMatches {α γ : Type*} [DecidableEq γ]
    (P : Finset (α × α)) (C D : α → γ) : ℝ :=
  ∑ xy ∈ P, if C xy.1 = D xy.2 then 1 else 0

/-- Factor the full ordered count into the multiplicities of the two colorings. -/
private theorem orderedMatches_eq_sum {α γ : Type*} [DecidableEq γ]
    (B : Finset α) (S : Finset γ) (C D : α → γ) (hD : ∀ x ∈ B, D x ∈ S) :
    orderedMatches (B ×ˢ B) C D = ∑ c ∈ S, colorMult B C c * colorMult B D c := by
  rw [orderedMatches, Finset.sum_product_right]
  simp only [Finset.sum_boole]
  simpa only [Finset.sum_const, nsmul_eq_mul, colorMult, mul_comm] using
    (Finset.sum_fiberwise_of_maps_to' hD (colorMult B C)).symm

/-- An injective relabeling cannot increase the full ordered match count. -/
private theorem orderedMatches_relabel_le {α γ : Type*} [DecidableEq γ]
    (B : Finset α) (C : α → γ) (T : γ → γ) (hT : Function.Injective T) :
    orderedMatches (B ×ˢ B) C (T ∘ C) ≤ orderedMatches (B ×ˢ B) C C := by
  let S := B.image C ∪ B.image (T ∘ C)
  have hC : ∀ x ∈ B, C x ∈ S := fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hD : ∀ x ∈ B, (T ∘ C) x ∈ S := fun _ hx ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hself : orderedMatches (B ×ˢ B) (T ∘ C) (T ∘ C) = orderedMatches (B ×ˢ B) C C := by
    simp only [orderedMatches, Function.comp_apply, hT.eq_iff]
  have htwo : 2 * orderedMatches (B ×ˢ B) C (T ∘ C) ≤
      orderedMatches (B ×ˢ B) C C + orderedMatches (B ×ˢ B) (T ∘ C) (T ∘ C) := by
    rw [orderedMatches_eq_sum B S C _ hD, orderedMatches_eq_sum B S C C hC,
      orderedMatches_eq_sum B S _ _ hD, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ by
      simpa only [sq, mul_assoc] using two_mul_le_add_sq (colorMult B C c) (colorMult B (T ∘ C) c)
  linarith

/-- Deleting the diagonal loses exactly `B.card` equal-color matches, and loses a
nonnegative number of relabeled matches. Thus the ordered discrepancy is at most `B.card`. -/
private theorem offDiag_color_discrepancy {α γ : Type*} [DecidableEq γ]
    (B : Finset α) (C : α → γ) (T : γ → γ) (hT : Function.Injective T) :
    (∑ xy ∈ B.offDiag, ((if C xy.1 = T (C xy.2) then 1 else 0) -
      (if C xy.1 = C xy.2 then 1 else 0) : ℝ)) ≤ (B.card : ℝ) := by
  classical
  have h := orderedMatches_relabel_le B C T hT
  rw [← Finset.diag_union_offDiag] at h
  simp only [orderedMatches, Finset.sum_union (Finset.disjoint_diag_offDiag B),
    Finset.sum_diag, Function.comp_apply, if_true, Finset.sum_const, nsmul_one] at h
  have hn : (0 : ℝ) ≤ ∑ x ∈ B, if C x = T (C x) then 1 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
  rw [Finset.sum_sub_distrib]
  linarith

/-- Count the positive levels of an exponent within a common cutoff. -/
private theorem sum_levels_eq {v n : ℕ} (hv : v ≤ n) :
    (∑ k ∈ Finset.Ioc 0 n, if k ≤ v then (1 : ℝ) else 0) = (v : ℝ) := by
  have hf : (Finset.Ioc 0 n).filter (· ≤ v) = Finset.Ioc 0 v := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  simp only [Finset.sum_boole, hf, Nat.card_Ioc, Nat.sub_zero]

private theorem exponent_le_cutoff {p a M : ℕ} (hp : p.Prime) (ha : 0 < a) (haM : a ≤ M) :
    a.factorization p ≤ Nat.log p M :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans haM)

private theorem cutoff_mul_log_le {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (Nat.log p M : ℝ) * Real.log p ≤ Real.log M := by
  rw [← Real.log_pow]
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  exact Real.log_le_log (pow_pos hp' _) (by
    exact_mod_cast Nat.pow_log_le_self p (by omega : M ≠ 0))

/-- Uniform prime-local bound for **ordered** distinct pairs. The two color tests
identify the positive levels of the reduced sum and reduced difference, respectively. -/
theorem sum_cost_offDiag_le {B : Finset ℕ} {p M : ℕ}
    (hB : ∀ x ∈ B, 0 < x) (hp : p.Prime) (hM : 1 ≤ M)
    (hbound : ∀ x ∈ B, ∀ y ∈ B, redPlus x y ≤ M)
    (hplus : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ k : ℕ, 0 < k →
      (k ≤ (redPlus x y).factorization p ↔ unitColor p k x = flipColor (unitColor p k y)))
    (hminus : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ k : ℕ, 0 < k →
      (k ≤ (redMinus x y).factorization p ↔ unitColor p k x = unitColor p k y)) :
    ∑ xy ∈ B.offDiag, cost p xy.1 xy.2 ≤ (B.card : ℝ) * Real.log M := by
  classical
  let n := Nat.log p M
  let level (k : ℕ) (xy : ℕ × ℕ) : ℝ :=
    (if unitColor p k xy.1 = flipColor (unitColor p k xy.2) then 1 else 0) -
    (if unitColor p k xy.1 = unitColor p k xy.2 then 1 else 0)
  have hlevel (k : ℕ) : ∑ xy ∈ B.offDiag, level k xy ≤ (B.card : ℝ) :=
    offDiag_color_discrepancy B (unitColor p k) flipColor
      (Function.Involutive.injective (@flipColor_flipColor (p ^ k)))
  have hpair (xy : ℕ × ℕ) (hxy : xy ∈ B.offDiag) :
      cost p xy.1 xy.2 = (∑ k ∈ Finset.Ioc 0 n, level k xy) * Real.log p := by
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    have hb := hbound _ hx _ hy
    have h₁ := exponent_le_cutoff hp (redPlus_pos (hB _ hx)) hb
    have h₂ := exponent_le_cutoff hp (redMinus_pos hne) ((redMinus_le_redPlus _ _).trans hb)
    unfold cost
    apply congrArg (· * Real.log p)
    rw [← sum_levels_eq h₁, ← sum_levels_eq h₂, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Ioc.mp hk).1
    simp only [level, hplus _ hx _ hy hne k hk', hminus _ hx _ hy hne k hk']
  calc
    _ = (∑ k ∈ Finset.Ioc 0 n, ∑ xy ∈ B.offDiag, level k xy) * Real.log p := by
      rw [Finset.sum_congr rfl hpair, ← Finset.sum_mul, Finset.sum_comm]
    _ ≤ (∑ _k ∈ Finset.Ioc 0 n, (B.card : ℝ)) * Real.log p :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hlevel k) (Real.log_natCast_nonneg p)
    _ = (B.card : ℝ) * ((n : ℝ) * Real.log p) := by
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoff_mul_log_le hp hM) (Nat.cast_nonneg _)

end Erdos126
