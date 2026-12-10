import Mathlib

/-!
# The time Gram block of a single wire

For the rows `(1,uᵢ)`, the determinant counts all squared unordered gaps.
Keep the rectangle first quarter × last quarter in this nonnegative sum,
then use determinant / trace to bound the quadratic form. The final lemma
sorts a *labelled* finset of marks; the caller need not supply an ordering.
-/

namespace E101.Gram

open Finset Matrix

noncomputable section

/-- Sum a nonnegative function on just the image of an embedding. -/
lemma sum_embedding_le {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : (∑ a, f (e a)) ≤ ∑ b, f b := by
  simpa only [sum_map] using sum_le_univ_sum_of_nonneg (s := univ.map e) hf

/-- Sum of the outer products of `(1,uᵢ)`. -/
def timeGram {α : Type*} [Fintype α] (u : α → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Fintype.card α : ℝ), ∑ i, u i; ∑ i, u i, ∑ i, u i ^ 2]

private lemma energy_expand {α : Type*} [Fintype α] (u : α → ℝ) (p q : ℝ) :
    (∑ i, (p + u i * q) ^ 2) = Fintype.card α * p ^ 2 +
      2 * p * q * (∑ i, u i) + (∑ i, u i ^ 2) * q ^ 2 := by
  calc
    _ = ∑ i, (p ^ 2 + 2 * p * q * u i + u i ^ 2 * q ^ 2) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by simp [sum_add_distrib, ← mul_sum, ← sum_mul]

theorem timeGram_quadratic {α : Type*} [Fintype α] (u : α → ℝ) (p q : ℝ) :
    ![p,q] ⬝ᵥ (timeGram u *ᵥ ![p,q]) = ∑ i, (p + u i * q) ^ 2 := by
  simp [timeGram, energy_expand, dotProduct, mulVec, Fin.sum_univ_two]; ring

private def gapTerm {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) :=
  if i < j then (u j - u i) ^ 2 else 0

private lemma gapTerm_nonneg {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) :
    0 ≤ gapTerm u i j := by unfold gapTerm; split <;> positivity

/-- No ordering on the readings is needed for the determinant identity. -/
theorem timeGram_det {k : ℕ} (u : Fin k → ℝ) :
    (timeGram u).det = ∑ i, ∑ j, if i < j then (u j - u i) ^ 2 else 0 := by
  have hdouble : (∑ i, ∑ j, (u j - u i) ^ 2) = 2 * (timeGram u).det := by
    have h (i) : (∑ j, (u j - u i) ^ 2) = (∑ j, u j ^ 2) -
        u i * (2 * ∑ j, u j) + u i ^ 2 * k := by
      calc
        _ = ∑ j, (u j ^ 2 - (u i * 2) * u j + u i ^ 2) := sum_congr rfl fun j _ => by ring
        _ = _ := by simp [sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
    simp_rw [h]
    simp [sum_add_distrib, sum_sub_distrib, ← sum_mul, timeGram, det_fin_two]; ring
  have hs (i j) : (u j - u i) ^ 2 = gapTerm u i j + gapTerm u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [gapTerm, hij, hij.not_gt]
    · simp [gapTerm]
    · simp [gapTerm, hji, hji.not_gt]; ring
  simp_rw [hs, sum_add_distrib] at hdouble
  rw [sum_comm (f := fun i j => gapTerm u j i)] at hdouble
  change (timeGram u).det = ∑ i, ∑ j, gapTerm u i j
  linarith only [hdouble]

private lemma spacing_all {k : ℕ} (u : Fin k → ℝ) {d : ℝ}
    (h : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i) {i j} (hij : i ≤ j) :
    ((j.val : ℝ) - i.val) * d ≤ u j - u i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have hm : Monotone (fun i : Fin (k+1) => u i - i.val * d) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro a
      have ha := h a.castSucc a.succ rfl
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one]
      linarith only [ha]
    linarith only [hm hij]

/-- At least `⌊k/4⌋²` pairs have gap at least `k d / 2`. This is the
corresponding contribution to the determinant, rounding down to `k/8`. -/
theorem quarter_det_lower {k : ℕ} (hk : 8 ≤ k) (u : Fin k → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hgap : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i) :
    ((k : ℝ) / 8) ^ 2 * (k / 2 * d) ^ 2 ≤ (timeGram u).det := by
  let q := k / 4
  let lo : Fin q ↪ Fin k := Fin.castLEEmb (by dsimp [q]; omega)
  let hi : Fin q ↪ Fin k :=
    ⟨fun a => ⟨k - q + a.val, by have := a.isLt; dsimp [q] at *; omega⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hpair (a b : Fin q) : (k / 2 * d) ^ 2 ≤ gapTerm u (lo a) (hi b) := by
    have hab : lo a < hi b := by
      change a.val < k - q + b.val
      have := a.isLt; dsimp [q] at *; omega
    have hdist : k + 2 * (lo a).val ≤ 2 * (hi b).val := by
      change k + 2 * a.val ≤ 2 * (k - q + b.val)
      have := a.isLt; dsimp [q] at *; omega
    have hreal : (k : ℝ) + 2 * (lo a).val ≤ 2 * (hi b).val := by exact_mod_cast hdist
    rw [gapTerm, if_pos hab]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by linarith only [hreal]) hd).trans
      (spacing_all u hgap hab.le)
  have hq : (k : ℝ) ≤ 8 * (q : ℝ) := by
    exact_mod_cast (show k ≤ 8 * q by dsimp [q]; omega)
  rw [timeGram_det]
  change _ ≤ ∑ i, ∑ j, gapTerm u i j
  calc
    _ ≤ (q : ℝ) ^ 2 * (k / 2 * d) ^ 2 := by gcongr; linarith only [hq]
    _ = ∑ _a : Fin q, ∑ _b : Fin q, (k / 2 * d) ^ 2 := by simp; ring
    _ ≤ ∑ a, ∑ b, gapTerm u (lo a) (hi b) := sum_le_sum fun a _ => sum_le_sum fun b _ => hpair a b
    _ ≤ ∑ a, ∑ j, gapTerm u (lo a) j := sum_le_sum fun a _ =>
      sum_embedding_le hi _ (gapTerm_nonneg u (lo a))
    _ ≤ _ := sum_embedding_le lo _ fun i => sum_nonneg fun j _ => gapTerm_nonneg u i j

/-- Coercivity of the time block in quadratic-form coordinates. -/
theorem time_energy_lower {k : ℕ} (hk : 8 ≤ k) (u : Fin k → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ i, |u i| ≤ 1) (hgap : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i)
    (p q : ℝ) : (k : ℝ) ^ 3 * d ^ 2 / 512 * (p ^ 2 + q ^ 2) ≤ ∑ i, (p + u i * q) ^ 2 := by
  have hdet := quarter_det_lower hk u hd hgap
  have htr : (k : ℝ) + (∑ i, u i ^ 2) ≤ 2 * k := by
    have h := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    simp only [sq_abs, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  have hform : (timeGram u).det * (p ^ 2 + q ^ 2) ≤
      ((k : ℝ) + ∑ i, u i ^ 2) * ∑ i, (p + u i * q) ^ 2 := by
    simp [timeGram, det_fin_two, energy_expand]
    nlinarith only [sq_nonneg ((k : ℝ) * p + (∑ i, u i) * q),
      sq_nonneg ((∑ i, u i) * p + (∑ i, u i ^ 2) * q)]
  have hcalc := (mul_le_mul_of_nonneg_right hdet (by positivity : 0 ≤ p ^ 2 + q ^ 2)).trans
    (hform.trans (mul_le_mul_of_nonneg_right htr (sum_nonneg fun i _ => sq_nonneg _)))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_left (a := 2 * (k : ℝ)) _ (by positivity)
  linarith only [hcalc]

/-- An unordered finite set of labelled marks. Only pairwise separation on this
wire is required, not separation of all times in the crop. -/
theorem time_energy_lower_finset {α : Type*} (s : Finset α) (u : α → ℝ)
    (hk : 8 ≤ s.card) {d : ℝ} (hd : 0 ≤ d) (hu : ∀ i ∈ s, |u i| ≤ 1)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |u j - u i|) (p q : ℝ) :
    (s.card : ℝ) ^ 3 * d ^ 2 / 512 * (p ^ 2 + q ^ 2) ≤ ∑ i ∈ s, (p + u i * q) ^ 2 := by
  classical
  let base : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let e := (Tuple.sort (fun i => u (base i))).trans base
  have hm : Monotone (fun i => u (e i)) := Tuple.monotone_sort (fun i => u (base i))
  have hg (i j : Fin s.card) (hij : j.val = i.val + 1) : d ≤ u (e j) - u (e i) := by
    have hlt : i < j := by change i.val < j.val; omega
    have hne : (e i : α) ≠ e j := fun h => hlt.ne (e.injective (Subtype.ext h))
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hm hlt.le))] using
      hgap _ (e i).property _ (e j).property hne
  apply (time_energy_lower hk (fun i => u (e i)) hd (fun i => hu _ (e i).property) hg p q).trans_eq
  exact (e.sum_comp (fun a : s => (p + u a * q) ^ 2)).trans (by simpa using sum_attach s (fun a => (p + u a * q) ^ 2))

end

end E101.Gram
