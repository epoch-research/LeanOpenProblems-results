import Submission.E773.GramDefs
import Submission.E773.Parity

/-! # Interval peaks from a matched parity target

Both atoms have a large mean on the same parity class. For each atom, removing
that parity projection chooses a linear shift `0` or `1/2`. Splitting the
punctured signed box then gives a full interval of length `rootN Y`.
-/

noncomputable section
namespace E773.Gram
open Finset

/-- A shifted chirp with a large unnormalized sum on an interval inside the signed box. -/
def IntervalPeak (Y D : ℕ) (a : Atom) : Prop :=
  ∃ (s : ℝ) (z : ℤ), (s = 0 ∨ s = 1/2) ∧
    (∀ i ∈ Ico z (z + (rootN Y : ℤ)), |(i : ℝ)| ≤ (rootN Y : ℝ)) ∧
    (rootN Y : ℝ) / (8 * (D : ℝ)) ≤
      ‖∑ i ∈ Ico z (z + (rootN Y : ℤ)), chirp a.1 (a.2 + s) i‖

private lemma cut_condition_of_mem_rootBox {Y : ℕ} {z : ℤ} (hz : z ∈ rootBox Y) :
    (z : ℝ) ≠ 0 ∧ |(z : ℝ)| ≤ (rootN Y : ℝ) := by
  simp only [rootBox, intBox, mem_erase, mem_Icc] at hz
  exact ⟨by exact_mod_cast hz.1, abs_le.mpr ⟨by exact_mod_cast hz.2.1, by exact_mod_cast hz.2.2⟩⟩

private lemma val_on_box {Y : ℕ} (a : Atom) {z : ℤ} (hz : z ∈ rootBox Y) :
    val Y a z = chirp a.1 a.2 z := by
  simp [val, cut, cut_condition_of_mem_rootBox hz]

/-- Factorization of the actual complex bilinear target, with no reality assumption. -/
lemma parityTarget_eq_parMean_products (Y : ℕ) (b : Pair) :
    parityTarget Y b = parMean Y false (val Y b.1) * parMean Y false (val Y b.2) +
      parMean Y true (val Y b.1) * parMean Y true (val Y b.2) :=
  (parMean_mul_add_eq_doubleSum Y (val Y b.1) (val Y b.2)).symm

/-- Each parity projection has norm at most two under the `1 / rootN` normalization. -/
lemma norm_parMean_val_le_two {Y : ℕ} (hY : 0 < Y) (a : Atom) (t : Bool) :
    ‖parMean Y t (val Y a)‖ ≤ 2 := by
  have hN : 0 < (rootN Y : ℝ) := by exact_mod_cast (pow_pos hY 100)
  have hzero : (0 : ℤ) ∈ intBox (rootN Y) := mem_Icc.mpr ⟨by simp, by simp⟩
  have hc : (rootBox Y).card = 2 * rootN Y := by
    rw [rootBox, card_erase_of_mem hzero, intBox, Int.card_Icc]
    omega
  let S := (rootBox Y).filter (fun z => z % 2 = if t then 1 else 0)
  have hs : S.card ≤ 2 * rootN Y := (card_filter_le ..).trans_eq hc
  rw [parMean, norm_div, Complex.norm_natCast, div_le_iff₀ hN]
  calc
    ‖∑ z ∈ S, val Y a z‖ ≤ ∑ z ∈ S, ‖val Y a z‖ := norm_sum_le ..
    _ = ∑ _z ∈ S, (1 : ℝ) := by
      refine sum_congr rfl fun z hz => ?_
      rw [val_on_box a (mem_filter.mp hz).1]
      exact Complex.norm_exp_ofReal_mul_I _
    _ = (S.card : ℝ) := by simp
    _ ≤ 2 * (rootN Y : ℝ) := by exact_mod_cast hs

private lemma half_le_one_of_le_add {x u v : ℝ} (h : x ≤ u + v) :
    x/2 ≤ u ∨ x/2 ≤ v := by
  by_contra! hn
  linarith only [h, hn.1, hn.2]

/-- A single parity tag works for both atoms, before either interval is chosen. -/
lemma parityTarget_common_tag {Y D : ℕ} {b : Pair} (hY : 0 < Y)
    (h : 1/(D : ℝ) ≤ ‖parityTarget Y b‖) :
    ∃ t : Bool, 1/(4*(D : ℝ)) ≤ ‖parMean Y t (val Y b.1)‖ ∧
      1/(4*(D : ℝ)) ≤ ‖parMean Y t (val Y b.2)‖ := by
  let p (a : Atom) (t : Bool) := parMean Y t (val Y a)
  rw [parityTarget_eq_parMean_products] at h
  have hsum : 1/(D : ℝ) ≤ ‖p b.1 false‖ * ‖p b.2 false‖ + ‖p b.1 true‖ * ‖p b.2 true‖ :=
    h.trans ((norm_add_le _ _).trans_eq (by simp [p]))
  obtain ⟨t, ht⟩ : ∃ t : Bool, 1/(D : ℝ)/2 ≤ ‖p b.1 t‖ * ‖p b.2 t‖ := by
    rcases half_le_one_of_le_add hsum with he | ho
    · exact ⟨false, he⟩
    · exact ⟨true, ho⟩
  have hl := ht.trans (mul_le_mul_of_nonneg_left (norm_parMean_val_le_two hY b.2 t)
    (norm_nonneg (p b.1 t)))
  have hr := ht.trans (mul_le_mul_of_nonneg_right (norm_parMean_val_le_two hY b.1 t)
    (norm_nonneg (p b.2 t)))
  refine ⟨t, ?_⟩
  change 1/(4*(D : ℝ)) ≤ ‖p b.1 t‖ ∧ 1/(4*(D : ℝ)) ≤ ‖p b.2 t‖
  rw [show 1/(4*(D : ℝ)) = 1/(D : ℝ)/4 by rw [div_div, mul_comm]]
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

/-- On the summation support, a pure linear twist simply adds to the atom's tilt. -/
lemma corr_val_linear_shift (Y : ℕ) (a : Atom) (s : ℝ) :
    corr Y (val Y a) 0 s = mean Y (chirp a.1 (a.2 + s)) := by
  unfold corr mean
  congr 1
  refine sum_congr rfl fun z hz => ?_
  change val Y a z * chirp 0 s z = _
  rw [val_on_box a hz]
  unfold chirp e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Removing a parity projection costs no height if the linear shift may be chosen. -/
lemma parMean_val_shift (Y : ℕ) (a : Atom) (t : Bool) :
    ∃ s : ℝ, (s = 0 ∨ s = 1/2) ∧
      ‖parMean Y t (val Y a)‖ ≤ ‖mean Y (chirp a.1 (a.2 + s))‖ := by
  have hav : ‖parMean Y t (val Y a)‖ ≤
      (‖corr Y (val Y a) 0 0‖ + ‖corr Y (val Y a) 0 (1/2)‖)/2 := by
    cases t with
    | false =>
      rw [parMean_false_eq_corr, norm_div, Complex.norm_two]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    | true =>
      rw [parMean_true_eq_corr, norm_div, Complex.norm_two]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
  simp only [corr_val_linear_shift] at hav
  by_cases h₀ : ‖parMean Y t (val Y a)‖ ≤ ‖mean Y (chirp a.1 (a.2 + 0))‖
  · exact ⟨0, Or.inl rfl, h₀⟩
  · exact ⟨1/2, Or.inr rfl, by linarith only [hav, not_le.mp h₀]⟩

/-- One of the two nonzero halves of the signed box carries half the full sum's norm. -/
lemma rootSum_half_interval (Y : ℕ) (v : Wave) :
    ∃ z : ℤ, (z = -(rootN Y : ℤ) ∨ z = 1) ∧ Ico z (z + (rootN Y : ℤ)) ⊆ rootBox Y ∧
      ‖∑ i ∈ rootBox Y, v i‖ / 2 ≤ ‖∑ i ∈ Ico z (z + (rootN Y : ℤ)), v i‖ := by
  let N : ℤ := rootN Y
  have hbox : rootBox Y = Ico (-N) 0 ∪ Ico 1 (1 + N) := by
    ext i
    simp only [rootBox, intBox, mem_erase, mem_Icc, mem_union, mem_Ico, N]
    omega
  have hd : Disjoint (Ico (-N) 0) (Ico 1 (1 + N)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    have hneg := (mem_Ico.mp hi).2
    have hpos := (mem_Ico.mp hi').1
    omega
  have hsum : ‖∑ i ∈ rootBox Y, v i‖ ≤ ‖∑ i ∈ Ico (-N) 0, v i‖ + ‖∑ i ∈ Ico 1 (1+N), v i‖ := by
    rw [hbox, sum_union hd]
    exact norm_add_le _ _
  rcases half_le_one_of_le_add hsum with hn | hp
  · refine ⟨-N, Or.inl rfl, ?_, ?_⟩
    · change Ico (-N) (-N+N) ⊆ rootBox Y
      rw [neg_add_cancel, hbox]
      exact subset_union_left
    · simpa only [N, neg_add_cancel] using hn
  · refine ⟨1, Or.inr rfl, ?_, hp⟩
    rw [hbox]
    exact subset_union_right

/-- Pass from a tagged mean of size `1 / (4 D)` to a single signed interval. -/
lemma intervalPeak_of_parMean {Y D : ℕ} {a : Atom} {t : Bool} (hY : 0 < Y) (hD : 0 < D)
    (h : 1/(4*(D : ℝ)) ≤ ‖parMean Y t (val Y a)‖) : IntervalPeak Y D a := by
  obtain ⟨s, hs, hsmean⟩ := parMean_val_shift Y a t
  let v := chirp a.1 (a.2 + s)
  have hN : 0 < (rootN Y : ℝ) := by exact_mod_cast (pow_pos hY 100)
  have hmean : 1/(4*(D : ℝ)) ≤ ‖mean Y v‖ := h.trans hsmean
  rw [mean, norm_div, Complex.norm_natCast, le_div_iff₀ hN] at hmean
  obtain ⟨z, _, hbox, hhalf⟩ := rootSum_half_interval Y v
  refine ⟨s, z, hs, fun i hi => (cut_condition_of_mem_rootBox (hbox hi)).2, ?_⟩
  calc
    (rootN Y : ℝ)/(8*(D : ℝ)) = (1/(4*(D : ℝ)) * (rootN Y : ℝ))/2 := by
      have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp [hd]
      ring
    _ ≤ ‖∑ i ∈ rootBox Y, v i‖ / 2 := div_le_div_of_nonneg_right hmean (by norm_num)
    _ ≤ _ := hhalf

/-- Each coordinate of a significant ordered pair has a full-length shifted interval peak. -/
theorem parityTarget_intervals {Y D : ℕ} {b : Pair} (hY : 0 < Y) (hD : 2 ≤ D)
    (h : 1/(D : ℝ) ≤ ‖parityTarget Y b‖) : IntervalPeak Y D b.1 ∧ IntervalPeak Y D b.2 := by
  obtain ⟨t, h₁, h₂⟩ := parityTarget_common_tag hY h
  have hD' : 0 < D := by omega
  exact ⟨intervalPeak_of_parMean hY hD' h₁, intervalPeak_of_parMean hY hD' h₂⟩

/-- Finset membership version; also covers a pair with two identical coordinates. -/
theorem parityTarget_intervals_mem {Y D : ℕ} {b : Pair} (hY : 0 < Y) (hD : 2 ≤ D)
    (h : 1/(D : ℝ) ≤ ‖parityTarget Y b‖) :
    ∀ a ∈ ({b.1, b.2} : Finset Atom), IntervalPeak Y D a := by
  obtain ⟨h₁, h₂⟩ := parityTarget_intervals hY hD h
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact h₁
  · exact h₂

end E773.Gram
