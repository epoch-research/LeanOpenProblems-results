import Submission.EG.Interface

/-! # Simultaneous rounding of nonnegative integer loads

A kernel move among the fractional coordinates preserves every row and sends at least
one coordinate to a box face. We include a constant row before rounding down, to
bound both the loss of cardinality and the load in each cell.
-/

namespace Research184.Shadows
open Finset
open scoped Classical

private noncomputable def frac {V : Type*} (A : Finset V) (x : V → ℚ) : Finset V :=
  A.filter fun v => 0 < x v ∧ x v < 1

/-- Move in the given nonzero direction until the first coordinate hits the boundary. -/
private theorem hit_face {V : Type*} (S : Finset V) (x d : V → ℚ)
    (hx : ∀ v ∈ S, 0 < x v ∧ x v < 1) (hd : ∃ v ∈ S, d v ≠ 0) :
    ∃ r : ℚ, (∀ v ∈ S, 0 ≤ x v + r * d v ∧ x v + r * d v ≤ 1) ∧
      ∃ v ∈ S, x v + r * d v = 0 ∨ x v + r * d v = 1 := by
  let Z := S.filter fun v => d v ≠ 0
  let step (v : V) := if 0 < d v then (1 - x v) / d v else x v / (-d v)
  obtain ⟨v, hv, hvd⟩ := hd
  obtain ⟨k, hk, hmin⟩ := Z.exists_min_image step ⟨v, mem_filter.mpr ⟨hv, hvd⟩⟩
  obtain ⟨hkS, hk0⟩ := mem_filter.mp hk
  have hstep_pos : 0 < step k := by
    have h := hx k hkS
    dsimp [step]; split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · exact div_pos h.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hk0))
  refine ⟨step k, ?_, k, hkS, ?_⟩
  · intro v hv
    have hh := hx v hv
    rcases lt_trichotomy (d v) 0 with hneg | hzero | hpos
    · have h := hmin v (mem_filter.mpr ⟨hv, hneg.ne⟩)
      rw [show step v = x v / (-d v) by simp [step, not_lt.mpr hneg.le], le_div_iff₀ (neg_pos.mpr hneg)] at h
      constructor
      · linarith
      · linarith [mul_nonpos_of_nonneg_of_nonpos hstep_pos.le hneg.le]
    · simp [hzero, hh.1.le, hh.2.le]
    · have h := hmin v (mem_filter.mpr ⟨hv, hpos.ne'⟩)
      rw [show step v = (1 - x v) / d v by simp [step, hpos], le_div_iff₀ hpos] at h
      constructor
      · linarith [mul_nonneg hstep_pos.le hpos.le]
      · linarith
  · by_cases hpos : 0 < d k
    · right; simp [step, hpos, hk0]
    · left; simp [step, hpos, div_neg, hk0]

/-- Eliminate all but `card I` fractional coordinates without changing the row sums. -/
private theorem thin_box {V I : Type*} [Fintype I] (A : Finset V) (a : V → I → ℚ)
    (x : V → ℚ) (hx : ∀ v ∈ A, 0 ≤ x v ∧ x v ≤ 1) :
    ∃ y : V → ℚ, (∀ v ∈ A, 0 ≤ y v ∧ y v ≤ 1) ∧
      (∑ v ∈ A, y v • a v) = (∑ v ∈ A, x v • a v) ∧
      (frac A y).card ≤ Fintype.card I := by
  classical
  induction x using (measure (fun x => (frac A x).card)).wf.induction with
  | h x ih =>
    let S := frac A x
    by_cases hsmall : S.card ≤ Fintype.card I
    · exact ⟨x, hx, rfl, hsmall⟩
    have hdep : ¬LinearIndepOn ℚ a (S : Set V) := by
      intro h
      have h' := h.fintype_card_le_finrank
      simp only [Finset.coe_sort_coe, Fintype.card_coe, Module.finrank_pi] at h'
      exact hsmall h'
    rw [linearIndepOn_finset_iff] at hdep
    push Not at hdep
    obtain ⟨d, hker, hd⟩ := hdep
    obtain ⟨r, hr, k, hk, hface⟩ := hit_face S x d (fun v hv => (mem_filter.mp hv).2) hd
    let y v := if v ∈ S then x v + r * d v else x v
    have hy v (hv : v ∈ A) : 0 ≤ y v ∧ y v ≤ 1 := by
      by_cases h : v ∈ S
      · simpa [y, h] using hr v h
      · simpa [y, h] using hx v hv
    have hsub : frac A y ⊆ S := by
      intro v hv
      by_contra h
      obtain ⟨hvA, hfrac⟩ := mem_filter.mp hv
      exact h (mem_filter.mpr ⟨hvA, by simpa [y, h] using hfrac⟩)
    have hlt : (frac A y).card < S.card := by
      apply card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨k, hk, ?_⟩)
      intro h
      have h' := (mem_filter.mp h).2
      simp only [y, if_pos hk] at h'
      rcases hface with he | he <;> linarith [h'.1, h'.2]
    have hSA : S ⊆ A := filter_subset ..
    have hsum : (∑ v ∈ A, y v • a v) = ∑ v ∈ A, x v • a v := by
      rw [← sum_sdiff (f := fun v => y v • a v) hSA, ← sum_sdiff (f := fun v => x v • a v) hSA]
      congr 1
      · exact sum_congr rfl fun v hv => by simp [y, (mem_sdiff.mp hv).2]
      · calc
          _ = ∑ v ∈ S, (x v • a v + r • (d v • a v)) :=
            sum_congr rfl fun v hv => by simp [y, hv, add_smul, mul_smul]
          _ = _ := by rw [sum_add_distrib, ← smul_sum, hker, smul_zero, add_zero]
    obtain ⟨z, hz, heq, hsize⟩ := ih y hlt hy
    exact ⟨z, hz, heq.trans hsum, hsize⟩

/-- Round the constant quarter-vector on `A` down to a set. All load bounds hold
simultaneously; the additive loss of size is at most the number of preserved rows. -/
theorem round_quarter {V I : Type*} [Fintype I] (A : Finset V) (w : I → V → ℕ) :
    ∃ B ⊆ A, A.card ≤ 4 * (B.card + (Fintype.card I + 1)) ∧
      ∀ i, 4 * (∑ v ∈ B, w i v) ≤ ∑ v ∈ A, w i v := by
  classical
  let a (v : V) : Option I → ℚ
    | none => 1
    | some i => w i v
  obtain ⟨y, hy, he, hf⟩ := thin_box A a (fun _ => 1/4) (by norm_num)
  have row (i : Option I) : (∑ v ∈ A, y v * a v i) = 1/4 * ∑ v ∈ A, a v i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum] using congrFun he i
  let B := A.filter fun v => y v = 1
  have hBA : B ⊆ A := filter_subset ..
  refine ⟨B, hBA, ?_, ?_⟩
  · have total := row none
    simp [a] at total
    have hm : (∑ v ∈ A, y v) ≤ (B.card : ℚ) + (frac A y).card := by
      simp only [B, frac, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ← sum_add_distrib]
      apply sum_le_sum
      intro v hv
      have h := hy v hv
      split_ifs <;> grind
    have hs : (A.card : ℚ) ≤ 4 * ((B.card : ℚ) + (frac A y).card) := by linarith
    have hs' : A.card ≤ 4 * (B.card + (frac A y).card) := by exact_mod_cast hs
    simp only [Fintype.card_option] at hf
    omega
  · intro i
    have hsum : (∑ v ∈ B, (w i v : ℚ)) ≤ ∑ v ∈ A, y v * (w i v : ℚ) := calc
      _ = ∑ v ∈ B, y v * (w i v : ℚ) := sum_congr rfl fun v hv => by
        simp [(mem_filter.mp hv).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hBA fun v hv _ => mul_nonneg (hy v hv).1 (by positivity)
    have heq := row (some i)
    change (∑ v ∈ A, y v * (w i v : ℚ)) = 1/4 * ∑ v ∈ A, (w i v : ℚ) at heq
    have hh : 4 * (∑ v ∈ B, (w i v : ℚ)) ≤ ∑ v ∈ A, (w i v : ℚ) := by linarith
    exact_mod_cast hh

end Research184.Shadows
