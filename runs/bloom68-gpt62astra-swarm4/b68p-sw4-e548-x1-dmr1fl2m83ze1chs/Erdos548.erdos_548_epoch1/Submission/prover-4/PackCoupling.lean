import Submission.PackDefs

/-! Off-diagonal rational couplings with a charge for one extra atom in every row and column. -/

open scoped BigOperators

namespace Erdos548.Pack

section

variable {W : Type*} [Fintype W] [DecidableEq W]

private def atom (A : Finset W) (i : W) : ℚ := if i ∈ A then 1 else 0

@[simp] private theorem sum_atom (A : Finset W) : (∑ i, atom A i) = A.card := by
  simp [atom]

/-- To prove an additive conic property of budget/vector pairs, it is enough to prove it
for constant layers on sets, with one extra copy of the layer height in their budget. -/
private theorem layers (P : ℚ → (W → ℚ) → Prop)
    (layer : ∀ (A : Finset W) (d : ℚ), 0 ≤ d →
      P ((A.card + 1 : ℚ) * d) (fun i => d * atom A i))
    (add : ∀ {h k : ℚ} {p q : W → ℚ}, P h p → P k q → P (h + k) (fun i => p i + q i))
    {h : ℚ} {p : W → ℚ} (hh : 0 ≤ h) (hp : ∀ i, 0 ≤ p i)
    (cap : ∀ i, (∑ x, p x) + p i ≤ h) : P h p := by
  let supp (v : W → ℚ) := Finset.univ.filter (fun i => 0 < v i)
  have mem (v : W → ℚ) (i : W) : i ∈ supp v ↔ 0 < v i := by simp [supp]
  suffices ∀ (n : ℕ) (k : ℚ) (v : W → ℚ), (supp v).card = n → 0 ≤ k →
      (∀ i, 0 ≤ v i) → (∀ i, (∑ x, v x) + v i ≤ k) → P k v by
    exact this _ _ _ rfl hh hp cap
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k v hn hk hv hvk
    let A := supp v
    have hout (i : W) (hi : i ∉ A) : v i = 0 :=
      le_antisymm (le_of_not_gt (fun ht => hi ((mem v i).2 ht))) (hv i)
    by_cases hA : A.Nonempty
    · obtain ⟨a, ha, hmin⟩ := A.exists_min_image v hA
      let d := v a
      have hd : 0 ≤ d := hv a
      let w := fun i => v i - d * atom A i
      have win (i : W) (hi : i ∈ A) : w i = v i - d := by simp [w, atom, hi]
      have wout (i : W) (hi : i ∉ A) : w i = 0 := by simp [w, hout i hi, atom, hi]
      have hw (i : W) : 0 ≤ w i := by
        by_cases hi : i ∈ A
        · rw [win i hi]; exact sub_nonneg.mpr (hmin i hi)
        · rw [wout i hi]
      have sw : (∑ x, w x) = (∑ x, v x) - d * A.card := by
        simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_atom]
      let b := k - (A.card + 1 : ℚ) * d
      have hwk (i : W) : (∑ x, w x) + w i ≤ b := by
        rw [sw]; dsimp only [b]
        by_cases hi : i ∈ A
        · rw [win i hi]; linarith [hvk i]
        · rw [wout i hi]; change _ ≤ k - (A.card + 1 : ℚ) * v a
          dsimp only [d]; linarith [hvk a]
      have hb : 0 ≤ b := by
        exact (add_nonneg (Finset.sum_nonneg (fun i _ => hw i)) (hw a)).trans (hwk a)
      have hlt : (supp w).card < n := by
        rw [← hn]; apply Finset.card_lt_card
        apply Finset.ssubset_iff_exists_subset_erase.mpr
        refine ⟨a, ha, ?_⟩
        intro i hi
        have hiw := (mem w i).1 hi
        apply Finset.mem_erase.mpr
        constructor
        · rintro rfl
          simp [win i ha, d] at hiw
        · by_contra hnot
          simp [wout i hnot] at hiw
      have hrec := ih _ hlt b w rfl hb hw hwk
      have hsum := add hrec (layer A d hd)
      have hek : b + (A.card + 1 : ℚ) * d = k := sub_add_cancel _ _
      have hev : (fun i => w i + d * atom A i) = v := funext (fun _ => sub_add_cancel _ _)
      rwa [hek, hev] at hsum
    · have hz : v = fun _ => 0 := funext (fun i => hout i (fun hi => hA ⟨i, hi⟩))
      rw [hz]
      simpa [atom] using layer ∅ k hk

/-- Homogenization in both inputs: the budget on the opposite side multiplies each cap. -/
private def Joint (h k : ℚ) (p q : W → ℚ) : Prop :=
  ∃ J : W → W → ℚ, (∀ i j, 0 ≤ J i j) ∧ (∀ i, J i i = 0) ∧
    (∀ i j, (∑ y, J i y) + J i j ≤ k * p i) ∧
    (∀ i j, (∑ x, J x j) + J i j ≤ h * q j) ∧
    k * (∑ x, p x) + h * (∑ y, q y) - h * k ≤ ∑ i, ∑ j, J i j

omit [Fintype W] in
private theorem atom_inter (A B : Finset W) (i : W) :
    atom (A ∩ B) i = atom A i * atom B i := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [atom, ha, hb]

omit [Fintype W] in
private theorem atom_nonneg (A : Finset W) (i : W) : 0 ≤ atom A i := by
  unfold atom; split <;> norm_num

/-- The indicator of the off-diagonal part of `A × B`, written subtractively for summing. -/
private def rect (A B : Finset W) (i j : W) : ℚ :=
  atom A i * atom B j - (if j = i then atom (A ∩ B) i else 0)

omit [Fintype W] in
private theorem rect_eq (A B : Finset W) (i j : W) :
    rect A B i j = if i = j then 0 else atom A i * atom B j := by
  by_cases h : i = j
  · subst j; simp [rect, atom_inter]
  · simp [rect, h, Ne.symm h]

omit [Fintype W] in
private theorem rect_bounds (A B : Finset W) (i j : W) :
    0 ≤ rect A B i j ∧ rect A B i j ≤ atom A i := by
  rw [rect_eq]
  split
  · exact ⟨le_rfl, atom_nonneg A i⟩
  · by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;> simp [atom, hi, hj]

omit [Fintype W] in
private theorem rect_swap (A B : Finset W) (i j : W) : rect A B i j = rect B A j i := by
  by_cases h : i = j
  · subst j; simp [rect_eq]
  · simp [rect_eq, h, Ne.symm h, mul_comm]

private theorem rect_row (A B : Finset W) (i : W) :
    (∑ j, rect A B i j) = atom A i * B.card - atom (A ∩ B) i := by
  simp [rect, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem rect_total (A B : Finset W) :
    (∑ i, ∑ j, rect A B i j) = (A.card : ℚ) * B.card - (A ∩ B).card := by
  simp only [rect_row, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_atom]

/-- Each allowed pair gets one unit, and the off-diagonal of the common square shares a bonus.
Rational division is total: the bonus is zero when the intersection is empty. -/
private def kernel (A B : Finset W) (i j : W) : ℚ :=
  rect A B i j + rect (A ∩ B) (A ∩ B) i j / (A ∩ B).card

omit [Fintype W] in
private theorem kernel_swap (A B : Finset W) (i j : W) : kernel A B i j = kernel B A j i := by
  simp only [kernel, Finset.inter_comm B A]
  rw [rect_swap A B i j, rect_swap (A ∩ B) (A ∩ B) i j]

private theorem kernel_row_cap (A B : Finset W) (i j : W) :
    (∑ y, kernel A B i y) + kernel A B i j ≤ (B.card + 1 : ℚ) * atom A i := by
  let C := A ∩ B
  let c : ℚ := C.card
  let x := atom C i
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hx : 0 ≤ x := atom_nonneg C i
  have hcorr : (x * c - x) / c + x / c ≤ x := by
    rw [← add_div, sub_add_cancel]
    by_cases h : c = 0
    · simpa [h] using hx
    · simp [h]
  calc
    _ = atom A i * B.card - x + (x * c - x) / c +
          (rect A B i j + rect C C i j / c) := by
      simp only [kernel, Finset.sum_add_distrib, ← Finset.sum_div, rect_row, Finset.inter_self,
        C, c, x]
    _ ≤ (B.card + 1 : ℚ) * atom A i := by
      have he : rect C C i j / c ≤ x / c := div_le_div_of_nonneg_right (rect_bounds C C i j).2 hc
      linarith only [hcorr, (rect_bounds A B i j).2, he]

private theorem kernel_mass (A B : Finset W) :
    (A.card : ℚ) * B.card - 1 ≤ ∑ i, ∑ j, kernel A B i j := by
  simp only [kernel, Finset.sum_add_distrib, ← Finset.sum_div, rect_total, Finset.inter_self]
  let c : ℚ := (A ∩ B).card
  change _ ≤ (A.card : ℚ) * B.card - c + (c * c - c) / c
  by_cases h : c = 0
  · simp [h]
  · rw [show (c * c - c) / c = c - 1 from (div_eq_iff h).2 (by ring)]
    linarith

private theorem joint_atoms (A B : Finset W) :
    Joint (A.card + 1 : ℚ) (B.card + 1 : ℚ) (atom A) (atom B) := by
  refine ⟨kernel A B, ?_, ?_, kernel_row_cap A B, ?_, ?_⟩
  · intro i j
    exact add_nonneg (rect_bounds A B i j).1
      (div_nonneg (rect_bounds (A ∩ B) (A ∩ B) i j).1 (Nat.cast_nonneg _))
  · intro i; simp [kernel, rect_eq]
  · intro i j
    simp_rw [kernel_swap A B]; exact kernel_row_cap B A j i
  · simp only [sum_atom]
    convert kernel_mass A B using 1; ring

omit [DecidableEq W] in
private theorem joint_swap {h k : ℚ} {p q : W → ℚ} (m : Joint h k p q) : Joint k h q p := by
  obtain ⟨J, hn, hd, hr, hc, ht⟩ := m
  refine ⟨fun i j => J j i, fun i j => hn j i, hd, fun i j => hc j i, fun i j => hr j i, ?_⟩
  rw [Finset.sum_comm]
  linarith only [ht]

omit [DecidableEq W] in
private theorem joint_scale {h k d : ℚ} {p q : W → ℚ} (m : Joint h k p q) (hd : 0 ≤ d) :
    Joint (h * d) k (fun i => d * p i) q := by
  obtain ⟨J, hn, hz, hr, hc, ht⟩ := m
  refine ⟨fun i j => d * J i j, fun i j => mul_nonneg hd (hn i j), ?_, ?_, ?_, ?_⟩
  · intro i; simp [hz]
  · intro i j; rw [← Finset.mul_sum, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (hr i j) hd).trans_eq (by ring)
  · intro i j; rw [← Finset.mul_sum, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (hc i j) hd).trans_eq (by ring)
  · simp only [← Finset.mul_sum]
    calc
      _ = d * (k * (∑ x, p x) + h * (∑ y, q y) - h * k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hd

omit [DecidableEq W] in
private theorem joint_add {h₁ h₂ k : ℚ} {p₁ p₂ q : W → ℚ}
    (m₁ : Joint h₁ k p₁ q) (m₂ : Joint h₂ k p₂ q) :
    Joint (h₁ + h₂) k (fun i => p₁ i + p₂ i) q := by
  obtain ⟨J₁, hn₁, hz₁, hr₁, hc₁, ht₁⟩ := m₁
  obtain ⟨J₂, hn₂, hz₂, hr₂, hc₂, ht₂⟩ := m₂
  refine ⟨fun i j => J₁ i j + J₂ i j, fun i j => add_nonneg (hn₁ i j) (hn₂ i j), ?_, ?_, ?_, ?_⟩
  · intro i; simp [hz₁, hz₂]
  · intro i j; rw [Finset.sum_add_distrib]; linarith only [hr₁ i j, hr₂ i j]
  · intro i j; rw [Finset.sum_add_distrib]; linarith only [hc₁ i j, hc₂ i j]
  · simp only [Finset.sum_add_distrib]; linarith only [ht₁, ht₂]

private theorem joint_all {h k : ℚ} {p q : W → ℚ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (pc : ∀ i, (∑ x, p x) + p i ≤ h) (qc : ∀ j, (∑ y, q y) + q j ≤ k) :
    Joint h k p q := by
  have fixed (B : Finset W) : Joint h (B.card + 1 : ℚ) p (atom B) :=
    layers (fun b v => Joint b (B.card + 1 : ℚ) v (atom B))
      (fun A _ hd => joint_scale (joint_atoms A B) hd) (fun m₁ m₂ => joint_add m₁ m₂) hh hp pc
  exact joint_swap (layers (fun b v => Joint b h v p)
    (fun B _ hd => joint_scale (joint_swap (fixed B)) hd) (fun m₁ m₂ => joint_add m₁ m₂) hk hq qc)

end

/-- Two admissible extension vectors admit an off-diagonal coupling preserving the row and
column caps, at a cost of at most their common budget in the mass lower bound. -/
theorem coupling {W : Type*} [Fintype W] : Coupling W := by
  classical
  intro h p q hh hp hq pc qc
  rcases eq_or_lt_of_le hh with hzero | hpos
  · subst h
    have zero (v : W → ℚ) (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, (∑ x, v x) + v i ≤ 0) :
        v = fun _ => 0 := by
      funext i
      have ht : 0 ≤ ∑ x, v x := Finset.sum_nonneg (fun x _ => hv x)
      exact le_antisymm (by linarith [hc i]) (hv i)
    rw [zero p hp pc, zero q hq qc]
    refine ⟨fun _ _ => 0, ?_⟩
    simp
  · obtain ⟨J, hn, hz, hr, hc, ht⟩ := joint_all hh hh hp hq pc qc
    refine ⟨fun i j => J i j / h, fun i j => div_nonneg (hn i j) hh, ?_, ?_, ?_, ?_⟩
    · intro i; simp [hz]
    · intro i j; rw [← Finset.sum_div, ← add_div, div_le_iff₀ hpos]
      simpa only [mul_comm h (p i)] using hr i j
    · intro i j; rw [← Finset.sum_div, ← add_div, div_le_iff₀ hpos]
      simpa only [mul_comm h (q j)] using hc i j
    · simp only [← Finset.sum_div, le_div_iff₀ hpos]
      linarith only [ht]

end Erdos548.Pack
