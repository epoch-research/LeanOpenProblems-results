import Submission.WalkBase

/-!
# Binary blocks for sum-distinct sets

Expand each certified pair coefficient in binary, with a separate slot for the low
weight. A signed relation on the expanded weights descends to the walk certificate.
-/

namespace E1

open Finset

private def blockIndex (k h : ℕ) : Finset (ℕ × ℕ) :=
  range k ×ˢ range (h + 1)

private def blockWeight {W : Walk} {h : ℕ} (P : Pot W h) : ℕ × ℕ → ℤ
  | (i, 0) => low P i
  | (i, j + 1) => 2 ^ j * pair P i

/-- The leading nonzero signed digit outweighs all smaller digits. -/
private theorem binary_digits (h : ℕ) (d : ℕ → ℤ) (hd : ∀ j < h, -1 ≤ d j ∧ d j ≤ 1) :
    let s := ∑ j ∈ range h, d j * (2 : ℤ) ^ j
    (-T h < s ∧ s < T h) ∧ (s = 0 → ∀ j < h, d j = 0) := by
  dsimp only [T]
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨⟨hl, hu⟩, hzero⟩ := ih (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    have hh := hd h h.lt_succ_self
    have hdigit : d h = -1 ∨ d h = 0 ∨ d h = 1 := by omega
    have hpow : 0 < (2 : ℤ) ^ h := by positivity
    simp only [sum_range_succ, pow_succ]
    constructor
    · rcases hdigit with e | e | e <;> simp only [e, neg_one_mul, zero_mul, one_mul, add_zero] <;>
        constructor <;> omega
    · intro he j hj
      have e : d h = 0 := by
        rcases hdigit with e | e | e <;> simp only [e, neg_one_mul, one_mul] at he ⊢ <;> omega
      rw [e, zero_mul, add_zero] at he
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hzero he j hj
      · exact e

private def NoRelation {α : Type*} (s : Finset α) (w : α → ℤ) : Prop :=
  ∀ d : α → ℤ, (∀ x ∈ s, -1 ≤ d x ∧ d x ≤ 1) →
    (∑ x ∈ s, d x * w x) = 0 → ∀ x ∈ s, d x = 0

private theorem block_noRelation {W : Walk} {h : ℕ} (P : Pot W h)
    (cert : ∀ z v : ℕ → ℤ, (∀ i < W.k, -1 ≤ z i ∧ z i ≤ 1) →
      (∀ i < W.k, -T h < v i ∧ v i < T h) →
      (∑ i ∈ range W.k, (z i * low P i + v i * pair P i)) = 0 →
      ∀ i < W.k, z i = 0 ∧ v i = 0) : NoRelation (blockIndex W.k h) (blockWeight P) := by
  intro d hd he
  let z (i : ℕ) := d (i, 0)
  let v (i : ℕ) := ∑ j ∈ range h, d (i, j + 1) * (2 : ℤ) ^ j
  have hz (i : ℕ) (hi : i < W.k) : -1 ≤ z i ∧ z i ≤ 1 :=
    hd (i, 0) (by simp [blockIndex, hi])
  have hv (i : ℕ) (hi : i < W.k) :
      (-T h < v i ∧ v i < T h) ∧ (v i = 0 → ∀ j < h, d (i, j + 1) = 0) :=
    binary_digits h (fun j => d (i, j + 1)) fun j hj => hd (i, j + 1) (by simp [blockIndex, hi, hj])
  have hs : (∑ i ∈ range W.k, (z i * low P i + v i * pair P i)) = 0 := by
    rw [blockIndex, sum_product] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro i _
    rw [sum_range_succ' _ h]
    simp [z, v, blockWeight, sum_mul, mul_assoc, add_comm]
  have hzero := cert z v hz (fun i hi => (hv i hi).1) hs
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ : i < W.k ∧ j < h + 1 := by simpa [blockIndex] using hij
  cases j with
  | zero => exact (hzero i hi).1
  | succ j => exact (hv i hi).2 (hzero i hi).2 j (Nat.lt_of_succ_lt_succ hj)

private theorem block_bound {W : Walk} {h : ℕ} (P : Pot W h) (x : ℕ × ℕ)
    (hx : x ∈ blockIndex W.k h) : (blockWeight P x).natAbs ≤ P.M + 4 * P.C := by
  obtain ⟨i, j⟩ := x
  obtain ⟨hi, hj⟩ : i < W.k ∧ j < h + 1 := by simpa [blockIndex] using hx
  have hKi := P.bounds i (by omega)
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  cases j with
  | zero =>
    have hKpos := P.bounds (W.pos i) (W.pos_bound i hi)
    change |(P.M : ℤ) + P.K (W.pos i) - P.K i| ≤ (P.M : ℤ) + 4 * P.C
    rw [abs_le]
    omega
  | succ j =>
    have hKnext := P.bounds (i + 1) (by omega)
    have he := P.eqn i hi
    unfold B at he
    have hpair : T h * pair P i = 3 * P.K i - P.K (i + 1) -
        (if i = 0 then (P.M : ℤ) else 0) := by
      unfold pair
      linear_combination -he
    have hb : |T h * pair P i| ≤ (P.M : ℤ) + 4 * P.C := by
      rw [hpair, abs_le]
      split <;> omega
    have ht : 0 ≤ T h := by unfold T; positivity
    rw [abs_mul, abs_of_nonneg ht] at hb
    change |(2 : ℤ) ^ j * pair P i| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ j)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hb
    exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : j ≤ h)

/-- Negating the coefficient at each negative weight preserves the coefficient bounds. -/
private theorem natAbs_noRelation {α : Type*} {s : Finset α} {w : α → ℤ} (hw : NoRelation s w) :
    NoRelation s (fun x => ((w x).natAbs : ℤ)) := by
  intro d hd he x hx
  let e (y : α) := if w y < 0 then -d y else d y
  have heb (y : α) (hy : y ∈ s) : -1 ≤ e y ∧ e y ≤ 1 := by
    have := hd y hy
    dsimp [e]
    split <;> omega
  have hes : (∑ y ∈ s, e y * w y) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) he
    intro y _
    simp only [Int.natCast_natAbs]
    by_cases hy : w y < 0
    · simp [e, hy, abs_of_neg hy]
    · simp [e, hy, abs_of_nonneg (le_of_not_gt hy)]
  have hzero := hw e heb hes x hx
  by_cases hy : w x < 0 <;> simpa [e, hy] using hzero

private theorem eq_of_subset_sum_eq {α : Type*} {s b c : Finset α} {f : α → ℕ}
    (hf : NoRelation s (fun x => (f x : ℤ))) (hb : b ⊆ s) (hc : c ⊆ s)
    (he : b.sum f = c.sum f) : b = c := by
  classical
  let d (x : α) : ℤ := (if x ∈ b then 1 else 0) - (if x ∈ c then 1 else 0)
  have hd (x : α) (_ : x ∈ s) : -1 ≤ d x ∧ d x ≤ 1 := by
    by_cases h : x ∈ b <;> by_cases h' : x ∈ c <;> simp [d, h, h']
  have hs : (∑ x ∈ s, d x * (f x : ℤ)) = 0 := by
    simp only [d, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem,
      inter_eq_right.mpr hb, inter_eq_right.mpr hc, ← Nat.cast_sum, he, sub_self]
  ext x
  by_cases hx : x ∈ s
  · have hzero := hf d hd hs x hx
    by_cases h : x ∈ b <;> by_cases h' : x ∈ c <;> simp [d, h, h'] at hzero ⊢
  · exact ⟨fun h => (hx (hb h)).elim, fun h => (hx (hc h)).elim⟩

/-- The absolute values of the indexed binary weights form a sum-distinct set. -/
theorem makeSet {W : Walk} {h : ℕ} (P : Pot W h)
    (cert : ∀ z v : ℕ → ℤ, (∀ i < W.k, -1 ≤ z i ∧ z i ≤ 1) →
      (∀ i < W.k, -T h < v i ∧ v i < T h) →
      (∑ i ∈ Finset.range W.k, (z i * low P i + v i * pair P i)) = 0 →
      ∀ i < W.k, z i = 0 ∧ v i = 0) :
    ∃ A : Finset ℕ, A.card = W.k * (h + 1) ∧ A ⊆ Finset.Icc 1 (P.M + 4 * P.C) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let s := blockIndex W.k h
  let f (x : ℕ × ℕ) := (blockWeight P x).natAbs
  have hf : NoRelation s (fun x => (f x : ℤ)) := natAbs_noRelation (block_noRelation P cert)
  have hsum {b c : Finset (ℕ × ℕ)} (hb : b ⊆ s) (hc : c ⊆ s) (he : b.sum f = c.sum f) :
      b = c := eq_of_subset_sum_eq hf hb hc he
  have hinj : Set.InjOn f s := by
    intro x hx y hy he
    exact singleton_inj.mp (hsum (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (by simpa using he))
  refine ⟨s.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    simp [s, blockIndex]
  · refine image_subset_iff.mpr fun x hx => mem_Icc.mpr ⟨?_, block_bound P x hx⟩
    apply Nat.pos_of_ne_zero
    intro he
    exact (singleton_ne_empty x) (hsum (singleton_subset_iff.mpr hx) (empty_subset _)
      (by simpa using he))
  · rintro ⟨S, hS⟩ ⟨U, hU⟩ he
    change S.sum id = U.sum id at he
    obtain ⟨b, hb, eb⟩ := subset_image_iff.mp (mem_powerset.mp hS)
    obtain ⟨c, hc, ec⟩ := subset_image_iff.mp (mem_powerset.mp hU)
    rw [← eb, ← ec, sum_image (hinj.mono hb), sum_image (hinj.mono hc)] at he
    exact Subtype.ext (eb.symm.trans ((congrArg (Finset.image f) (hsum hb hc he)).trans ec))

end E1
