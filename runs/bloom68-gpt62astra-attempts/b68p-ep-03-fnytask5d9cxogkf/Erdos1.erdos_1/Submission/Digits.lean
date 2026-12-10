import Mathlib

/-! Distinct subset sums from a guarded family of integer weights. -/

namespace DSS

open Finset

/-- The binary number with set bits at precisely the positions in `s`. -/
private def bitSum {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  ∑ b ∈ s.map Fin.valEmbedding, 2 ^ b

private lemma bitSum_lt {k : ℕ} (s : Finset (Fin k)) : bitSum s < 2 ^ k := by
  apply Nat.geomSum_lt le_rfl
  intro _ hb
  obtain ⟨b, _, rfl⟩ := mem_map.mp hb
  exact b.isLt

private lemma bitSum_injective {k : ℕ} : Function.Injective (bitSum (k := k)) := by
  intro s t h
  exact map_injective Fin.valEmbedding (geomSum_injective (n := 2) le_rfl h)

private def rowBits {m k : ℕ} (s : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  univ.filter fun b => (i, b) ∈ s

private def digitWeight {m k : ℕ} (w : Fin m → ℤ) (p : Fin m × Fin k) : ℕ :=
  (w p.1).natAbs * 2 ^ p.2.val

/-- Group an indexed subset sum by the original weight. -/
private lemma sum_by_row {m k : ℕ} (w : Fin m → ℤ) (s : Finset (Fin m × Fin k)) :
    s.sum (digitWeight w) = ∑ i, (w i).natAbs * bitSum (rowBits s i) := by
  rw [← Fintype.sum_ite_mem s (digitWeight w), Fintype.sum_prod_type]
  simp only [bitSum, sum_map, Fin.valEmbedding_apply, digitWeight, rowBits, sum_filter, mul_sum,
    mul_ite, mul_zero]

section Guard

variable {m k : ℕ} (w : Fin m → ℤ)
variable (guard : ∀ z : Fin m → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → (∑ i, w i * z i) = 0 → z = 0)

include guard in
private lemma weight_ne_zero (hk : 0 < k) (i : Fin m) : w i ≠ 0 := by
  intro hi
  let z (j : Fin m) : ℤ := if j = i then 1 else 0
  have hpow : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hz := guard z (fun j => by
    by_cases h : j = i <;> simp [z, h, hpow, zero_lt_one.trans hpow]) (by
    simp [z, mul_ite, hi])
  simpa [z] using congrFun hz i

include guard in
private lemma indexed_sum_injective (hw : ∀ i, w i ≠ 0) :
    Function.Injective (fun s : Finset (Fin m × Fin k) => s.sum (digitWeight w)) := by
  intro s t h
  let a (i : Fin m) := bitSum (rowBits s i)
  let b (i : Fin m) := bitSum (rowBits t i)
  have hnat : ∑ i, (w i).natAbs * a i = ∑ i, (w i).natAbs * b i :=
    (sum_by_row w s).symm.trans (h.trans (sum_by_row w t))
  have hint : ∑ i, ((w i).natAbs : ℤ) * (a i : ℤ) = ∑ i, ((w i).natAbs : ℤ) * (b i : ℤ) := by
    exact_mod_cast hnat
  -- The sign converts differences of codes for the absolute weights to a relation on `w`.
  let z (i : Fin m) : ℤ := (w i).sign * ((a i : ℤ) - b i)
  have small (i : Fin m) : |z i| < (2 : ℤ) ^ k := by
    simp only [z, abs_mul, Int.abs_sign_of_ne_zero (hw i), one_mul]
    exact_mod_cast Int.abs_sub_lt_of_lt_lt (bitSum_lt (rowBits t i)) (bitSum_lt (rowBits s i))
  have hz := guard z small (by
    simpa only [z, ← mul_assoc, Int.mul_sign_self, mul_sub, sum_sub_distrib, sub_eq_zero] using hint)
  ext ⟨i, j⟩
  have hi : (w i).sign * ((a i : ℤ) - b i) = 0 := congrFun hz i
  have hab : a i = b i := by simpa [hw i, sub_eq_zero] using hi
  have hrow : rowBits s i = rowBits t i := bitSum_injective hab
  simpa [rowBits] using Finset.ext_iff.mp hrow j

end Guard

/-- The binary multiples of the absolute weights give `(n + 1) * k` positive integers
with pairwise distinct subset sums. -/
theorem digit_set {n k : ℕ} (hk : 0 < k) (w : Fin (n + 1) → ℤ)
    (guard : ∀ z : Fin (n + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) → (∑ i, w i * z i) = 0 → z = 0)
    (N : ℕ) (hN : ∀ i, 2 ^ (k - 1) * (w i).natAbs ≤ N) :
    ∃ A : Finset ℕ, A.card = (n + 1) * k ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  let f : Fin (n + 1) × Fin k → ℕ := digitWeight w
  have hw := weight_ne_zero w guard hk
  have hsums : Function.Injective (fun s : Finset (Fin (n + 1) × Fin k) => s.sum f) :=
    indexed_sum_injective w guard hw
  have hf : Function.Injective f := by
    intro p q hpq
    apply Finset.singleton_injective
    apply hsums
    simpa only [sum_singleton] using hpq
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hf]
    simp
  · intro x hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx
    apply mem_Icc.mpr
    constructor
    · exact Nat.mul_pos (Int.natAbs_pos.mpr (hw i)) (pow_pos (by decide) _)
    · change (w i).natAbs * 2 ^ b.val ≤ N
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_pred_of_lt b.isLt))).trans
        (hN i)
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    apply Subtype.ext
    obtain ⟨u, rfl⟩ := subset_univ_image_iff.mp (mem_powerset.mp hs)
    obtain ⟨v, rfl⟩ := subset_univ_image_iff.mp (mem_powerset.mp ht)
    change (u.image f).sum id = (v.image f).sum id at h
    have huv : u = v := hsums (by simpa only [sum_image hf.injOn, id_eq] using h)
    exact congrArg (Finset.image f) huv

end DSS
