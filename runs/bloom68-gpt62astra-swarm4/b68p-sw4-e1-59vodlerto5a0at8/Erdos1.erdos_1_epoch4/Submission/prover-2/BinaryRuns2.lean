import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators

/-! # Binary runs of weights with no short signed relation -/

namespace Erdos1.BinaryRuns2

open scoped BigOperators

variable {d h : ℕ}

/-- The binary number whose set bits are the positions in `s`. -/
private def mask (s : Finset (Fin h)) : ℕ :=
  ∑ k ∈ s.map Fin.valEmbedding, 2 ^ k

private theorem mask_lt (s : Finset (Fin h)) : mask s < 2 ^ h := by
  apply Nat.geomSum_lt (by decide)
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
  exact j.isLt

private theorem mask_injective : Function.Injective (@mask h) := by
  intro s t hst
  apply Finset.map_injective Fin.valEmbedding
  exact Finset.geomSum_injective (n := 2) le_rfl hst

private def row (S : Finset (Fin d × Fin h)) (i : Fin d) : Finset (Fin h) :=
  Finset.univ.filter fun j => (i, j) ∈ S

private theorem sum_by_row (w : Fin d → ℕ) (S : Finset (Fin d × Fin h)) :
    (∑ p ∈ S, 2 ^ (p.2 : ℕ) * w p.1) = ∑ i, mask (row S i) * w i := by
  classical
  rw [← Finset.sum_ite_mem_eq S, Fintype.sum_prod_type]
  simp only [mask, Finset.sum_map, Fin.valEmbedding_apply, row, Finset.sum_filter,
    Finset.sum_mul, ite_mul, zero_mul]

/-- Equality of indexed subset sums gives a short signed relation by subtracting row masks. -/
private theorem indexed_injective (w : Fin d → ℕ)
    (hrel : ∀ x : Fin d → ℤ, (∀ i, |x i| < (2 : ℤ) ^ h) →
      (∑ i, x i * (w i : ℤ)) = 0 → x = 0) :
    Function.Injective (fun S : Finset (Fin d × Fin h) => ∑ p ∈ S, 2 ^ (p.2 : ℕ) * w p.1) := by
  intro S T he
  have hdigit : (∑ i, mask (row S i) * w i) = ∑ i, mask (row T i) * w i :=
    (sum_by_row w S).symm.trans (he.trans (sum_by_row w T))
  let x : Fin d → ℤ := fun i => (mask (row S i) : ℤ) - (mask (row T i) : ℤ)
  have hbound (i : Fin d) : |x i| < (2 : ℤ) ^ h := by
    have hS : (mask (row S i) : ℤ) < (2 : ℤ) ^ h := by exact_mod_cast mask_lt (row S i)
    have hT : (mask (row T i) : ℤ) < (2 : ℤ) ^ h := by exact_mod_cast mask_lt (row T i)
    dsimp only [x]
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hzero : x = 0 := hrel x hbound (by
    simp only [x, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hdigit)
  apply Finset.ext
  rintro ⟨i, j⟩
  have hi := congrFun hzero i
  change (mask (row S i) : ℤ) - (mask (row T i) : ℤ) = 0 at hi
  have hm : mask (row S i) = mask (row T i) := by exact_mod_cast sub_eq_zero.mp hi
  simpa [row] using Finset.ext_iff.mp (mask_injective hm) j

/-- The `h` binary multiples of each weight form `d * h` positive integers with distinct
subset sums, all bounded by `2 ^ (h - 1) * N`. -/
theorem exists_set (h d N : ℕ) (w : Fin d → ℕ)
    (hh : 0 < h) (hw : ∀ i, 0 < w i ∧ w i ≤ N)
    (hrel : ∀ x : Fin d → ℤ, (∀ i, |x i| < (2 : ℤ) ^ h) →
      (∑ i, x i * (w i : ℤ)) = 0 → x = 0) :
    ∃ A : Finset ℕ, A.card = d * h ∧ A ⊆ Finset.Icc 1 (2 ^ (h - 1) * N) ∧
      ((fun ⟨S, _⟩ => S.sum id) : A.powerset → ℕ).Injective := by
  classical
  let f (p : Fin d × Fin h) : ℕ := 2 ^ (p.2 : ℕ) * w p.1
  have hsum : Function.Injective (fun S : Finset (Fin d × Fin h) => S.sum f) :=
    indexed_injective w hrel
  have hf : Function.Injective f := by
    intro p q hpq
    apply Finset.singleton_injective
    apply hsum
    simpa only [Finset.sum_singleton] using hpq
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hf]
  · intro n hn
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_Icc.mpr
    have hj : (j : ℕ) ≤ h - 1 := (Nat.le_sub_one_iff_lt hh).mpr j.isLt
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (hw i).1,
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (hw i).2⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ he
    change S.sum id = T.sum id at he
    apply Subtype.ext
    change S = T
    obtain ⟨P, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨Q, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    apply congrArg (Finset.image f)
    apply hsum
    simpa only [Finset.sum_image hf.injOn, id_eq] using he

end Erdos1.BinaryRuns2
