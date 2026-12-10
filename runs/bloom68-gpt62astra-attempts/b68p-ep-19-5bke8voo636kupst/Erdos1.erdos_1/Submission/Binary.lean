import Submission.Core

/-! # Binary subset sums from an integral normal with no short relation -/

namespace E1

open scoped BigOperators

/-- Read the chosen positions of a single row as a binary number. -/
private def rowCode {k : ℕ} (s : Finset (Fin k)) : ℕ := ∑ j ∈ s, 2 ^ j.val

private theorem rowCode_injective {k : ℕ} : Function.Injective (rowCode (k := k)) := by
  intro s t h
  apply Finset.map_injective (Fin.valEmbedding : Fin k ↪ ℕ)
  apply Finset.geomSum_injective (le_refl 2)
  simpa only [Finset.sum_map, Fin.valEmbedding_apply, rowCode] using h

private theorem rowCode_lt {k : ℕ} (s : Finset (Fin k)) : rowCode s < 2 ^ k := by
  have h : ∀ n ∈ s.map Fin.valEmbedding, n < k := by
    intro n hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hn
    exact j.isLt
  simpa only [Finset.sum_map, Fin.valEmbedding_apply, rowCode] using Nat.geomSum_lt (le_refl 2) h

private def binaryRow {ι : Type*} [DecidableEq ι] {k : ℕ} (S : Finset (ι × Fin k)) (i : ι) :
    Finset (Fin k) := Finset.univ.filter fun j => (i, j) ∈ S

private def binaryWeight {ι : Type*} {k : ℕ} (a : ι → ℤ) (p : ι × Fin k) : ℕ :=
  2 ^ p.2.val * (a p.1).natAbs

private theorem sum_binaryWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (a : ι → ℤ) (S : Finset (ι × Fin k)) :
    S.sum (binaryWeight a) = ∑ i, (a i).natAbs * rowCode (binaryRow S i) := by
  rw [← Finset.sum_ite_mem_eq S (binaryWeight a), Fintype.sum_prod_type]
  simp_rw [rowCode, Finset.mul_sum, binaryRow, Finset.sum_filter]
  simp only [binaryWeight, Nat.mul_comm]

/-- A zero coordinate would give a unit vector in the kernel. -/
private theorem coord_ne_zero {ι : Type*} [Fintype ι] {B : ℕ} {a : ι → ℤ}
    (hB : 1 < B) (hshort : NoShort a B) (i : ι) : a i ≠ 0 := by
  classical
  intro hi
  let e (j : ι) : ℤ := if j = i then 1 else 0
  have hB' : (1 : ℤ) < B := by exact_mod_cast hB
  have he : e = 0 := hshort e (by simp [e, mul_ite, hi]) (by
    intro j
    by_cases hj : j = i
    · simpa [e, hj] using hB'
    · simpa [e, hj] using (zero_lt_one.trans hB'))
  simpa [e] using congrFun he i

/-- Equal labelled subset sums would give a short relation, by subtracting the two
binary numbers in each row and multiplying by the sign of the corresponding coordinate. -/
private theorem labelled_sums_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (a : ι → ℤ) (hshort : NoShort a (2 ^ k)) (hne : ∀ i, a i ≠ 0) :
    Function.Injective (fun S : Finset (ι × Fin k) => S.sum (binaryWeight a)) := by
  intro S T heq
  let x (U : Finset (ι × Fin k)) (i : ι) := rowCode (binaryRow U i)
  let z (i : ι) : ℤ := (a i).sign * ((x S i : ℤ) - (x T i : ℤ))
  have hsum : ∑ i, (a i).natAbs * x S i = ∑ i, (a i).natAbs * x T i :=
    (sum_binaryWeight a S).symm.trans (heq.trans (sum_binaryWeight a T))
  have hsum' : ∑ i, ((a i).natAbs : ℤ) * (x S i : ℤ) =
      ∑ i, ((a i).natAbs : ℤ) * (x T i : ℤ) := by exact_mod_cast hsum
  have hz : z = 0 := hshort z (by
    simp only [z, ← mul_assoc, Int.mul_sign_self, mul_sub, Finset.sum_sub_distrib, hsum', sub_self]) (by
    intro i
    have hs : x S i < 2 ^ k := rowCode_lt _
    have ht : x T i < 2 ^ k := rowCode_lt _
    rw [show z i = _ from rfl, abs_mul, Int.abs_sign_of_ne_zero (hne i), one_mul, abs_lt]
    omega)
  ext ⟨i, j⟩
  have hi := congrFun hz i
  change (a i).sign * ((x S i : ℤ) - (x T i : ℤ)) = 0 at hi
  have hdiff := (mul_eq_zero.mp hi).resolve_left (mt Int.eq_zero_of_sign_eq_zero (hne i))
  have hrow : binaryRow S i = binaryRow T i := rowCode_injective (show x S i = x T i by omega)
  simpa only [binaryRow, Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hrow j

/-- Pull two subsets of the image back to labelled subsets and compare their sums. -/
private theorem sums_on_image {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : Function.Injective f)
    (hsums : Function.Injective (fun S : Finset ι => S.sum f)) :
    (fun (⟨S, _⟩ : (Finset.univ.image f).powerset) => S.sum id).Injective := by
  rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
  obtain ⟨s, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
  obtain ⟨t, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
  apply Subtype.ext
  apply congrArg (Finset.image f)
  apply hsums
  simpa only [Finset.sum_image hf.injOn, id_eq] using heq

/-- Expanding each coordinate into `k` binary weights gives a sum-distinct set
whose maximum is at most `C * 2 ^ A.card`. -/
theorem binary_bad {d k : ℕ} (hk : 0 < k) (a : Fin (d+1) → ℤ)
    (hshort : NoShort a (2^k)) {C : ℝ} (hC : 0 < C)
    (ha : ∀ i, (|a i| : ℝ) < C * 2^(k*d)) :
    ∃ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      N ≠ 0 ∧ (N : ℝ) ≤ C * 2^A.card := by
  classical
  let f := binaryWeight (k := k) a
  let A := Finset.univ.image f
  have hane : ∀ i, a i ≠ 0 := coord_ne_zero (Nat.one_lt_two_pow hk.ne') hshort
  have hsums : Function.Injective (fun S : Finset (Fin (d+1) × Fin k) => S.sum f) :=
    labelled_sums_injective a hshort hane
  have hf : Function.Injective f := by
    intro p q hpq
    apply Finset.singleton_injective
    apply hsums
    simpa only [Finset.sum_singleton] using hpq
  have hcard : A.card = (d+1) * k := by
    simp only [A, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hne : A.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.mul_pos (Nat.succ_pos d) hk)
  have hpos : ∀ n ∈ A, 0 < n := by
    intro n hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (Int.natAbs_pos.mpr (hane p.1))
  let N := A.max' hne
  have hN : N ∈ A := A.max'_mem hne
  refine ⟨N, A, ⟨?_, sums_on_image f hf hsums⟩, (hpos _ hN).ne', ?_⟩
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨hpos _ hn, A.le_max' n hn⟩
  · obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.mem_image.mp hN
    have hai : ((a i).natAbs : ℝ) ≤ C * 2 ^ (k*d) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (ha i).le
    calc
      (N : ℝ) = (2 : ℝ) ^ j.val * (a i).natAbs := by
        rw [← hmax]
        simp only [f, binaryWeight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 2 ^ j.val * (C * 2 ^ (k*d)) := mul_le_mul_of_nonneg_left hai (by positivity)
      _ ≤ 2 ^ k * (C * 2 ^ (k*d)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) j.isLt.le) (mul_nonneg hC.le (by positivity))
      _ = C * 2 ^ A.card := by
        rw [hcard, Nat.add_mul, Nat.one_mul, Nat.mul_comm d k, pow_add]
        ring

end E1
