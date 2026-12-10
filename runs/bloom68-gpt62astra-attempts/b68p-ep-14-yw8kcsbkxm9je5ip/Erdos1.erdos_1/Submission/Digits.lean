import Mathlib

namespace E1Construction

open scoped BigOperators Matrix

/-- The binary number encoded by a subset of the exponent positions. -/
private def bitSum {l : ℕ} (s : Finset (Fin l)) : ℕ :=
  ∑ j ∈ s, 2 ^ (j : ℕ)

private lemma bitSum_lt {l : ℕ} (s : Finset (Fin l)) : bitSum s < 2 ^ l := by
  have h : ∀ k ∈ s.map Fin.valEmbedding, k < l := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact j.isLt
  simpa [bitSum] using Nat.geomSum_lt (m := 2) le_rfl h

private lemma bitSum_injective {l : ℕ} : Function.Injective (bitSum (l := l)) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) le_rfl
  simpa [bitSum] using h

private def digit {n l : ℕ} (a : Fin n → ℤ) (p : Fin n × Fin l) : ℕ :=
  2 ^ (p.2 : ℕ) * (a p.1).natAbs

/-- Exponents selected at coordinate `i` by an indexed subset `s`. -/
private def fiber {n l : ℕ} (s : Finset (Fin n × Fin l)) (i : Fin n) : Finset (Fin l) :=
  Finset.univ.filter fun j => (i, j) ∈ s

private lemma sum_digit {n l : ℕ} (a : Fin n → ℤ) (s : Finset (Fin n × Fin l)) :
    s.sum (digit a) = ∑ i, bitSum (fiber s i) * (a i).natAbs := by
  rw [← Fintype.sum_ite_mem s (digit a), Fintype.sum_prod_type]
  simp [digit, bitSum, fiber, Finset.sum_mul, Finset.sum_filter, ite_mul]

/-- Distinct subsets of the *indices* give distinct sums, even before we know the
numbers at those indices are distinct. -/
private lemma indexed_sum_injective {n l : ℕ} (a : Fin n → ℤ)
    (hfree : ∀ x : Fin n → ℤ, (∀ i, |x i| < (2 : ℤ) ^ l) → a ⬝ᵥ x = 0 → x = 0) :
    Function.Injective (fun s : Finset (Fin n × Fin l) => s.sum (digit a)) := by
  intro s t hst
  change s.sum (digit a) = t.sum (digit a) at hst
  rw [sum_digit, sum_digit] at hst
  have heq : (∑ i, (bitSum (fiber s i) : ℤ) * ((a i).natAbs : ℤ)) =
      ∑ i, (bitSum (fiber t i) : ℤ) * ((a i).natAbs : ℤ) := by exact_mod_cast hst
  let d (i : Fin n) : ℤ := (bitSum (fiber s i) : ℤ) - (bitSum (fiber t i) : ℤ)
  -- Choose the sign + at zero too, so that removing the sign never loses information.
  let x (i : Fin n) : ℤ := if 0 ≤ a i then d i else -d i
  have hbound (i : Fin n) : |x i| < (2 : ℤ) ^ l := by
    have hs : (bitSum (fiber s i) : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast bitSum_lt (fiber s i)
    have ht : (bitSum (fiber t i) : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast bitSum_lt (fiber t i)
    have hd : |d i| < (2 : ℤ) ^ l := by
      rw [abs_lt]
      dsimp only [d]
      omega
    dsimp only [x]
    split <;> simpa using hd
  have hdot : a ⬝ᵥ x = 0 := by
    calc
      a ⬝ᵥ x = ∑ i, d i * ((a i).natAbs : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [x]
        rw [Int.natCast_natAbs]
        split_ifs with hi
        · rw [abs_of_nonneg hi, mul_comm]
        · rw [abs_of_neg (lt_of_not_ge hi)]
          ring
      _ = 0 := by simp only [d, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
  have hx0 := hfree x hbound hdot
  have hfib (i : Fin n) : fiber s i = fiber t i := by
    apply bitSum_injective
    have hz : x i = 0 := congrFun hx0 i
    have hd : d i = 0 := by
      dsimp only [x] at hz
      split_ifs at hz <;> simpa using hz
    exact_mod_cast sub_eq_zero.mp hd
  ext ⟨i, j⟩
  simpa [fiber] using Finset.ext_iff.mp (hfib i) j

/-- The `l` binary multiples of each absolute coordinate form a set with distinct subset sums. -/
lemma binary_set {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (a : Fin n → ℤ)
    (hfree : ∀ x : Fin n → ℤ, (∀ i, |x i| < (2 : ℤ) ^ l) → a ⬝ᵥ x = 0 → x = 0) :
    ∃ A : Finset ℕ, A.card = n * l ∧
      (∀ u ∈ A, 0 < u ∧ ∃ i : Fin n, u ≤ 2 ^ (l - 1) * (a i).natAbs) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  have hinj := indexed_sum_injective a hfree
  have hdigit : Function.Injective (digit (l := l) a) := by
    intro p q hpq
    apply Finset.singleton_inj.mp
    apply hinj
    simpa using hpq
  let A := Finset.univ.image (digit (l := l) a)
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hdigit]
  · intro u hu
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
    constructor
    · apply Nat.pos_of_ne_zero
      intro hz
      have hempty : ({p} : Finset (Fin n × Fin l)) = ∅ := hinj (by simpa using hz)
      exact Finset.singleton_ne_empty _ hempty
    · -- A coordinate of maximal absolute value works for every digit.
      obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i => (a i).natAbs) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact ⟨imax, Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        ((Nat.le_pred_iff_lt hl).mpr p.2.isLt)) (hmax p.1 (Finset.mem_univ _))⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    change S.sum id = T.sum id at h
    apply Subtype.ext
    change S = T
    change S ∈ (Finset.univ.image (digit (l := l) a)).powerset at hS
    change T ∈ (Finset.univ.image (digit (l := l) a)).powerset at hT
    rw [Finset.powerset_image] at hS hT
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT
    apply congrArg (Finset.image (digit (l := l) a))
    apply hinj
    simpa only [Finset.sum_image hdigit.injOn, id_eq] using h

end E1Construction
