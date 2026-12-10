import Submission.FlowDefs

/-!
# Binary encoding of an integer normal with no short kernel vectors

The weights `2^j * |a i|`, for `i : Fin m` and `j : Fin r`, have distinct
subset sums if the integer kernel of `a` has no nonzero vector whose
coordinates all have absolute value less than `2^r`.

No sign condition on `a` is needed. The construction and its proof are
independent of the matrix construction and of `Submission.Spec`.
-/

namespace ErdosFlow

open scoped BigOperators

/-- A subset of the first `r` binary places represents a number below `2^r`. -/
theorem binary_sum_lt {r : ℕ} (s : Finset (Fin r)) :
    (∑ j ∈ s, (2 : ℕ) ^ j.val) < 2 ^ r := by
  have h := Nat.geomSum_lt (m := 2) (n := r) (s := s.image Fin.val)
    (by decide) (by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact k.isLt)
  simpa only [Finset.sum_image Fin.val_injective.injOn] using h

/-- The sum of distinct binary powers determines their indices. -/
theorem binary_sum_injective {r : ℕ} :
    Function.Injective (fun s : Finset (Fin r) => ∑ j ∈ s, (2 : ℕ) ^ j.val) := by
  intro s t h
  apply Finset.image_injective Fin.val_injective
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa only [Finset.sum_image Fin.val_injective.injOn] using h

/-- Taking absolute values of the normal preserves the absence of short
integer kernel vectors. -/
theorem abs_short_kernel {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0)
    (c : Fin m → ℤ) (hc : (∑ i, ((a i).natAbs : ℤ) * c i) = 0)
    (hbound : ∀ i, |c i| < (2 : ℤ) ^ r) : c = 0 := by
  let v : Fin m → ℤ := fun i => if 0 ≤ a i then c i else -c i
  have hv : (∑ i, a i * v i) = 0 := by
    calc
      (∑ i, a i * v i) = ∑ i, ((a i).natAbs : ℤ) * c i := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [v]
        rw [Int.natCast_natAbs]
        split_ifs with hi
        · rw [abs_of_nonneg hi]
        · rw [abs_of_neg (lt_of_not_ge hi)]
          ring
      _ = 0 := hc
  have hvbound : ∀ i, |v i| < (2 : ℤ) ^ r := by
    intro i
    dsimp [v]
    split_ifs <;> simpa only [abs_neg] using hbound i
  have hz := hker v hv hvbound
  funext i
  have hi := congrFun hz i
  dsimp [v] at hi
  split_ifs at hi <;> simpa using hi

/-- The binary weight indexed by a coordinate and a binary place. -/
def binaryWeight {m r : ℕ} (a : Fin m → ℤ) (p : Fin m × Fin r) : ℕ :=
  2 ^ p.2.val * (a p.1).natAbs

/-- The set of binary weights. Injectivity of the indexing is proved below,
so under the short-kernel hypothesis this set has exactly `m * r` elements. -/
def binaryEncoding {m : ℕ} (a : Fin m → ℤ) (r : ℕ) : Finset ℕ :=
  Finset.univ.image (binaryWeight (r := r) a)

private def binaryFiber {m r : ℕ} (S : Finset (Fin m × Fin r)) (i : Fin m) :
    Finset (Fin r) := Finset.univ.filter (fun j => (i, j) ∈ S)

private def binaryValue {m r : ℕ} (S : Finset (Fin m × Fin r)) (i : Fin m) : ℕ :=
  ∑ j ∈ binaryFiber S i, 2 ^ j.val

private theorem binaryValue_lt {m r : ℕ} (S : Finset (Fin m × Fin r)) (i : Fin m) :
    binaryValue S i < 2 ^ r :=
  binary_sum_lt (binaryFiber S i)

private theorem binary_weight_sum {m r : ℕ} (a : Fin m → ℤ)
    (S : Finset (Fin m × Fin r)) :
    S.sum (binaryWeight a) = ∑ i, (a i).natAbs * binaryValue S i := by
  change (∑ p ∈ S, 2 ^ p.2.val * (a p.1).natAbs) = _
  simp only [binaryValue, binaryFiber, Finset.mul_sum, Finset.sum_filter]
  simp_rw [mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type (fun p : Fin m × Fin r =>
    if p ∈ S then (a p.1).natAbs * 2 ^ p.2.val else 0)]
  simp only [Finset.sum_ite_mem_eq, mul_comm]

/-- Even before forgetting the indices, all subset sums of the binary
weights are distinct. This also rules out repeated weights and zero weights. -/
theorem binary_indexed_sum_injective {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    Function.Injective (fun S : Finset (Fin m × Fin r) => S.sum (binaryWeight a)) := by
  intro S T hST
  let c : Fin m → ℤ := fun i => (binaryValue S i : ℤ) - binaryValue T i
  have hc : (∑ i, ((a i).natAbs : ℤ) * c i) = 0 := by
    have h : (∑ i, (a i).natAbs * binaryValue S i) =
        ∑ i, (a i).natAbs * binaryValue T i := by
      simpa only [binary_weight_sum] using hST
    have h' : (∑ i, ((a i).natAbs : ℤ) * (binaryValue S i : ℤ)) =
        ∑ i, ((a i).natAbs : ℤ) * (binaryValue T i : ℤ) := by
      exact_mod_cast h
    simpa only [c, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h'
  have hbound : ∀ i, |c i| < (2 : ℤ) ^ r := by
    intro i
    have hS : (binaryValue S i : ℤ) < (2 : ℤ) ^ r := by
      exact_mod_cast binaryValue_lt S i
    have hT : (binaryValue T i : ℤ) < (2 : ℤ) ^ r := by
      exact_mod_cast binaryValue_lt T i
    dsimp [c]
    rw [abs_lt]
    constructor <;> omega
  have hc0 := abs_short_kernel a hker c hc hbound
  have hfibers : ∀ i, binaryFiber S i = binaryFiber T i := by
    intro i
    apply binary_sum_injective
    have hi := congrFun hc0 i
    change (binaryValue S i : ℤ) - binaryValue T i = 0 at hi
    have heq : binaryValue S i = binaryValue T i := by
      exact_mod_cast sub_eq_zero.mp hi
    exact heq
  apply Finset.ext
  rintro ⟨i, j⟩
  have h := Finset.ext_iff.mp (hfibers i) j
  simpa only [binaryFiber, Finset.mem_filter, Finset.mem_univ, true_and] using h

/-- Distinct indices give distinct weights under the short-kernel hypothesis. -/
theorem binaryWeight_injective {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    Function.Injective (binaryWeight (r := r) a) := by
  intro p q hpq
  apply Finset.singleton_injective
  apply binary_indexed_sum_injective a hker
  simpa only [Finset.sum_singleton] using hpq

/-- A zero weight would have the same sum as the empty indexed subset. -/
theorem binaryWeight_pos {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0)
    (p : Fin m × Fin r) : 0 < binaryWeight a p := by
  apply Nat.pos_of_ne_zero
  intro hz
  have heq : ({p} : Finset (Fin m × Fin r)) = ∅ :=
    binary_indexed_sum_injective a hker (by simp [hz])
  simp at heq

/-- The binary encoding has the full number of indexed weights. -/
theorem binaryEncoding_card {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    (binaryEncoding a r).card = m * r := by
  rw [binaryEncoding, Finset.card_image_of_injective _ (binaryWeight_injective a hker)]
  simp

/-- Subset sums remain injective after passing from indexed weights to their image. -/
theorem binaryEncoding_sum_injective {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    Function.Injective (fun S : (binaryEncoding a r).powerset => S.val.sum id) := by
  intro S T hST
  change S.val.sum id = T.val.sum id at hST
  have hw := binaryWeight_injective a hker
  obtain ⟨s, _, hs⟩ :=
    Finset.subset_image_iff.mp (Finset.mem_powerset.mp S.property)
  obtain ⟨t, _, ht⟩ :=
    Finset.subset_image_iff.mp (Finset.mem_powerset.mp T.property)
  have hst : s.sum (binaryWeight a) = t.sum (binaryWeight a) := by
    rw [← hs, ← ht] at hST
    simpa only [Finset.sum_image hw.injOn, id_eq] using hST
  apply Subtype.ext
  simpa only [hs, ht] using
    congrArg (Finset.image (binaryWeight a)) (binary_indexed_sum_injective a hker hst)

/-- A uniform coordinate bound on the normal gives a uniform bound on every weight.
This estimate does not require the kernel hypothesis. -/
theorem binaryEncoding_le {m r : ℕ} (a : Fin m → ℤ) (B : ℕ)
    (hB : ∀ i, (a i).natAbs ≤ B) :
    ∀ x ∈ binaryEncoding a r, x ≤ 2 ^ (r - 1) * B := by
  intro x hx
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by decide)
    have := j.isLt
    omega
  · exact hB i

/-- The reusable binary-encoding theorem, including the possibly empty cases
`m = 0` or `r = 0`. -/
theorem binary_encoding_of_kernel {m r : ℕ} (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    ∃ A : Finset ℕ, A.card = m * r ∧ (∀ x ∈ A, 0 < x) ∧
      Function.Injective (fun S : A.powerset => S.val.sum id) ∧
      (∀ B : ℕ, (∀ i, (a i).natAbs ≤ B) → ∀ x ∈ A, x ≤ 2 ^ (r - 1) * B) := by
  refine ⟨binaryEncoding a r, binaryEncoding_card a hker, ?_,
    binaryEncoding_sum_injective a hker, binaryEncoding_le a⟩
  intro x hx
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  exact binaryWeight_pos a hker p

/-- A normal with no nonzero short integer relations yields `m * r` positive
natural numbers with distinct subset sums, each at most `2^(r-1)` times any
common bound on the absolute coordinates of the normal. -/
theorem binary_encoding {m r : ℕ} (_hm : 0 < m) (_hr : 0 < r) (a : Fin m → ℤ)
    (hker : ∀ v : Fin m → ℤ, (∑ i, a i * v i) = 0 →
      (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) :
    ∃ A : Finset ℕ, A.card = m * r ∧ (∀ x ∈ A, 0 < x) ∧
      Function.Injective (fun S : A.powerset => S.val.sum id) ∧
      (∀ B : ℕ, (∀ i, (a i).natAbs ≤ B) → ∀ x ∈ A, x ≤ 2 ^ (r - 1) * B) :=
  binary_encoding_of_kernel a hker

end ErdosFlow
