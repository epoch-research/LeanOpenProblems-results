import FormalConjecturesUtil

/-!
# An odd-degree line separator over a finite field

Partition the coordinates into blocks of sizes `1, 3, ..., 2*b - 1`. View a block
of size `n` as an element of a degree-`n` field extension, and sum the norms of
these elements. On a line, the largest block in which the direction is nonzero
determines the degree of the resulting polynomial.
-/

namespace OddSeparator

open Polynomial
open scoped BigOperators

noncomputable section

section NormLine

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- The field norm of `u + s • v`, as a univariate polynomial in `s`. -/
def normLinePolynomial (u v : K) : Polynomial F := by
  classical
  exact if v = 0 then C (Algebra.norm F u)
    else C (Algebra.norm F v) * (Algebra.lmul F K (-(u / v))).charpoly

@[simp] theorem normLinePolynomial_zero (u : K) :
    normLinePolynomial F u 0 = C (Algebra.norm F u) := by
  classical
  simp [normLinePolynomial]

/-- Evaluating the characteristic polynomial gives the determinant of left
multiplication by `algebraMap F K s + u/v`. -/
theorem eval_normLinePolynomial (u v : K) (s : F) :
    (normLinePolynomial F u v).eval s = Algebra.norm F (u + s • v) := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · rw [normLinePolynomial, if_neg hv, eval_mul, eval_C, LinearMap.eval_charpoly,
      ← (Algebra.lmul F K).commutes, ← map_sub, ← Algebra.norm_apply, ← map_mul]
    congr 1
    rw [sub_neg_eq_add, mul_add, mul_comm v (u / v), div_mul_cancel₀ _ hv,
      Algebra.smul_def, mul_comm v, add_comm]

/-- The top coefficient on an active block is the norm of its direction. -/
theorem leadingCoeff_normLinePolynomial (u v : K) (hv : v ≠ 0) :
    (normLinePolynomial F u v).leadingCoeff = Algebra.norm F v := by
  classical
  rw [normLinePolynomial, if_neg hv, leadingCoeff_mul, leadingCoeff_C,
    (LinearMap.charpoly_monic _).leadingCoeff, mul_one]

theorem natDegree_normLinePolynomial (u v : K) (hv : v ≠ 0) :
    (normLinePolynomial F u v).natDegree = Module.finrank F K := by
  classical
  rw [normLinePolynomial, if_neg hv, natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hv),
    LinearMap.charpoly_natDegree]

end NormLine

/-- In characteristic other than two, an odd-degree polynomial and its reflection
have different leading coefficients, so their coincident values are counted by
roots of a nonzero polynomial. No restriction on the cardinality of `F` is needed. -/
theorem ncard_eval_eq_eval_neg_le {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (p : Polynomial F) (hodd : Odd p.natDegree) :
    {s : F | p.eval s = p.eval (-s)}.ncard ≤ p.natDegree := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hodd.pos
  have hq : p - p.comp (-X) ≠ 0 := by
    intro h
    have hc := congrArg leadingCoeff (sub_eq_zero.mp h)
    rw [comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow, neg_one_mul] at hc
    exact (leadingCoeff_ne_zero.mpr hp) ((Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp hc.symm)
  have hset : {s : F | p.eval s = p.eval (-s)} = (p - p.comp (-X)).rootSet F := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_rootSet_of_ne hq, coe_aeval_eq_eval, eval_sub,
      eval_comp, eval_neg, eval_X, sub_eq_zero]
  rw [hset]
  refine ((p - p.comp (-X)).ncard_rootSet_le F).trans ?_
  simpa [natDegree_comp] using natDegree_sub_le p (p.comp (-X))

private theorem sum_block_sizes (b : ℕ) : (∑ i : Fin b, (2 * i.val + 1)) = b * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- The consecutive odd-sized blocks partition all `b*b` coordinates. -/
private def blockIndex (b : ℕ) :
    (Σ i : Fin b, Fin (2 * i.val + 1)) ≃ Fin (b * b) :=
  finSigmaFinEquiv.trans (finCongr (sum_block_sizes b))

variable (F : Type*) [Field F] [Finite F]

local instance : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩

private abbrev BlockField (i : ℕ) := FiniteField.Extension F (ringChar F) (2 * i + 1)

private def blockEquiv (i : ℕ) : (Fin (2 * i + 1) → F) ≃ₗ[F] BlockField F i := by
  letI : Module.Free F (BlockField F i) := Module.Free.of_divisionRing F _
  exact (Module.finBasisOfFinrankEq F (BlockField F i)
    (FiniteField.finrank_extension F (ringChar F) (2 * i + 1))).equivFun.symm

private def blockProjection (b : ℕ) (i : Fin b) :
    (Fin (b * b) → F) →ₗ[F] (Fin (2 * i.val + 1) → F) where
  toFun x j := x (blockIndex b ⟨i, j⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockValue {b : ℕ} (i : Fin b) : (Fin (b * b) → F) →ₗ[F] BlockField F i.val :=
  (blockEquiv F i.val).toLinearMap.comp (blockProjection F b i)

private theorem exists_active {b : ℕ} (d : Fin (b * b) → F) (hd : d ≠ 0) :
    ∃ i : Fin b, blockValue F i d ≠ 0 := by
  by_contra! h
  apply hd
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (blockIndex b).surjective j
  have h' : (blockEquiv F i.val) (blockProjection F b i d) = 0 := h i
  exact congrFun ((blockEquiv F i.val).map_eq_zero_iff.mp h') k

/-- The sum of the field norms of the odd-dimensional blocks. -/
def separator (b : ℕ) (x : Fin (b * b) → F) : F :=
  ∑ i : Fin b, Algebra.norm F (blockValue F i x)

/-- A polynomial representing `separator F b` on the line with base `c` and direction `d`. -/
def linePolynomial {b : ℕ} (c d : Fin (b * b) → F) : Polynomial F :=
  ∑ i : Fin b, normLinePolynomial F (blockValue F i c) (blockValue F i d)

theorem eval_linePolynomial {b : ℕ} (c d : Fin (b * b) → F) (s : F) :
    (linePolynomial F c d).eval s = separator F b (c + s • d) := by
  simp only [linePolynomial, separator, eval_finsetSum, eval_normLinePolynomial, map_add, map_smul]

/-- On a nonconstant line the degree is exactly the size of its largest active block. -/
theorem natDegree_linePolynomial {b : ℕ} (c d : Fin (b * b) → F) (hd : d ≠ 0) :
    ∃ k : Fin b, (linePolynomial F c d).natDegree = 2 * k.val + 1 := by
  classical
  let P (i : Fin b) := normLinePolynomial F (blockValue F i c) (blockValue F i d)
  let active := Finset.univ.filter (fun i : Fin b ↦ blockValue F i d ≠ 0)
  have hactive : active.Nonempty := by
    obtain ⟨i, hi⟩ := exists_active F d hd
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := active.max' hactive
  have hk : blockValue F k d ≠ 0 := (Finset.mem_filter.mp (active.max'_mem hactive)).2
  have hdeg (i : Fin b) (hi : blockValue F i d ≠ 0) : (P i).natDegree = 2 * i.val + 1 :=
    (natDegree_normLinePolynomial F _ _ hi).trans (FiniteField.finrank_extension F _ _)
  have hlow : (∑ i ∈ Finset.univ.erase k, P i).natDegree ≤ 2 * k.val := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases hv : blockValue F i d = 0
    · simp [P, hv]
    · have hmem : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hik : i < k := lt_of_le_of_ne (active.le_max' i hmem) (Finset.mem_erase.mp hi).1
      have hik' : i.val < k.val := hik
      rw [hdeg i hv]
      omega
  refine ⟨k, ?_⟩
  change (∑ i, P i).natDegree = _
  rw [← Finset.sum_erase_add _ P (Finset.mem_univ k),
    natDegree_add_eq_right_of_natDegree_lt (by rw [hdeg k hk]; omega), hdeg k hk]

/-- The separator restricts to a polynomial of positive odd degree at most `2*b - 1`.
This part also holds in characteristic two. -/
theorem separator_line {b : ℕ} (c d : Fin (b * b) → F) (hd : d ≠ 0) :
    ∃ p : Polynomial F, 0 < p.natDegree ∧ Odd p.natDegree ∧ p.natDegree ≤ 2 * b - 1 ∧
      ∀ s : F, separator F b (c + s • d) = p.eval s := by
  obtain ⟨k, hk⟩ := natDegree_linePolynomial F c d hd
  refine ⟨linePolynomial F c d, ?_, ⟨k.val, hk⟩, ?_, fun s ↦ (eval_linePolynomial F c d s).symm⟩
  · rw [hk]
    exact Nat.succ_pos _
  · rw [hk]
    have := k.isLt
    omega

/-- The cardinal bound on collisions of opposite points of a nonconstant line. -/
theorem separator_collision_bound (hchar : ringChar F ≠ 2) {b : ℕ}
    (c d : Fin (b * b) → F) (hd : d ≠ 0) :
    {s : F | separator F b (c + s • d) = separator F b (c - s • d)}.ncard ≤ 2 * b - 1 := by
  obtain ⟨p, _, hodd, hle, heval⟩ := separator_line F c d hd
  have hset : {s : F | separator F b (c + s • d) = separator F b (c - s • d)} =
      {s : F | p.eval s = p.eval (-s)} := by
    ext s
    simp only [Set.mem_ofPred_eq, sub_eq_add_neg, ← neg_smul, heval]
  rw [hset]
  exact (ncard_eval_eq_eval_neg_le hchar p hodd).trans hle

/-- Over any finite field of odd characteristic, a single function on `F^(b*b)`
simultaneously has the stated polynomial restriction and collision bound on every line. -/
theorem exists_separator (hchar : Odd (ringChar F)) (b : ℕ) (_hb : 1 ≤ b) :
    ∃ φ : (Fin (b * b) → F) → F, ∀ c d : Fin (b * b) → F, d ≠ 0 →
      (∃ p : Polynomial F, 0 < p.natDegree ∧ Odd p.natDegree ∧ p.natDegree ≤ 2 * b - 1 ∧
        ∀ s : F, φ (c + s • d) = p.eval s) ∧
      {s : F | φ (c + s • d) = φ (c - s • d)}.ncard ≤ 2 * b - 1 := by
  have hc : ringChar F ≠ 2 := by
    obtain ⟨k, hk⟩ := hchar
    omega
  exact ⟨separator F b, fun c d hd ↦ ⟨separator_line F c d hd, separator_collision_bound F hc c d hd⟩⟩

end

end OddSeparator

#print axioms OddSeparator.leadingCoeff_normLinePolynomial
#print axioms OddSeparator.natDegree_linePolynomial
#print axioms OddSeparator.separator_line
#print axioms OddSeparator.separator_collision_bound
#print axioms OddSeparator.exists_separator
