import Submission.VW.Interface

/-!
# A norm-sum readout in square dimension

Block `j : Fin m` has `m` coordinates and is embedded linearly in the extension of
`ZMod p` of degree `m + j.val`. On an affine line, its norm is either constant or has
exactly this degree. Thus the last moving block determines the degree of the sum.
-/

namespace VW.Field

open Finset Polynomial

section NormLine

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The norm of the affine line `a + t • b`, as a formal polynomial in `t`.
For `b ≠ 0` we factor off `b` and use the characteristic polynomial of left
multiplication by `-(a / b)`. This works even when the degree is at least `#K`. -/
noncomputable def normLinePoly (a b : L) : K[X] := by
  classical
  exact if b = 0 then C (Algebra.norm K a) else
    C (Algebra.norm K b) * (Algebra.lmul K L (-(a / b))).charpoly

@[simp] theorem normLinePoly_zero (a : L) : normLinePoly K a 0 = C (Algebra.norm K a) := by
  classical simp [normLinePoly]

private theorem eval_charpoly_lmul (x : L) (t : K) :
    (Algebra.lmul K L x).charpoly.eval t = Algebra.norm K (algebraMap K L t - x) := by
  rw [LinearMap.eval_charpoly, Algebra.norm_apply, map_sub (Algebra.lmul K L), AlgHom.commutes]

theorem normLinePoly_eval (a b : L) (t : K) :
    (normLinePoly K a b).eval t = Algebra.norm K (a + t • b) := by
  classical
  by_cases hb : b = 0
  · simp [hb]
  · rw [normLinePoly, if_neg hb, eval_mul, eval_C, eval_charpoly_lmul, ← map_mul,
      sub_neg_eq_add, Algebra.smul_def]
    congr 1
    field_simp [hb]
    ring

theorem normLinePoly_natDegree (a b : L) (hb : b ≠ 0) :
    (normLinePoly K a b).natDegree = Module.finrank K L := by
  classical
  rw [normLinePoly, if_neg hb, natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hb),
    LinearMap.charpoly_natDegree]

theorem normLinePoly_leadingCoeff (a b : L) (hb : b ≠ 0) :
    (normLinePoly K a b).leadingCoeff = Algebra.norm K b := by
  classical
  rw [normLinePoly, if_neg hb]
  exact (LinearMap.charpoly_monic _).leadingCoeff_C_mul _

end NormLine

/-- Block and within-block coordinates for the square-dimensional input. -/
def blockIndex (m : ℕ) : Fin m × Fin m ≃ Fin (m ^ 2) :=
  finProdFinEquiv.trans (finCongr (pow_two m).symm)

/-- The `j`-th block, before embedding in any extension field. -/
def block {m : ℕ} {α : Type*} (x : Fin (m ^ 2) → α) (j : Fin m) : Fin m → α :=
  fun i ↦ x (blockIndex m (j, i))

theorem exists_lastMovingBlock {m : ℕ} {α : Type*} [Zero α] (v : Fin (m ^ 2) → α) (hv : v ≠ 0) :
    ∃ j : Fin m, block v j ≠ 0 ∧ ∀ i : Fin m, j < i → block v i = 0 := by
  classical
  let S := univ.filter fun j : Fin m ↦ block v j ≠ 0
  have hn : S.Nonempty := by
    by_contra h
    apply hv
    funext k
    obtain ⟨⟨j, i⟩, rfl⟩ := (blockIndex m).surjective k
    have hz : block v j = 0 := by
      by_contra hne
      exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
    exact congrFun hz i
  refine ⟨S.max' hn, (mem_filter.mp (S.max'_mem hn)).2, fun i hi ↦ ?_⟩
  by_contra hne
  exact hi.not_ge (S.le_max' i (mem_filter.mpr ⟨mem_univ _, hne⟩))

section Readout

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

private theorem block_finrank (j : Fin m) :
    Module.finrank (ZMod p) (GaloisField p (m + j.val)) = m + j.val :=
  GaloisField.finrank p (by have := j.isLt; omega)

private theorem exists_blockEmbedding (j : Fin m) :
    ∃ f : (Fin m → ZMod p) →ₗ[ZMod p] GaloisField p (m + j.val), Function.Injective f := by
  apply finrank_le_iff_exists_linearMap.mp
  rw [Module.finrank_fin_fun, block_finrank p j]
  omega

/-- A fixed linear embedding of the `j`-th block in its extension field. -/
noncomputable def blockEmbedding (j : Fin m) :
    (Fin m → ZMod p) →ₗ[ZMod p] GaloisField p (m + j.val) :=
  (exists_blockEmbedding p j).choose

theorem blockEmbedding_injective (j : Fin m) : Function.Injective (blockEmbedding p j) :=
  (exists_blockEmbedding p j).choose_spec

/-- The image of a block in the extension of degree `m + j.val`. -/
noncomputable def blockValue (w : Fin (m ^ 2) → ZMod p) (j : Fin m) : GaloisField p (m + j.val) :=
  blockEmbedding p j (block w j)

theorem blockValue_eq_zero_iff (w : Fin (m ^ 2) → ZMod p) (j : Fin m) :
    blockValue p w j = 0 ↔ block w j = 0 :=
  map_eq_zero_iff _ (blockEmbedding_injective p j)

theorem blockValue_affine (c v : Fin (m ^ 2) → ZMod p) (j : Fin m) (t : ZMod p) :
    blockValue p (fun i ↦ c i + t * v i) j = blockValue p c j + t • blockValue p v j := by
  change blockEmbedding p j (block c j + t • block v j) = _
  rw [map_add, map_smul]
  rfl

/-- The readout is the sum of the block norms, all valued in the base field. -/
noncomputable def readout (m : ℕ) (w : Fin (m ^ 2) → ZMod p) : ZMod p :=
  ∑ j : Fin m, Algebra.norm (ZMod p) (blockValue p w j)

/-- The contribution of one block to the line polynomial. -/
noncomputable def blockPoly (c v : Fin (m ^ 2) → ZMod p) (j : Fin m) : (ZMod p)[X] :=
  normLinePoly (ZMod p) (blockValue p c j) (blockValue p v j)

theorem blockPoly_of_zero (c v : Fin (m ^ 2) → ZMod p) (j : Fin m) (hj : block v j = 0) :
    blockPoly p c v j = C (Algebra.norm (ZMod p) (blockValue p c j)) := by
  rw [blockPoly, (blockValue_eq_zero_iff p v j).mpr hj, normLinePoly_zero]

theorem blockPoly_natDegree (c v : Fin (m ^ 2) → ZMod p) (j : Fin m) (hj : block v j ≠ 0) :
    (blockPoly p c v j).natDegree = m + j.val := by
  rw [blockPoly, normLinePoly_natDegree _ _ _ ((blockValue_eq_zero_iff p v j).not.mpr hj),
    block_finrank p j]

/-- The formal polynomial obtained by restricting the norm-sum readout to a line. -/
noncomputable def linePoly (m : ℕ) (c v : Fin (m ^ 2) → ZMod p) : (ZMod p)[X] :=
  ∑ j : Fin m, blockPoly p c v j

theorem readout_affine (c v : Fin (m ^ 2) → ZMod p) (t : ZMod p) :
    readout p m (fun i ↦ c i + t * v i) = (linePoly p m c v).eval t := by
  simp only [readout, linePoly, eval_finsetSum, blockPoly, normLinePoly_eval, blockValue_affine]

/-- All terms except the last moving block have strictly smaller degree, including
all stationary blocks above it. In particular the top degree cannot cancel. -/
theorem linePoly_natDegree_of_last (c v : Fin (m ^ 2) → ZMod p) (j : Fin m)
    (hj : block v j ≠ 0) (hlast : ∀ i : Fin m, j < i → block v i = 0) :
    (linePoly p m c v).natDegree = m + j.val := by
  let q := blockPoly p c v
  have htop : (q j).natDegree = m + j.val := blockPoly_natDegree p c v j hj
  have hrest : (∑ i ∈ univ.erase j, q i).natDegree ≤ m + j.val - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases hz : block v i = 0
    · simp [q, blockPoly_of_zero p c v i hz]
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt fun h ↦ hz (hlast i h)) (ne_of_mem_erase hi)
      have hij' : i.val < j.val := hij
      rw [show (q i).natDegree = m + i.val from blockPoly_natDegree p c v i hz]
      omega
  have hlt : (∑ i ∈ univ.erase j, q i).natDegree < (q j).natDegree := by
    have := j.isLt
    omega
  change (∑ i, q i).natDegree = _
  rw [← sum_erase_add univ q (mem_univ j), natDegree_add_eq_right_of_natDegree_lt hlt, htop]

theorem linePoly_degree_bounds (c v : Fin (m ^ 2) → ZMod p) (hv : v ≠ 0) :
    0 < (linePoly p m c v).natDegree ∧ (linePoly p m c v).natDegree < 2 * m := by
  obtain ⟨j, hj, hlast⟩ := exists_lastMovingBlock v hv
  rw [linePoly_natDegree_of_last p c v j hj hlast]
  have := j.isLt
  omega

/-- Application form: one fixed readout, and a nonconstant polynomial of degree at
most `2*m` for every nonzero direction. No lower bound on `p` is needed. -/
theorem exists_readout_polynomial (c v : Fin (m ^ 2) → ZMod p) (hv : v ≠ 0) :
    ∃ P : (ZMod p)[X], 0 < P.natDegree ∧ P.natDegree ≤ 2 * m ∧
      ∀ t : ZMod p, readout p m (fun i ↦ c i + t * v i) = P.eval t := by
  obtain ⟨hpos, hlt⟩ := linePoly_degree_bounds p c v hv
  exact ⟨linePoly p m c v, hpos, hlt.le, readout_affine p c v⟩

end Readout

end VW.Field
