import Submission.Framework

namespace HeightConstruction

open Matrix

/-- Clear column `j` in row `r` using just columns `j` and `p`. Other columns
are fixed, and a row that vanishes in both columns still vanishes there. -/
private theorem clearPair {m : ℕ} (r j p : Fin m) (hjp : j ≠ p) (A : IMat m) :
    ∃ U : IMat m, U.det.natAbs = 1 ∧ (A * U) r j = 0 ∧
      (∀ s k, k ≠ j → k ≠ p → (A * U) s k = A s k) ∧
      ∀ s, A s j = 0 → A s p = 0 → (A * U) s j = 0 ∧ (A * U) s p = 0 := by
  by_cases hj : A r j = 0
  · exact ⟨1, by simp, by simpa, by simp, by simp +contextual⟩
  -- A quotient subtraction and swap send (a,b) to (b % a,a).
  let c := -(A r p / A r j)
  let T : IMat m := transvection j p c * swap ℤ j p
  let D := A * T
  have hdj (s) : D s j = A s p + c * A s j := by simp [D, T, ← Matrix.mul_assoc]
  have hdp (s) : D s p = A s j := by simp [D, T, ← Matrix.mul_assoc, hjp]
  have hdk (s k) (hj' : k ≠ j) (hp' : k ≠ p) : D s k = A s k := by
    simp [D, T, ← Matrix.mul_assoc, mul_swap_of_ne hj' hp', hp']
  have hd : T.det.natAbs = 1 := by
    simp [T, det_mul, hjp, Matrix.swap, Equiv.Perm.sign_swap hjp]
  have hlt : (D r j).natAbs < (A r j).natAbs := by
    have hr : D r j = A r p % A r j := by rw [hdj, Int.emod_def]; dsimp [c]; ring
    rw [hr]
    exact EuclideanDomain.mod_lt _ hj
  obtain ⟨V, hv, hclear, hfixed, hzero⟩ := clearPair r j p hjp D
  refine ⟨T * V, by simp [det_mul, Int.natAbs_mul, hd, hv], ?_⟩
  rw [← Matrix.mul_assoc]
  refine ⟨hclear, fun s k h₁ h₂ => (hfixed s k h₁ h₂).trans (hdk s k h₁ h₂), ?_⟩
  intro s hs ht
  exact hzero s (by simp [hdj, hs, ht]) (by rw [hdp, hs])
termination_by (A r j).natAbs

/-- The rows from `t` downwards already satisfy the triangularity condition. -/
private def ReducedFrom {m : ℕ} (t : ℕ) (A : IMat m) : Prop :=
  ∀ i j : Fin m, t ≤ i.val → j < i → A i j = 0

/-- Clear a set of columns left of the diagonal in row `r`, using column `r`
as the pivot. The two columns used at each step are both zero further down. -/
private theorem clearRowCols {m : ℕ} (A : IMat m) (r : Fin m)
    (below : ReducedFrom (r.val + 1) A) (s : Finset (Fin m)) (hs : ∀ j ∈ s, j < r) :
    ∃ U : IMat m, U.det.natAbs = 1 ∧ ReducedFrom (r.val + 1) (A * U) ∧
      ∀ j ∈ s, (A * U) r j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simpa, by simp⟩
  | @insert j s hjs ih =>
    have hjr := hs j (Finset.mem_insert_self j s)
    have hsr : ∀ k ∈ s, k < r := fun k hk => hs k (Finset.mem_insert_of_mem hk)
    obtain ⟨U, hu, hb, hz⟩ := ih hsr
    obtain ⟨V, hv, hclear, hfixed, hzero⟩ := clearPair r j r hjr.ne (A * U)
    refine ⟨U * V, by simp [det_mul, Int.natAbs_mul, hu, hv], ?_⟩
    rw [← Matrix.mul_assoc]
    constructor
    · intro i k hi hk
      have hri : r < i := hi
      obtain ⟨hzj, hzr⟩ := hzero i (hb i j hi (hjr.trans hri)) (hb i r hi hri)
      by_cases hkj : k = j
      · simpa only [hkj] using hzj
      by_cases hkr : k = r
      · simpa only [hkr] using hzr
      exact (hfixed i k hkj hkr).trans (hb i k hi hk)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hclear
      · have hkj : k ≠ j := fun h => hjs (h ▸ hk)
        exact (hfixed r k hkj (hsr k hk).ne).trans (hz k hk)

/-- Reduce the active top-left `t × t` block, keeping track of the product
of all the column operations in the original dimension. -/
private theorem triangularizeTop {m : ℕ} (t : ℕ) (ht : t ≤ m) (A : IMat m)
    (h : ReducedFrom t A) : ∃ U : IMat m, U.det.natAbs = 1 ∧ ReducedFrom 0 (A * U) := by
  induction t generalizing A with
  | zero => exact ⟨1, by simp, by simpa⟩
  | succ t ih =>
    let r : Fin m := ⟨t, ht⟩
    obtain ⟨U, hu, hbelow, hrow⟩ :=
      clearRowCols A r h (Finset.Iio r) (fun _ hk => Finset.mem_Iio.mp hk)
    have hnext : ReducedFrom t (A * U) := by
      intro i j hi hj
      have hri : r ≤ i := hi
      rcases hri.eq_or_lt with he | hs
      · subst i
        exact hrow j (Finset.mem_Iio.mpr hj)
      · exact hbelow i j hs hj
    obtain ⟨V, hv, htri⟩ := ih (Nat.le_of_succ_le ht) (A * U) hnext
    exact ⟨U * V, by simp [det_mul, Int.natAbs_mul, hu, hv], by rwa [← Matrix.mul_assoc]⟩

/-- Unimodular column operations produce an upper triangular basis. -/
theorem triangularization : Triangularization := by
  intro m B _
  have hb : ReducedFrom m B := fun i _ h _ => (i.isLt.not_ge h).elim
  obtain ⟨U, hu, htri⟩ := triangularizeTop m le_rfl B hb
  exact ⟨B * U, fun i j => htri i j (Nat.zero_le _), by simp [det_mul, Int.natAbs_mul, hu],
    fun z => ⟨U.mulVec z, (mulVec_mulVec z B U).symm⟩⟩

end HeightConstruction
