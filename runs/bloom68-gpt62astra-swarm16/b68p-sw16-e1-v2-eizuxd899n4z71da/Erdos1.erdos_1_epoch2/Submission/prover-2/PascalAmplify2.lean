import Submission.PascalCore1
import Submission.PascalCofac5
import Submission.PascalConclude2

/-! ## Amplifying the determinant saving while protecting the sum coordinate. -/

namespace PascalAmplify2

open Finset Matrix

/-- Place progressively larger blocks side by side. The last nonzero block must have height
at least two more than the entire number of earlier coordinates, so cancellation is impossible. -/
private theorem blocks (k : ℕ) : ∃ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℤ,
    0 < A.det ∧ (A.det:ℝ) ≤ (2:ℝ)^n * (3/4)^k ∧
    ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i, |(A *ᵥ z) i| ≤ 1) →
      2 ≤ |∑ i, (A *ᵥ z) i| := by
  classical
  induction k with
  | zero =>
    refine ⟨0,1,by simp,by simp,?_⟩
    intro z hz
    exact False.elim (hz (Subsingleton.elim ..))
  | succ k ih =>
    obtain ⟨n,A,hA,hD,hS⟩ := ih
    obtain ⟨m,_,B,hB,hE,hT⟩ := PascalCore1.core (n+2)
    let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
    let S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ := fromBlocks A 0 0 B
    let F := Matrix.reindex e e S
    have hd : F.det = A.det * B.det := by rw [Matrix.det_reindex_self]; exact det_fromBlocks_zero₂₁ ..
    refine ⟨n+m,F,by rw [hd]; exact mul_pos hA hB,?_,?_⟩
    · rw [hd, Int.cast_mul]
      calc (A.det:ℝ)*(B.det:ℝ) ≤ ((2:ℝ)^n * (3/4)^k) * ((2:ℝ)^m * (3/4)) := by
              exact mul_le_mul hD hE (by exact_mod_cast hB.le) (by positivity)
           _ = _ := by rw [pow_succ, pow_add]; ring
    intro z hne hs
    let l : Fin n → ℤ := fun i => z (e (.inl i))
    let r : Fin m → ℤ := fun i => z (e (.inr i))
    have coord (i : Fin n ⊕ Fin m) : (F *ᵥ z) (e i) = (S *ᵥ (z ∘ e)) i := by
      simp only [mulVec, dotProduct]
      rw [← e.sum_comp (fun j => F (e i) j * z j)]
      simp [F]
    have hl (i : Fin n) : (F *ᵥ z) (e (.inl i)) = (A *ᵥ l) i := by
      rw [coord]; simp [S,l, mulVec,dotProduct,Fintype.sum_sum_type]
    have hr (i : Fin m) : (F *ᵥ z) (e (.inr i)) = (B *ᵥ r) i := by
      rw [coord]; simp [S,r, mulVec,dotProduct,Fintype.sum_sum_type]
    have hl' (i : Fin n) : |(A *ᵥ l) i| ≤ 1 := hl i ▸ hs _
    have hr' (i : Fin m) : |(B *ᵥ r) i| ≤ 1 := hr i ▸ hs _
    have hsum : (∑ i, (F *ᵥ z) i) = (∑ i, (A *ᵥ l) i) + ∑ i, (B *ᵥ r) i := by
      rw [← e.sum_comp (fun j => (F *ᵥ z) j), Fintype.sum_sum_type]
      simp only [hl, hr]
    rw [hsum]
    by_cases hzero : r = 0
    · have hn : l ≠ 0 := by
        intro he
        apply hne
        funext j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i => exact congrFun he i
        | inr i => exact congrFun hzero i
      simpa only [hzero, mulVec_zero, Pi.zero_apply, sum_const_zero, add_zero] using hS l hn hl'
    · have hv := hT r hzero hr'
      have hsmall : |∑ i, (A *ᵥ l) i| ≤ (n:ℤ) := by
        calc |∑ i, (A *ᵥ l) i| ≤ ∑ i, |(A *ᵥ l) i| := Finset.abs_sum_le_sum_abs ..
             _ ≤ ∑ _i : Fin n, (1:ℤ) := sum_le_sum (fun i _ => hl' i)
             _ = n := by simp
      obtain ⟨hlo,hhi⟩ := abs_le.mp hsmall
      cases le_abs.mp hv with
      | inl h => apply (le_abs_self _).trans'; omega
      | inr h => apply (neg_le_abs _).trans'; omega

/-- Small maximal minors and the required lattice separation hold simultaneously. -/
theorem obstruction : PascalConclude2.Obstruction := by
  intro k
  obtain ⟨n,A,hp,hD,hmin⟩ := blocks k
  refine ⟨n,Pascal5.appendSum A,?_,?_⟩
  · intro z hz
    by_contra! h
    have hs (i : Fin n) : |(A *ᵥ z) i| ≤ 1 := by
      have hh := h i.succ
      simp only [Pascal5.appendSum_mulVec_succ] at hh
      omega
    have hh := h 0
    rw [Pascal5.appendSum_mulVec_zero] at hh
    exact (not_lt_of_ge (hmin z hz hs)) hh
  · intro i
    rw [Pascal5.natAbs_det_minor_appendSum]
    have ha : (A.det.natAbs : ℝ) = A.det := by rw [Nat.cast_natAbs,abs_of_nonneg]; exact_mod_cast hp.le
    rw [ha, div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using hD

end PascalAmplify2
