import FormalConjecturesUtil

/-!
# Converting a slab-admissible lattice to a family of integer weights

The signed maximal minors give a normal vector of an integer matrix. When the column
lattice is primitive, all short integer relations against the normal vector are excluded
by the corresponding lattice bound. The norm estimate follows by growth of the minors.
-/
open scoped BigOperators Matrix
open Filter

namespace ErdosOne

/-- Transfer using the common eventual scale in the stability and cofactor estimates. -/
theorem slab_to_weights_aux
    (hprim : ∀ {d : ℕ} (P : Matrix (Fin (d+1)) (Fin d) ℤ),
      ∃ E : Matrix (Fin (d+1)) (Fin d) ℤ, ∀ (s : ℤ) (z : Fin (d+1) → ℤ),
        (∑ i, ((-1 : ℤ)^i.val * ((s • P + E).submatrix i.succAbove id).det) * z i) = 0 →
        ∃ y : Fin d → ℤ, (s • P + E).mulVec y = z)
    (hstable : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ),
      0 < M.det →
      (∀ z : Fin d → ℤ, (∀ i, |(M.mulVec z) i| < 2) → |∑ i, (M.mulVec z) i| < 2 → z = 0) →
      let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j => -∑ i, M i j)
      ∃ T : ℕ, ∀ᶠ k : ℕ in atTop, ∀ y : Fin d → ℤ,
        (∀ i, |((((2:ℤ)^k + (T:ℤ)) • P + E).mulVec y) i| < (2:ℤ)^(k+1)) → y = 0)
    (hgrowth : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ)
        (T : ℕ) (C : ℝ), 0 < M.det → (M.det : ℝ) < C * (2:ℝ)^d →
        let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j => -∑ i, M i j)
        ∀ᶠ k : ℕ in atTop, ∀ i : Fin (d+1),
          (((((2:ℤ)^k + (T:ℤ)) • P + E).submatrix i.succAbove id).det.natAbs : ℝ) ≤
             C * (2:ℝ)^(d*(k+1)))
    (hSlab : ∀ C > (0:ℝ), ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
      0 < M.det ∧ (M.det:ℝ) < C * (2:ℝ)^d ∧
      ∀ z : Fin d → ℤ, (∀ i, |(M.mulVec z) i| < 2) → |∑ i, (M.mulVec z) i| < 2 → z = 0) :
    ∀ C > (0:ℝ), ∃ (d k : ℕ) (a : Fin (d+1) → ℤ), 0 < k ∧
      (∀ i, ((a i).natAbs : ℝ) ≤ C * (2:ℝ)^(d*k)) ∧
      ∀ z : Fin (d+1) → ℤ, (∀ i, (z i).natAbs < 2^k) → (∑ i, z i * a i) = 0 → ∀ i, z i = 0 := by
  classical
  intro C hC
  obtain ⟨d, M, hdet, hM, hgap⟩ := hSlab C hC
  let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j => -∑ i, M i j)
  obtain ⟨E, hE⟩ := hprim P
  obtain ⟨T, hT⟩ := hstable M E hdet hgap
  have hg := hgrowth M E T C hdet hM
  obtain ⟨k, hk, hk'⟩ := (hT.and hg).exists
  let s : ℤ := 2^k + T
  let W := s • P + E
  let a : Fin (d+1) → ℤ := fun i => (-1 : ℤ)^i.val * (W.submatrix i.succAbove id).det
  refine ⟨d, k+1, a, Nat.zero_lt_succ k, ?_, ?_⟩
  · intro i
    simpa [a, W, s, P] using hk' i
  · intro z hz heq
    obtain ⟨y, hy⟩ := hE s z (by simpa [a, W, mul_comm] using heq)
    change W.mulVec y = z at hy
    have hsmall (i : Fin (d+1)) : |(W.mulVec y) i| < (2:ℤ)^(k+1) := by
      rw [hy, ← Int.natCast_natAbs]
      exact_mod_cast hz i
    have hy0 := hk y hsmall
    simp [hy0] at hy
    simp [← hy]

end ErdosOne
