import Submission.BlockShort

/-! A matrix in which all but one input coordinate generate the packing
lattice in the hyperplane whose coordinate sum vanishes. -/

namespace CyclicPack

open Matrix

structure Stage (I : Type) [Fintype I] [DecidableEq I] where
  a : I
  A : Matrix I I ℚ
  h : ℚ
  hpos : 0 < h
  det_ne : A.det ≠ 0
  columnSum : ∀ j, ∑ i, A i j = if j = a then h else 0
  short : ∀ v : I → ℤ, v a = 0 → (∀ i, |(A *ᵥ (fun j => (v j : ℚ))) i| < 1) → v = 0

namespace Stage

variable {I : Type} [Fintype I] [DecidableEq I]

def density (s : Stage I) : ℚ := |s.A.det| / s.h

lemma density_pos (s : Stage I) : 0 < s.density := div_pos (abs_pos.mpr s.det_ne) s.hpos

def base : Stage (Fin 1) where
  a := 0
  A := 1
  h := 1
  hpos := zero_lt_one
  det_ne := by simp
  columnSum := by intro j; have := Fin.eq_zero j; subst j; simp
  short := by intro v hv h; funext i; rw [Fin.eq_zero i]; exact hv

@[simp] lemma density_base : density base = 1 := by simp [base, density]

/-- Test of the lifted packing; the supplied `U` has the cyclic block action
on each group of rows. -/
theorem shortLift (s : Stage I) (k : ℕ) (U : Matrix (I × Fin (2*k+1)) (I × Fin (2*k+1)) ℚ)
    (act : ∀ v : (I × Fin (2*k+1)) → ℚ, ∀ i : I,
      let z : Fin (2*k+1) → ℚ := Fin.snoc (fun j => v (i, j.castSucc))
          ((s.A *ᵥ (fun l => v (l,Fin.last _))) i - ∑ j : Fin (2*k), v (i,j.castSucc))
      ∀ j, (U *ᵥ v) (i,j) = z j + z (finRotate _ j) / 2) :
    ∀ v : I × Fin (2*k+1) → ℤ, v (s.a, Fin.last _) = 0 →
      (∀ i, |(U *ᵥ (fun j => (v j : ℚ))) i| < 1) → v = 0 := by
  intro v hva hshort
  let w (i : I) := v (i, Fin.last _)
  let t (i : I) := (s.A *ᵥ (fun j => (w j : ℚ))) i
  let z (i : I) : Fin (2*k+1) → ℚ :=
    Fin.snoc (fun j => (v (i, j.castSucc) : ℚ)) (t i - ∑ j : Fin (2*k), (v (i,j.castSucc) : ℚ))
  have hb (i : I) : |∑ j, z i j| < 1 ∧ ((∑ j, z i j) = 0 → z i = 0) := by
    refine blockShort k (z i) (fun j => ⟨v (i,j.castSucc), ?_⟩) (fun j => ?_)
    · simp [z]
    · rw [← act (fun j => (v j:ℚ)) i j]; exact hshort (i,j)
  have hsum (i : I) : (∑ j, z i j) = t i := by
    rw [Fin.sum_univ_castSucc]; simp [z]
  have hw : w = 0 := s.short w hva (fun i => (show |t i| < 1 from by rw [← hsum i]; exact (hb i).1))
  have ht (i : I) : t i = 0 := by simp [t, hw, Matrix.mulVec, dotProduct]
  have hz (i : I) : z i = 0 := (hb i).2 ((hsum i).trans (ht i))
  funext ij
  obtain ⟨i,j⟩ := ij
  refine Fin.lastCases ?_ (fun l => ?_) j
  · exact congrFun hw i
  · have H := congrFun (hz i) l.castSucc
    simpa [z] using H

end Stage
end CyclicPack
