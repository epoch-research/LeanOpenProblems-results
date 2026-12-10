import Submission.RectDefs

/-! # Primitive perturbations of rectangular integer matrices -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- Some coordinate in a Smith basis of the column image is unused. Move it to
row zero, by an integral change of coordinates with integral inverse. -/
private theorem exists_zero_row {d : ℕ} (A : Matrix (Fin (d+1)) (Fin d) ℤ) :
    ∃ U V : Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
      U * V = 1 ∧ ∀ j, (U * A) 0 j = 0 := by
  classical
  let b₀ := Pi.basisFun ℤ (Fin (d+1))
  obtain ⟨n, s⟩ := A.mulVecLin.range.smithNormalForm b₀
  have hn : n ≤ d := by
    have hr : A.rank = n := by
      simpa [Matrix.rank] using Module.finrank_eq_card_basis s.bN
    exact hr ▸ A.rank_le_width
  obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range s.f := by
    by_contra! h
    have hcard := Fintype.card_le_of_surjective s.f h
    simp only [Fintype.card_fin] at hcard
    omega
  let b := s.bM.reindex (Equiv.swap 0 k)
  refine ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀, ?_⟩
  intro j
  have hj : A.col j ∈ A.mulVecLin.range := ⟨Pi.single j 1, A.mulVec_single_one j⟩
  change (b.toMatrix b₀ * b₀.toMatrix A.col) 0 j = 0
  rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_apply]
  simpa [b, Module.Basis.repr_reindex_apply] using
    s.repr_eq_zero_of_notMem_range ⟨A.col j, hj⟩ hk

/-- Adjoin a row and a column, with the new indices both at zero. -/
private def border {m n : ℕ} (a : ℤ) (r : Fin n → ℤ) (c : Fin m → ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin (m+1)) (Fin (n+1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons a r) (fun i => Fin.cons (c i) (D i)))

/-- If the first row reads off the first input coordinate, it suffices to
invert the lower right block on the left. -/
private theorem extend_left_inverse {m n : ℕ} (T : Matrix (Fin (m+1)) (Fin (n+1)) ℤ)
    (h00 : T 0 0 = 1) (h0s : ∀ j : Fin n, T 0 j.succ = 0)
    (K : Matrix (Fin n) (Fin m) ℤ) (hK : K * T.submatrix Fin.succ Fin.succ = 1) :
    ∃ L : Matrix (Fin (n+1)) (Fin (m+1)) ℤ, L * T = 1 := by
  let c := fun i : Fin n => -(∑ k : Fin m, K i k * T k.succ 0)
  refine ⟨border 1 0 c K, ?_⟩
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [border, h00]
  · simp [border, h0s, (Fin.succ_ne_zero j).symm]
  · simp [border, c, h00]
  · simpa [border, h0s, Matrix.one_apply, Matrix.mul_apply] using congrFun₂ hK i j

/-- For an integer matrix with one more row than columns, a single matrix `F`
makes every `t • A + F` admit an integral left inverse. -/
theorem exists_primitive_perturb {d : ℕ} (A : Matrix (Fin (d+1)) (Fin d) ℤ) :
    ∃ F : Matrix (Fin (d+1)) (Fin d) ℤ, ∀ t : ℕ,
      ∃ L : Matrix (Fin d) (Fin (d+1)) ℤ, L * (t • A + F) = 1 := by
  induction d with
  | zero => exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ d ih =>
    obtain ⟨U, V, hUV, hrow⟩ := exists_zero_row A
    let B := U * A
    let C := B.submatrix Fin.succ Fin.succ
    obtain ⟨F, hF⟩ := ih C
    let G := border 1 0 0 F
    refine ⟨V * G, fun t => ?_⟩
    obtain ⟨K, hK⟩ := hF t
    let T := t • B + G
    have h00 : T 0 0 = 1 := by simp [T, B, G, border, hrow]
    have h0s (j : Fin d) : T 0 j.succ = 0 := by simp [T, B, G, border, hrow]
    have hblock : T.submatrix Fin.succ Fin.succ = t • C + F := by
      ext i j
      simp [T, G, C, border]
    obtain ⟨L, hL⟩ := extend_left_inverse T h00 h0s K (hblock ▸ hK)
    refine ⟨L * U, ?_⟩
    calc
      L * U * (t • A + V * G) = L * (t • (U * A) + (U * V) * G) := by
        rw [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc U V G]
      _ = 1 := by simpa only [hUV, Matrix.one_mul] using hL

end E1
