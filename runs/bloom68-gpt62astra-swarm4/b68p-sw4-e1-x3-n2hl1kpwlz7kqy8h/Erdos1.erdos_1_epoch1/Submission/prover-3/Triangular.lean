import Mathlib

namespace Erdos1.Lattice
open Matrix
open Submodule

/-- Column upper triangularization of an arbitrary integral lattice.  Each pivot
is a generator of the ideal of attainable entries after zeroing all lower rows. -/
theorem exists_triangular_range {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsUpperTriangular ∧
      LinearMap.range H.mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  let S := LinearMap.range A.mulVecLin
  let F (j : Fin n) : Submodule ℤ (Fin n → ℤ) := {
    carrier := {x | x ∈ S ∧ ∀ i, j < i → x i = 0}
    zero_mem' := ⟨S.zero_mem, fun _ _ => rfl⟩
    add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
    smul_mem' := fun r _ hx => ⟨S.smul_mem r hx.1, fun i hi => by simp [hx.2 i hi]⟩ }
  let I (j : Fin n) : Ideal ℤ := (F j).map (LinearMap.proj j)
  have ex (j : Fin n) : ∃ u ∈ F j, u j = IsPrincipal.generator (I j) :=
    IsPrincipal.generator_mem (I j)
  choose h hh hg using ex
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j => h j i
  refine ⟨H, fun i j hj => (hh j).2 i hj, ?_⟩
  have mem (j : Fin n) : h j ∈ LinearMap.range H.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  apply le_antisymm
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact (hh j).1
  · intro x hx
    suffices ∀ k, k ≤ n → ∀ y ∈ S, (∀ i : Fin n, k ≤ i.val → y i = 0) →
        y ∈ LinearMap.range H.mulVecLin by
      exact this n le_rfl x hx (fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi))
    intro k
    induction k with
    | zero =>
      intro _ y _ hy
      rw [show y = 0 from funext fun i => hy i (Nat.zero_le _)]
      exact (LinearMap.range H.mulVecLin).zero_mem
    | succ k ih =>
      intro hk y hy hz
      let j : Fin n := ⟨k, by omega⟩
      have hyF : y ∈ F j := ⟨hy, fun i hlt => hz i hlt⟩
      have hdiv : IsPrincipal.generator (I j) ∣ y j :=
        (IsPrincipal.mem_iff_generator_dvd (I j)).mp ⟨y, hyF, rfl⟩
      obtain ⟨c,hc⟩ := hdiv
      have hz' : ∀ i : Fin n, k ≤ i.val → (y - c • h j) i = 0 := by
        intro i hi
        rcases hi.eq_or_lt with hei | hlt
        · have he : i = j := Fin.ext hei.symm
          subst i
          simp [Pi.sub_apply, hc, hg, mul_comm]
        · have hi' : j < i := hlt
          simp [Pi.sub_apply, hz i hlt, (hh j).2 i hi']
      have hh' := ih (by omega) (y - c • h j) (S.sub_mem hy (S.smul_mem _ (hh j).1)) hz'
      simpa using (LinearMap.range H.mulVecLin).add_mem hh'
        ((LinearMap.range H.mulVecLin).smul_mem c (mem j))

private theorem natAbs_det_dvd_of_range {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    A.det.natAbs ∣ B.det.natAbs := by
  classical
  have hx (j : Fin n) : B.col j ∈ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose u hu using fun j => h (hx j)
  let U : Matrix (Fin n) (Fin n) ℤ := fun i j => u j i
  have heq : A * U = B := by
    ext i j
    exact congrFun (hu j) i
  rw [← heq, Matrix.det_mul, Int.natAbs_mul]
  exact dvd_mul_right ..

/-- Triangular column basis has exactly the original absolute determinant. -/
theorem exists_triangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsUpperTriangular ∧
      LinearMap.range H.mulVecLin = LinearMap.range A.mulVecLin ∧
      H.det.natAbs = A.det.natAbs := by
  obtain ⟨H,hh,hr⟩ := exists_triangular_range A
  exact ⟨H,hh,hr,Nat.dvd_antisymm (natAbs_det_dvd_of_range H A hr.ge)
    (natAbs_det_dvd_of_range A H hr.le)⟩

end Erdos1.Lattice
