import Submission.Proof.VelocityReflectPull
import Submission.Proof.VelocityReflectFactors

/-! # Effective elimination at a non-full site jet -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate Classical

private lemma deg_swap_Vnum (s a : ℂ) : (Bivariate.swap (Vnum s a)).natDegree ≤ 2 := by
  rw [Vnum, map_sub, Bivariate.swap_C, Bivariate.swap_Y]
  apply (natDegree_sub_le ..).trans (max_le _ (by simp))
  apply natDegree_map_le.trans
  rw [natDegree_add_C]; exact (natDegree_C_mul_le ..).trans (natDegree_pow_le.trans (by simp))

/-- The pullback has velocity degree at most `D` and position degree at most `3D`. -/
theorem degrees_pull (D : ℕ) (s a : ℂ) (G : Plane) :
    (pull D s a G).natDegree ≤ D ∧ ∀ i, ((pull D s a G).coeff i).natDegree ≤ 3*D := by
  have hV : (Vnum s a).natDegree ≤ 1 := (natDegree_sub_le ..).trans (max_le (by rw [natDegree_C]; decide) (by simp))
  constructor
  · apply natDegree_sum_le_of_forall_le; intro i hi
    exact (natDegree_C_mul_le ..).trans ((natDegree_pow_le_of_le i hV).trans (by simpa using mem_range.mp hi))
  · apply swap_bound.mp; rw [pull, map_sum]; apply natDegree_sum_le_of_forall_le; intro i hi
    rw [map_mul, Bivariate.swap_C, map_pow]
    have hd : (T s^(2*(D-i))).natDegree ≤ 2*(D-i) := natDegree_pow_le.trans (by simp)
    have hn : ((clearBase D s (G.coeff i)*T s^(2*(D-i))).map C).natDegree ≤ D + 2*(D-i) :=
      natDegree_map_le.trans (natDegree_mul_le.trans (Nat.add_le_add (deg_clearBase ..) hd))
    have hm := natDegree_pow_le_of_le i (deg_swap_Vnum s a)
    have hile := mem_range.mp hi
    exact natDegree_mul_le.trans ((Nat.add_le_add hn hm).trans (by omega))

/-- A single bounded-degree equation on the projection of the *entire* common
zero set. The resultant identity is formed before specializing at `z`. -/
theorem pull_eliminant {D : ℕ} {G : Plane} (hb : Bounded D G) (hi : Irreducible G)
    (hp : 0 < G.natDegree) {s a : ℂ} (hn : ¬ Full G s a) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.natDegree ≤ 18 * D^2 ∧
      ∀ z v, value G z v = 0 → value (pull D s a G) z v = 0 → Q.eval z = 0 := by
  have hD : D ≤ 3*D := by omega
  have hB : Bounded (3*D) G := ⟨hb.1.trans hD, fun i ↦ (hb.2 i).trans hD⟩
  have hg := degrees_pull D s a G
  obtain ⟨Q,hQ,hd,he⟩ := LineSweep.CommonProof.exists_eliminant hi hp hB ⟨hg.1.trans hD,hg.2⟩
    (fun h ↦ hn ((full_iff_dvd hb hi hp s a).mpr h))
  exact ⟨Q,hQ,hd.trans (by nlinarith only),he⟩

/-- Even if the velocity degree drops at a particular position, every actual
non-full hit projects into a single nonzero eliminant of degree `≤18D²`. -/
theorem nonfull_eliminant {D : ℕ} {G : Plane} (hb : Bounded D G) (hi : Irreducible G)
    (hp : 0 < G.natDegree) {s a : ℂ} (hn : ¬ Full G s a) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.natDegree ≤ 18 * D^2 ∧
      ∀ z v, Bar s a z v → value G z v = 0 → Q.eval z = 0 := by
  obtain ⟨Q,hQ,hd,he⟩ := pull_eliminant hb hi hp hn
  exact ⟨Q,hQ,hd,fun z v hbar hzero ↦ he _ _ hzero (physical_pull_zero hb hbar hzero)⟩

end
end Audit104.VelocityReflect
