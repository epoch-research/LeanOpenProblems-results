import FormalConjecturesUtil

/-! # A short-kernel obstruction for reductions of finite free integral domains -/

namespace Erdos66.PrimeHue
open Polynomial Matrix Module

/-- A ring map sending `x` to 0 modulo `q` annihilates its integral norm modulo `q`. -/
theorem dvd_norm_of_map_zero {R : Type*} [CommRing R] [Module.Finite ℤ R] [Module.Free ℤ R]
    {q : ℕ} (f : R →+* ZMod q) {x : R} (hf : f x = 0) :
    (q:ℤ) ∣ Algebra.norm ℤ x := by
  let P := ((Algebra.lmul ℤ R) x).charpoly
  have hP : aeval x P = 0 := Algebra.aeval_self_charpoly_lmul x
  have hz : (algebraMap ℤ (ZMod q)) (P.coeff 0) = 0 := by
    rw [coeff_zero_eq_aeval_zero']
    calc
      _ = aeval (f.toIntAlgHom x) P := by simpa [RingHom.toIntAlgHom] using congrArg (fun z : ZMod q => aeval z P) hf.symm
      _ = f.toIntAlgHom (aeval x P) := aeval_algHom_apply _ _ _
      _ = 0 := by simp [hP]
  change ((P.coeff 0 : ℤ) : ZMod q) = 0 at hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hdet := LinearMap.det_eq_sign_charpoly_coeff ((Algebra.lmul ℤ R) x)
  calc
    (q:ℤ) ∣ (-1)^(Module.finrank ℤ R) * P.coeff 0 := dvd_mul_of_dvd_right hdiv _
    _ = Algebra.norm ℤ x := hdet.symm

/-- Determinant of a bounded integral matrix, via its Leibniz expansion. -/
theorem natAbs_det_le_factorial_pow {n H : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ H) :
    M.det.natAbs ≤ n.factorial * H ^ n := by
  classical
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def]
      have hunit := Int.units_eq_one_or (Equiv.Perm.sign σ)
      rcases hunit with hu|hu <;> rw [hu] <;> simp only [Units.val_one, Units.val_neg,
        Units.val_one, Int.reduceNeg, one_smul, neg_smul, Int.natAbs_neg] <;>
        calc
          (∏ i, M (σ i) i).natAbs = ∏ i, (M (σ i) i).natAbs := map_prod Int.natAbsHom _ _
          _ ≤ ∏ _i : Fin n, H := Finset.prod_le_prod' (fun j _ => hM _ _)
          _ = H ^ n := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- A uniform coefficient estimate on the norm polynomial on an integral basis. -/
theorem exists_norm_bound_basis {n : ℕ} {R : Type*} [CommRing R] (b : Basis (Fin n) ℤ R) :
    ∃ C : ℕ, 0 < C ∧ ∀ (x:R) (H:ℕ), (∀ i, (b.repr x i).natAbs ≤ H) →
       (Algebra.norm ℤ x).natAbs ≤ C * H ^ n := by
  classical
  let m := Algebra.leftMulMatrix b
  let K : ℕ := ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n, ((m (b t)) i j).natAbs
  have hK (t i j : Fin n) : ((m (b t)) i j).natAbs ≤ K := by
    calc
      _ ≤ ∑ z : Fin n, ((m (b t)) i z).natAbs :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ y : Fin n, ∑ z : Fin n, ((m (b t)) y z).natAbs :=
        Finset.single_le_sum (f := fun y : Fin n ↦ ∑ z : Fin n, ((m (b t)) y z).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ K := by
        dsimp only [K]
        exact Finset.single_le_sum (f := fun v : Fin n ↦ ∑ y : Fin n, ∑ z : Fin n, ((m (b v)) y z).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  refine ⟨n.factorial * (n*K)^n+1, Nat.zero_lt_succ _, ?_⟩
  intro x H hH
  have hM (i j : Fin n) : ((m x) i j).natAbs ≤ (n*K)*H := by
    have he : (m x) i j = ∑ t : Fin n, (b.repr x t) * ((m (b t)) i j) := by
      change (m.toLinearMap x) i j = _
      conv_lhs => rw [← b.sum_repr x, map_sum]
      simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply]
    rw [he]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin n, H*K := by
        apply Finset.sum_le_sum
        intro t _
        simpa [Int.natAbs_mul] using Nat.mul_le_mul (hH t) (hK t i j)
      _ = (n*K)*H := by simp; ring
  rw [Algebra.norm_eq_matrix_det b]
  calc
    _ ≤ n.factorial * ((n*K)*H)^n := natAbs_det_le_factorial_pow (m x) hM
    _ = n.factorial * (n*K)^n * H^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Uniformly in the modulus, nonzero vectors in the kernel cannot have all
basis coefficients small. `q` need not even be prime. -/
theorem exists_short_kernel_bound {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (b : Basis (Fin n) ℤ R) :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (f : R →+* ZMod q) (x:R) (H:ℕ),
      x ≠ 0 → f x = 0 → (∀ i, (b.repr x i).natAbs ≤ H) → q ≤ C * H ^ n := by
  obtain ⟨C,hC,h⟩ := exists_norm_bound_basis b
  refine ⟨C,hC,?_⟩
  intro q f x H hx hf hb
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  have hdiv := Int.natAbs_dvd_natAbs.mpr (dvd_norm_of_map_zero f hf)
  simpa using (Nat.le_of_dvd (Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff_of_basis b).mpr hx)) hdiv).trans (h _ _ hb)

end Erdos66.PrimeHue
