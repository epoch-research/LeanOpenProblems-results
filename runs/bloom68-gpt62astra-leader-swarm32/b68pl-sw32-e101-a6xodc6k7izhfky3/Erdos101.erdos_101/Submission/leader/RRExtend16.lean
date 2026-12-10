import Submission.BlockExtend16
import Submission.RRAnyPlace16



namespace Erdos101.RRExtend16

open TensorProduct TauCeti TauCeti.AlgebraicGeometry
open BlockExtend16 RRBlocks16

variable {k F L V : Type*} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L]
  [AddCommGroup V] [Module F V] [Module k V] [IsScalarTower k F V]


theorem maps {ι : Type*} (hF : IsFunctionField k F) (D : Divisor k F)
    (q : ι → V) (hq : ∀ i, q i ≠ 0) :
    ∃ A : ι → (Fin D.dim → L) →ₗ[L] (L ⊗[k] V),
      (∀ i, Function.Injective (A i)) ∧
      ∀ i, (A i).range = (block D (q i)).baseChange L := by
  let P := fun i ↦ block D (q i)
  let Z := fun i ↦ (P i).baseChange L
  let instP (i : ι) : FiniteDimensional k (P i) := block_finite hF _ _
  let instZ (i : ι) : FiniteDimensional L (Z i) := Module.Finite.equiv (Submodule.toBaseChange.toLinearEquiv L (P i))
  let instFree (i : ι) : Module.Free L (Z i) := Module.Free.of_equiv (Submodule.toBaseChange.toLinearEquiv L (P i))
  have hd (i) : Module.finrank L (Fin D.dim → L) = Module.finrank L (Z i) := by
    rw [Module.finrank_pi, Fintype.card_fin, finrank_extend, finrank_block _ (hq i)]
  let E := fun i ↦ LinearEquiv.ofFinrankEq (R := L) (Fin D.dim → L) (Z i) (hd i)
  refine ⟨fun i ↦ (Z i).subtype.comp (E i).toLinearMap, fun i ↦ (Z i).injective_subtype.comp (E i).injective, ?_⟩
  intro i
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]


theorem rank_maps {ι : Type*} (D : Divisor k F) (q : ι → V) {m : ℕ}
    (A : ι → (Fin m → L) →ₗ[L] (L ⊗[k] V)) (hA : ∀ i, (A i).range = (block D (q i)).baseChange L)
    (x y z : ι) :
    Module.finrank L ((A x).range ⊔ (A y).range ⊔ (A z).range : Submodule L (L ⊗[k] V)) =
      Module.finrank k (block D (q x) ⊔ block D (q y) ⊔ block D (q z) : Submodule k V) := by
  rw [hA x, hA y, hA z, ← extend_sup, ← extend_sup, finrank_extend]


theorem recover {ι M : Type*} (hF : IsFunctionField k F) (D : Divisor k F) (hD : 0 ≤ D)
    (q : ι → V) (A : ι → (M → L) →ₗ[L] (L ⊗[k] V)) (hinj : ∀ i, Function.Injective (A i))
    (hA : ∀ i, (A i).range = (block D (q i)).baseChange L)
    (S : Finset ι) (i : ι) (hz : ∃ (z : M → L), z ≠ 0 ∧ ∃ w : ι → M → L, A i z = ∑ j ∈ S, A j (w j)) :
    ∃ c : ι → F, (∀ j, (height hF (c j) : ℤ) ≤ 2 * D.degree) ∧ q i = ∑ j ∈ S, c j • q j := by
  obtain ⟨z, hz, w, hw⟩ := hz
  apply expansion_of_nondisjoint hF hD
  refine pull_intersection (L := L) S _ _ (z := A i z) (fun h ↦ hz (hinj i (h.trans (map_zero _).symm))) ?_ ?_
  · rw [← hA]; exact LinearMap.mem_range_self _ _
  · rw [hw]
    refine Submodule.sum_mem _ (fun j hj ↦ ?_)
    exact (le_iSup_of_le j (le_iSup_of_le hj le_rfl) : _ ≤ (⨆ j ∈ S, (block D (q j)).baseChange L))
      (hA j ▸ (A j).mem_range_self _)


theorem system {ι : Type*} (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (s : ℕ) (q : ι → V) (hq : ∀ i, q i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ A : ι → (Fin m → L) →ₗ[L] (L ⊗[k] V), (∀ i, Function.Injective (A i)) ∧
      (∀ (i j u : ι) (a c : Fˣ), height hF (a : F) ≤ s → height hF (c : F) ≤ s →
        q u = (a : F) • q i + (c : F) • q j →
        2 * Module.finrank L ((A i).range ⊔ (A j).range ⊔ (A u).range : Submodule L (L ⊗[k] V)) ≤ 5*m) ∧
      ∀ (S : Finset ι) (i : ι), (∃ (z : Fin m → L), z ≠ 0 ∧ ∃ w : ι → Fin m → L, A i z = ∑ j ∈ S, A j (w j)) →
        ∃ c : ι → F, (∀ j, height hF (c j) ≤ 18*genus k F+16*s+10*P.degree) ∧ q i = ∑ j ∈ S, c j • q j := by
  let t := 9*genus k F+8*s+4*P.degree
  let r := t/P.degree+1
  let D : Divisor k F := (r : ℤ) • WeilDivisor.ofPoint P
  have hD : 0 ≤ D := zsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint _))
    (Int.natCast_nonneg _)
  have hd := P.one_le_degree_of_isFunctionField hF
  have hbounds : t ≤ r * P.degree ∧ r * P.degree ≤ t+P.degree := by
    simp only [r, add_mul, one_mul]
    have h1 := Nat.div_add_mod t P.degree
    have h2 := Nat.mod_lt t hd
    rw [Nat.mul_comm P.degree] at h1
    omega
  have hdeg : D.degree = (r : ℤ) * P.degree := by simp [D]
  have had : (t : ℤ) ≤ D.degree ∧ D.degree ≤ t+P.degree := by rw [hdeg]; exact_mod_cast hbounds
  have hr := Divisor.degree_add_one_sub_genus_le_dim hF D
  have ht : (genus k F : ℤ) ≤ t := by dsimp only [t]; push_cast; omega
  obtain ⟨A,hinj,hA⟩ := maps (L := L) hF D q hq
  refine ⟨D.dim, by omega, A, hinj, ?_, fun S i hz ↦ ?_⟩
  · intro i j u a c ha hc hq'
    rw [rank_maps D q A hA i j u]
    exact RRAnyPlace16.spread hF hex P r s hbounds.1 a c ha hc _ _ _ hq'
  · obtain ⟨v,hv,hx⟩ := recover hF D hD q A hinj hA S i hz
    refine ⟨v,fun j ↦ ?_,hx⟩
    have hh := hv j
    have hdeg' := had.2
    dsimp only [t] at hdeg'
    omega

private theorem restrict_rank {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (P : Submodule ℂ W) : Module.finrank ℝ (P.restrictScalars ℝ) = 2 * Module.finrank ℂ P := by
  have h := ((Submodule.restrictScalarsEquiv ℝ ℂ W P).restrictScalars ℝ).finrank_eq
  rw [h, ← Module.finrank_mul_finrank ℝ ℂ P, Complex.finrank_real_complex]


theorem complex_system [Algebra k ℂ] {ι : Type*} (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (s : ℕ) (q : ι → V) (hq : ∀ i, q i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ A : ι → (Fin m → ℝ) →ₗ[ℝ] (ℂ ⊗[k] V), (∀ i, Function.Injective (A i)) ∧
      (∀ (i j u : ι) (a c : Fˣ), height hF (a : F) ≤ s → height hF (c : F) ≤ s →
        q u = (a : F) • q i + (c : F) • q j →
        2 * Module.finrank ℝ ((A i).range ⊔ (A j).range ⊔ (A u).range : Submodule ℝ (ℂ ⊗[k] V)) ≤ 5*m) ∧
      ∀ (S : Finset ι) (i : ι), (∃ (z : Fin m → ℝ), z ≠ 0 ∧ ∃ w : ι → Fin m → ℝ, A i z = ∑ j ∈ S, A j (w j)) →
        ∃ c : ι → F, (∀ j, height hF (c j) ≤ 18*genus k F+16*s+10*P.degree) ∧ q i = ∑ j ∈ S, c j • q j := by
  obtain ⟨m, hm, A, hA, hdim, hre⟩ := system (L := ℂ) hF hex P s q hq
  let E : (Fin (2*m) → ℝ) ≃ₗ[ℝ] (Fin m → ℂ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ (Fin m → ℂ),
      Complex.finrank_real_complex, Module.finrank_pi, Fintype.card_fin])
  let B i := (A i).restrictScalars ℝ ∘ₗ E.toLinearMap
  have hrange i : (B i).range = (A i).range.restrictScalars ℝ := by
    simp [B, LinearMap.range_comp, LinearMap.range_restrictScalars]
  refine ⟨2*m, by omega, B, fun i ↦ (hA i).comp E.injective, ?_, ?_⟩
  · intro i j u a c ha hc he
    have h := hdim i j u a c ha hc he
    rw [hrange, hrange, hrange, ← Submodule.restrictScalars_sup, ← Submodule.restrictScalars_sup, restrict_rank]
    omega
  · rintro S i ⟨z, hz, w, hw⟩
    exact hre S i ⟨E z, fun h ↦ hz (E.injective (h.trans (map_zero _).symm)), fun j ↦ E (w j), hw⟩

end Erdos101.RRExtend16







