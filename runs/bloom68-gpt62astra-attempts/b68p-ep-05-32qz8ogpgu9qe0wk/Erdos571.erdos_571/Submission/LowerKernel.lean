import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Interpolation and grid certificates for rooted graph powers

Algebra/counting lemmas from `RootedPowerKernel.lean`, with arbitrary finite index
types for chart inputs, coefficient slots, and edge rows. `generic_grid_bound`
turns coverage of a Cartesian power by polynomial maps of smaller source
dimension into a bound on its side length at a generic coefficient tuple.
-/

open MvPolynomial
open scoped Matrix

namespace Ex571.Lower

theorem exists_relation {K ν : Type} [Field K] [Fintype ν] {μ : Type} [Fintype μ] (h : Fintype.card μ < Fintype.card ν)
    (f : ν → MvPolynomial μ K) :
    ∃ P : MvPolynomial ν K, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  by_contra! hP
  have hi : AlgebraicIndependent K f := algebraicIndependent_iff.mpr fun p hp ↦
    by_contra fun hne ↦ hP p hne hp
  have hc : Fintype.card ν ≤ Fintype.card μ := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype,
      Cardinal.lift_natCast, Fintype.card_fin, Nat.cast_le] using hi.cardinalMk_le_trdeg
  omega

theorem finite_chart_relation {K ν : Type} [Field K] [Fintype ν] {ι : Type*} [Fintype ι]
    (μ : ι → Type) [∀ i, Fintype (μ i)] (h : ∀ i, Fintype.card (μ i) < Fintype.card ν)
    (f : (i : ι) → ν → MvPolynomial (μ i) K) :
    ∃ P : MvPolynomial ν K, P ≠ 0 ∧ ∀ i, aeval (f i) P = 0 := by
  classical
  choose p hp hpf using fun i ↦ exists_relation (h i) (f i)
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp i), fun i ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hpf i)

theorem grid_bound {K : Type*} [Field K] {s : ℕ} {P : MvPolynomial (Fin s) K}
    (hP : P ≠ 0) (S : Finset K)
    (hgrid : ∀ z : Fin s → K, (∀ i, z i ∈ S) → eval z P = 0) :
    S.card ≤ P.totalDegree := by
  classical
  by_contra! h
  have hpos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) h
  have hsz := schwartz_zippel_totalDegree hP S
  rw [Finset.filter_eq_self.mpr (fun z hz ↦ hgrid z (Fintype.mem_piFinset.mp hz)),
    Fintype.card_piFinset_const] at hsz
  have hpos' : 0 < (S.card : ℚ≥0) := by exact_mod_cast hpos
  rw [Nat.cast_pow, div_self (pow_ne_zero _ hpos'.ne'), le_div_iff₀ hpos', one_mul] at hsz
  exact (not_le.mpr h) (by exact_mod_cast hsz)

theorem eval_split {K L α β : Type*} [Field K] [Field L] [Algebra K L]
    (P : MvPolynomial (α ⊕ β) K) (c : β → L) (z : α → L) :
    eval z (MvPolynomial.map (aeval c : MvPolynomial β K →ₐ[K] L).toRingHom
      ((sumAlgEquiv K α β) P)) = aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; cases i <;> simp

/-- A uniform generic bound on the side of a grid covered by charts above a single `c`.
The charts may be evaluated over ANY extension of `K`. -/
theorem generic_grid_bound {K : Type} [Field K] {ι : Type*} [Fintype ι] {s : ℕ} {N : Type} [Fintype N]
    (μ : ι → Type) [∀ i, Fintype (μ i)] (h : ∀ i, Fintype.card (μ i) < s + Fintype.card N)
    (f : (i : ι) → (Fin s ⊕ N) → MvPolynomial (μ i) K) :
    ∃ (g : MvPolynomial N K) (D : ℕ), g ≠ 0 ∧ ∀ {L : Type*} [Field L] [Algebra K L]
      (c : N → L), aeval c g ≠ 0 → ∀ S : Finset L,
      (∀ z : Fin s → L, (∀ j, z j ∈ S) → ∃ (i : ι) (x : μ i → L),
        (fun j ↦ aeval x (f i j)) = Sum.elim z c) → S.card ≤ D := by
  classical
  obtain ⟨P, hP, hPf⟩ := finite_chart_relation μ (fun i ↦ by simpa using h i) f
  let Q := sumAlgEquiv K (Fin s) N P
  have hQ : Q ≠ 0 := (sumAlgEquiv K (Fin s) N).injective.ne (by simpa using hP)
  obtain ⟨e, he⟩ := MvPolynomial.exists_coeff_ne_zero hQ
  refine ⟨coeff e Q, Q.totalDegree, he, ?_⟩
  intro L _ _ c hc S hS
  let ρ := (aeval c : MvPolynomial N K →ₐ[K] L).toRingHom
  have hq : MvPolynomial.map ρ Q ≠ 0 := by
    intro hzero
    apply hc
    change ρ (coeff e Q) = 0
    rw [← coeff_map, hzero, coeff_zero]
  refine (grid_bound hq S ?_).trans (Finset.sup_mono (MvPolynomial.support_map_subset ρ Q))
  intro z hz
  obtain ⟨i, x, hx⟩ := hS z hz
  rw [eval_split, ← hx, ← comp_aeval_apply, hPf, map_zero]

theorem exists_good_specialization {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype L] {N : Type*} [Fintype N] {g : MvPolynomial N K} (hg : g ≠ 0)
    (hcard : g.totalDegree < Fintype.card L) : ∃ c : N → L, aeval c g ≠ 0 := by
  classical
  let ρ := algebraMap K L
  have hl : MvPolynomial.map ρ g ≠ 0 := by
    simpa only [map_zero] using (MvPolynomial.map_injective ρ ρ.injective).ne hg
  by_contra! hbad
  let e := Fintype.equivFin N
  have he : rename e (MvPolynomial.map ρ g) ≠ 0 := (rename_injective _ e.injective).ne (by simpa using hl)
  have hh : (Finset.univ : Finset L).card ≤ g.totalDegree :=
    ((grid_bound he Finset.univ fun z _ ↦ by rw [eval_rename, eval_map]; exact hbad _).trans
      (totalDegree_rename_le _ _)).trans
      (Finset.sup_mono (MvPolynomial.support_map_subset ρ g))
  exact hcard.not_ge (by simpa using hh)

theorem exists_delta {K ν : Type*} [Field K] {e : Type*} [Fintype e] [DecidableEq e] (x : e → ν → K)
    (hx : Function.Injective x) (i : e) :
    ∃ p : MvPolynomial ν K, p.totalDegree ≤ Fintype.card e - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  let s := Finset.univ.erase i
  have hs {j} (hj : j ∈ s) : j ≠ i := (Finset.mem_erase.mp hj).1
  have hdiff (j : s) : ∃ k, x i k ≠ x j.1 k := by
    by_contra! h
    exact hs j.2 (hx (funext h)).symm
  choose k hk using hdiff
  let sep (j : s) : MvPolynomial ν K :=
    C ((x i (k j) - x j.1 (k j))⁻¹) * (X (k j) - C (x j.1 (k j)))
  have hdeg (j : s) : (sep j).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
  refine ⟨∏ j : s, sep j, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (fun j _ ↦ hdeg j)).trans ?_)
    simp [s, Finset.card_erase_of_mem]
  · intro j
    rw [map_prod]
    by_cases hj : j = i
    · subst j
      simp [sep, sub_ne_zero.mpr, hk]
    · rw [if_neg hj]
      have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hjs⟩ : s)) (by simp [sep])

theorem interpolate_edges {K ν : Type*} [Field K] {e : Type*} [Fintype e] [DecidableEq e] (x : e → ν → K)
    (hx : Function.Injective x) (v : e → K) :
    ∃ p : MvPolynomial ν K, p.totalDegree ≤ Fintype.card e - 1 ∧ ∀ j, eval (x j) p = v j := by
  classical
  choose p hdegree heval using exists_delta x hx
  refine ⟨∑ i, C (v i) * p i, totalDegree_finsetSum_le ?_, ?_⟩
  · intro i _
    exact (totalDegree_mul _ _).trans (by simpa using hdegree i)
  · intro j
    simp [heval, mul_ite]

theorem exists_pivot {K e m : Type} [Field K] [Fintype e] [DecidableEq e] [Fintype m]
    (A : Matrix e m K) (h : Function.Surjective A.mulVec) :
    ∃ j : e ↪ m, (A.submatrix id j).det ≠ 0 := by
  classical
  have hs : Submodule.span K (Set.range A.col) = ⊤ :=
    A.range_mulVecLin.symm.trans (LinearMap.range_eq_top.mpr h)
  obtain ⟨κ, g, hg, hsp, hli⟩ := exists_linearIndependent' K A.col
  let _ := Fintype.ofInjective g hg
  let B := Module.Basis.mk hli ((hsp.trans hs).ge)
  have he : Fintype.card e = Fintype.card κ := by simpa using Module.finrank_eq_card_basis B
  let φ := Fintype.equivOfCardEq he
  refine ⟨⟨g ∘ φ, hg.comp φ.injective⟩, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  exact hli.comp φ φ.injective

theorem recover_pivots {K e m : Type*} [Field K] [Fintype e] [DecidableEq e] [Fintype m]
    (A : Matrix e e K) (B : Matrix e m K) (u l : e → K) (v : m → K)
    (h : A *ᵥ u + B *ᵥ v = l) (hd : A.det ≠ 0) :
    A.det⁻¹ • (A.adjugate *ᵥ (l - B *ᵥ v)) = u := by
  rw [← h, add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem dense_level {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    {a b : ℕ} (h : a ≤ 2 * b)
    (F : (Fin b → K) × (Fin b → K) → (Fin a → K)) :
    ∃ l, (Fintype.card K) ^ (2*b-a) ≤ (Finset.univ.filter fun p ↦ F p = l).card := by
  apply Fintype.exists_le_card_fiber_of_mul_le_card
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
  rw [← pow_add, ← pow_add]
  have h' : a + (2 * b - a) = b + b := by omega
  rw [h']

end Ex571.Lower
