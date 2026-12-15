import Mathlib

/-!
# Odd-valuation similitudes over the p-adic integers

A p-unimodular bilinear form in even dimension carrying a similitude of odd
valuation has a half-dimensional totally isotropic reduction modulo p.

Only existence of a diagonal pair of bases is used (mathlib proves this by a
rank-decreasing PID lattice recursion). No Smith invariant-factor ordering or
uniqueness is used. The form need not be symmetric and p need not be odd.
-/

open Matrix Finset Module LinearMap
namespace LocalRecursion
set_option maxRecDepth 512
set_option maxHeartbeats 1500000

/-- A basis remains a basis after applying a ring homomorphism to all coordinates. -/
theorem basis_reduce {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    (φ : R →+* K) (b : Basis ι R (ι → R)) :
    ∃ b' : Basis ι K (ι → K), ∀ i j, b' i j = φ (b i j) := by
  classical
  let C : Matrix ι ι R := (Pi.basisFun R ι).toMatrix b
  have hC : IsUnit C.det := by
    have h := (Pi.basisFun R ι).isUnit_det b
    rwa [Basis.det_apply] at h
  let Cp : Matrix ι ι K := C.map φ
  have hCp : IsUnit Cp.det := by
    have h := hC.map φ
    rw [RingHom.map_det] at h
    exact h
  let e : (ι → K) ≃ₗ[K] (ι → K) :=
    Matrix.toLinearEquiv (Pi.basisFun K ι) Cp hCp
  let b' := (Pi.basisFun K ι).map e
  refine ⟨b', ?_⟩
  intro i j
  simp only [b', Basis.map_apply, e, Matrix.toLinearEquiv_apply,
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Cp, Matrix.map_apply,
    C, Basis.toMatrix_apply, Pi.basisFun_repr]

/-- A diagonal pair of bases for an injective map over a PID. The diagonal
coefficients need not be ordered, and no uniqueness theorem is invoked. -/
theorem diagonalize_injective {R ι : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι]
    (f : (ι → R) →ₗ[R] (ι → R)) (hf : Function.Injective f) :
    ∃ (bin bout : Basis ι R (ι → R)) (a : ι → R),
      (∀ i, a i ≠ 0) ∧ ∀ i, f (bin i) = a i • bout i := by
  classical
  let e : (ι → R) ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hr : Module.finrank R (LinearMap.range f) = Module.finrank R (ι → R) := e.finrank_eq.symm
  obtain ⟨bout, a, brange, hbrange⟩ :=
    (LinearMap.range f).exists_smith_normal_form_of_rank_eq (Pi.basisFun R ι) hr
  let bin := brange.map e.symm
  have ha : ∀ i, a i ≠ 0 := by
    intro i hz
    have h0 : (brange i : ι → R) = 0 := by rw [hbrange i, hz, zero_smul]
    exact brange.ne_zero i (Subtype.ext h0)
  refine ⟨bin, bout, a, ha, ?_⟩
  intro i
  have hfbin : f (bin i) = (brange i : ι → R) := by
    change f (e.symm (brange i)) = _
    have he := e.apply_symm_apply (brange i)
    exact congrArg Subtype.val he
  exact hfbin.trans (hbrange i)

/-- The span of pairwise orthogonal vectors is totally isotropic. -/
theorem isotropic_span {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    (Q : LinearMap.BilinForm K V) (v : ι → V) (h : ∀ i j, Q (v i) (v j) = 0) :
    ∀ x ∈ Submodule.span K (Set.range v), ∀ y ∈ Submodule.span K (Set.range v), Q x y = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h i j
    | zero => simp
    | add y z hy hz ihy ihz => simp [ihy, ihz]
    | smul a y hy ih => simp [ih]
  | zero => simp
  | add x z hx hz ihx ihz =>
    intro y hy
    simp [ihx y hy, ihz y hy]
  | smul a x hx ih =>
    intro y hy
    simp [ih y hy]

/-- For a nondegenerate bilinear form in dimension 2m, every isotropic
subspace has dimension at most m; symmetry is not needed. -/
theorem isotropic_dim_le_half {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (m : ℕ)
    (Q : LinearMap.BilinForm K V) (hQ : Q.Nondegenerate)
    (hdim : Module.finrank K V = m + m) (W : Submodule K V)
    (hiso : ∀ x ∈ W, ∀ y ∈ W, Q x y = 0) :
    Module.finrank K W ≤ m := by
  have hle : W ≤ Q.orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hiso y hy x hx
  have h := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hQ W, hdim] at h
  omega

/-- A pairwise isotropic part of a basis has at most half the full cardinality. -/
theorem isotropic_basis_subset_le {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (m : ℕ) (Q : LinearMap.BilinForm K (ι → K)) (hQ : Q.Nondegenerate)
    (hdim : Fintype.card ι = m + m) (b : Basis ι K (ι → K))
    (s : ι → Prop) [DecidablePred s]
    (hiso : ∀ i j : {i // s i}, Q (b i) (b j) = 0) :
    Fintype.card {i // s i} ≤ m := by
  classical
  let v : {i // s i} → (ι → K) := fun i => b i
  have hv : LinearIndependent K v := b.linearIndependent.comp Subtype.val Subtype.val_injective
  let W := Submodule.span K (Set.range v)
  have hi : ∀ x ∈ W, ∀ y ∈ W, Q x y = 0 := isotropic_span Q v hiso
  have hspace : Module.finrank K (ι → K) = m + m := by simpa using hdim
  have hh := isotropic_dim_le_half m Q hQ hspace W hi
  rw [finrank_span_eq_card hv] at hh
  exact hh

section Padic
variable (p : ℕ) [Fact p.Prime]

/-- A nonzero p-adic integer of positive valuation has zero residue. -/
lemma residue_zero_of_pos_val (x : ℤ_[p]) (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    PadicInt.toZMod x = 0 := by
  have hm : x ∈ (Ideal.span {(p : ℤ_[p]) ^ 1} : Ideal ℤ_[p]) :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx 1).2 h
  have hk : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa only [pow_one] using hm
  exact RingHom.mem_ker.mp hk

/-- Coefficients above the midpoint force the original pairing to vanish. -/
lemma valuation_high (k : ℕ) (n a b x y : ℤ_[p])
    (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : n.valuation = 2 * k + 1)
    (haV : k + 1 ≤ a.valuation) (hbV : k + 1 ≤ b.valuation)
    (heq : n * x = a * b * y) : PadicInt.toZMod x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, mul_zero] at heq
    exact (mul_ne_zero hn hx) heq
  have hvEq := congrArg PadicInt.valuation heq
  rw [PadicInt.valuation_mul hn hx,
    PadicInt.valuation_mul (mul_ne_zero ha hb) hy,
    PadicInt.valuation_mul ha hb, hv] at hvEq
  exact residue_zero_of_pos_val p x hx (by omega)

/-- Coefficients at or below the midpoint force the normalized image pairing
to vanish. -/
lemma valuation_low (k : ℕ) (n a b x y : ℤ_[p])
    (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : n.valuation = 2 * k + 1)
    (haV : a.valuation ≤ k) (hbV : b.valuation ≤ k)
    (heq : n * x = a * b * y) : PadicInt.toZMod y = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, mul_zero] at heq
    exact (mul_ne_zero (mul_ne_zero ha hb) hy) heq.symm
  have hvEq := congrArg PadicInt.valuation heq
  rw [PadicInt.valuation_mul hn hx,
    PadicInt.valuation_mul (mul_ne_zero ha hb) hy,
    PadicInt.valuation_mul ha hb, hv] at hvEq
  exact residue_zero_of_pos_val p y hy (by omega)

/-- Reduction of a matrix pairing is the pairing of the reduced vectors. -/
lemma reduce_pairing {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ_[p]) (x y : ι → ℤ_[p]) :
    PadicInt.toZMod (Matrix.toBilin' G x y) =
      Matrix.toBilin' (G.map PadicInt.toZMod)
        (fun i => PadicInt.toZMod (x i)) (fun i => PadicInt.toZMod (y i)) := by
  simp only [Matrix.toBilin'_apply, map_sum, map_mul, Matrix.map_apply]

/-- If B is a similitude of odd scalar valuation for a p-adically unimodular
2m-dimensional Gram matrix G, its mod-p reduction has a totally isotropic
m-dimensional subspace.  G is not assumed symmetric and p is any prime.

The proof uses a diagonalization supplied by a PID rank recursion and a
high/low valuation partition; it does not use Smith uniqueness. -/
theorem exists_isotropic_half_of_odd_similitude
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (hcard : Fintype.card ι = m + m)
    (n : ℤ_[p]) (hn : n ≠ 0) (hv : n.valuation = 2 * k + 1)
    (G B : Matrix ι ι ℤ_[p]) (hG : IsUnit G.det)
    (hB : Bᵀ * G * B = n • G) :
    ∃ W : Submodule (ZMod p) (ι → ZMod p),
      Module.finrank (ZMod p) W = m ∧
      ∀ x ∈ W, ∀ y ∈ W, Matrix.toBilin' (G.map PadicInt.toZMod) x y = 0 := by
  classical
  let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  let Q : LinearMap.BilinForm (ZMod p) (ι → ZMod p) := Matrix.toBilin' (G.map red)
  have hGred : (G.map red).det ≠ 0 := by
    have hu := hG.map red
    rw [RingHom.map_det] at hu
    exact hu.ne_zero
  have hQ : Q.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hGred
  have hdet : B.det ≠ 0 := by
    have hh := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hh
    intro hz
    rw [hz, zero_mul, zero_mul] at hh
    exact (mul_ne_zero (pow_ne_zero _ hn) hG.ne_zero) hh.symm
  let f : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (ι → ℤ_[p]) := Matrix.toLin' B
  have hf : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hdet
  obtain ⟨bin, bout, a, ha, hdiag⟩ := diagonalize_injective f hf
  have hsim : ∀ x y : ι → ℤ_[p], Matrix.toBilin' G (f x) (f y) = n * Matrix.toBilin' G x y := by
    intro x y
    have hh := Matrix.toBilin'_comp G B B
    rw [hB, map_smul] at hh
    have he := congrArg (fun q : LinearMap.BilinForm ℤ_[p] (ι → ℤ_[p]) => q x y) hh
    simpa only [f, LinearMap.BilinForm.comp_apply, LinearMap.smul_apply,
      smul_eq_mul] using he
  have hpair : ∀ i j, n * Matrix.toBilin' G (bin i) (bin j) =
      a i * a j * Matrix.toBilin' G (bout i) (bout j) := by
    intro i j
    have hh := hsim (bin i) (bin j)
    rw [hdiag i, hdiag j] at hh
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh.symm
  obtain ⟨binp, hbinp⟩ := basis_reduce red bin
  obtain ⟨boutp, hboutp⟩ := basis_reduce red bout
  have hbinp' (i : ι) : binp i = fun j => red (bin i j) := funext (hbinp i)
  have hboutp' (i : ι) : boutp i = fun j => red (bout i j) := funext (hboutp i)
  let s : ι → Prop := fun i => k < (a i).valuation
  have hisohigh : ∀ i j : {i // s i}, Q (binp i) (binp j) = 0 := by
    intro i j
    have hi : k + 1 ≤ (a i).valuation := by exact i.2
    have hj : k + 1 ≤ (a j).valuation := by exact j.2
    have hd := valuation_high p k n (a i) (a j) (Matrix.toBilin' G (bin i) (bin j))
      (Matrix.toBilin' G (bout i) (bout j)) hn (ha i) (ha j) hv hi hj (hpair i j)
    rw [hbinp', hbinp', ← reduce_pairing p G]
    exact hd
  have hisolow : ∀ i j : {i // ¬ s i}, Q (boutp i) (boutp j) = 0 := by
    intro i j
    have hi : (a i).valuation ≤ k := by exact Nat.le_of_not_gt i.2
    have hj : (a j).valuation ≤ k := by exact Nat.le_of_not_gt j.2
    have hd := valuation_low p k n (a i) (a j) (Matrix.toBilin' G (bin i) (bin j))
      (Matrix.toBilin' G (bout i) (bout j)) hn (ha i) (ha j) hv hi hj (hpair i j)
    rw [hboutp', hboutp', ← reduce_pairing p G]
    exact hd
  have hhigh : Fintype.card {i // s i} ≤ m :=
    isotropic_basis_subset_le m Q hQ hcard binp s hisohigh
  have hlow : Fintype.card {i // ¬ s i} ≤ m :=
    isotropic_basis_subset_le m Q hQ hcard boutp (fun i => ¬ s i) hisolow
  have hc : Fintype.card {i // ¬ s i} = (m + m) - Fintype.card {i // s i} := by
    simpa only [hcard] using Fintype.card_subtype_compl s
  have hcount : Fintype.card {i // s i} = m := by omega
  let v : {i // s i} → (ι → ZMod p) := fun i => binp i
  let W : Submodule (ZMod p) (ι → ZMod p) := Submodule.span (ZMod p) (Set.range v)
  have hvind : LinearIndependent (ZMod p) v :=
    binp.linearIndependent.comp Subtype.val Subtype.val_injective
  refine ⟨W, ?_, ?_⟩
  · change Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) = m
    rw [finrank_span_eq_card hvind, hcount]
  · exact isotropic_span Q v hisohigh

/-- Every nonzero similitude scalar has even valuation when the reduced
unimodular form has no totally isotropic half-dimensional subspace. -/
theorem even_valuation_of_no_isotropic_half
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (hcard : Fintype.card ι = m + m)
    (n : ℤ_[p]) (hn : n ≠ 0)
    (G B : Matrix ι ι ℤ_[p]) (hG : IsUnit G.det)
    (hB : Bᵀ * G * B = n • G)
    (hnonsplit : ¬ ∃ W : Submodule (ZMod p) (ι → ZMod p),
      Module.finrank (ZMod p) W = m ∧
      ∀ x ∈ W, ∀ y ∈ W, Matrix.toBilin' (G.map PadicInt.toZMod) x y = 0) :
    Even n.valuation := by
  by_contra heven
  obtain ⟨k, hk⟩ := (Nat.not_even_iff_odd.mp heven).exists_bit1
  exact hnonsplit (exists_isotropic_half_of_odd_similitude p m k hcard n hn hk G B hG hB)

end Padic
end LocalRecursion
