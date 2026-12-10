import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Finite interpolation bounds in affine space and on a hypersurface

Evaluation on a finite family of points is surjective in degree `k` if each point has
an interpolating polynomial nonzero there and zero at the other points. A nonzero
polynomial `f` vanishing on the points puts a copy of the space of polynomials of
degree at most `k - f.totalDegree` in the kernel, when `f.totalDegree ≤ k`.
Counting monomials and applying Pascal's identity saves one power of `k+1`.
-/

namespace RootHilbert

noncomputable section

open MvPolynomial Module

/-- Homogenize an exponent vector by adjoining its unused degree as coordinate zero. -/
private def pad (m k : ℕ) :
    {a : Fin m → ℕ // ∑ i, a i ≤ k} ≃ {b : Fin (m + 1) → ℕ // ∑ i, b i = k} where
  toFun a := ⟨Fin.cons (k - ∑ i, a.val i) a.val, by
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using Nat.sub_add_cancel a.property⟩
  invFun b := ⟨fun i => b.val i.succ, by
    have h := b.property
    rw [Fin.sum_univ_succ] at h
    change ∑ i : Fin m, b.val i.succ ≤ k
    omega⟩
  left_inv a := by ext i; simp
  right_inv b := by
    have h := b.property
    rw [Fin.sum_univ_succ] at h
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; omega
    | succ j => simp

/-- The affine Hilbert function, including `m = 0` and `k = 0`. -/
theorem finrank_restrictTotalDegree (K : Type*) [Field K] (m k : ℕ) :
    finrank K (restrictTotalDegree (Fin m) K k) = (k + m).choose m := by
  classical
  let S := {a : Fin m →₀ ℕ | a.sum (fun _ n => n) ≤ k}
  let e : S ≃ {a : Fin m → ℕ // ∑ i, a i ≤ k} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by simp [Finsupp.sum_fintype, S])
  let e' := (e.trans (pad m k)).trans (Sym.equivNatSumOfFintype (Fin (m + 1)) k).symm
  calc
    _ = Fintype.card (Sym (Fin (m + 1)) k) :=
      finrank_eq_card_basis ((basisRestrictSupport K S).reindex e')
    _ = (k + m).choose k := by rw [Sym.card_sym_eq_choose, Fintype.card_fin]; congr 1; omega
    _ = _ := Nat.choose_symm_add

/-- Adding `d` degree layers in `r+1` variables costs at most `d*(s+d+1)^r` monomials. -/
private theorem choose_growth (s d r : ℕ) :
    (s + d + (r+1)).choose (r+1) ≤ (s + (r+1)).choose (r+1) + d * (s+d+1)^r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show s + (d+1) + (r+1) = (s+d+(r+1))+1 by omega, Nat.choose_succ_succ']
    have h₁ : (s+d+(r+1)).choose r ≤ (s+(d+1)+1)^r := by
      rw [show s+d+(r+1) = (s+d+1)+r by omega]
      exact (Nat.choose_add_le_add_one_pow _ _)
    have h₂ : d * (s+d+1)^r ≤ d * (s+(d+1)+1)^r :=
      Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) r)
    rw [Nat.succ_mul]
    omega

variable {K : Type*} [Field K] {m k : ℕ}

/-- Multiplication by `f` on degree-bounded polynomial spaces. -/
private def mulInto {s : ℕ} (f : MvPolynomial (Fin m) K) (hs : f.totalDegree + s ≤ k) :
    restrictTotalDegree (Fin m) K s →ₗ[K] restrictTotalDegree (Fin m) K k where
  toFun u := ⟨f * u.val, (mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_mul _ _).trans <| (Nat.add_le_add_left
      ((mem_restrictTotalDegree _ _ _).mp u.property) _).trans hs⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

/-- If all multiples of `f` are killed, the image loses at least the dimension in degree `s`,
provided multiplication by `f` carries degree `s` to degree `k`. -/
theorem finrank_range_add_choose_le {s : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0) (hs : f.totalDegree + s ≤ k)
    (φ : restrictTotalDegree (Fin m) K k →ₗ[K] V) (hkill : ∀ u, f ∣ u.val → φ u = 0) :
    finrank K φ.range + (s+m).choose m ≤ (k+m).choose m := by
  let M := mulInto f hs
  have hinj : Function.Injective M := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hnz (congrArg Subtype.val h))
  have hker : M.range ≤ φ.ker := by
    rintro _ ⟨u, rfl⟩
    exact hkill _ ⟨u.val, rfl⟩
  have hb := Submodule.finrank_mono hker
  rw [← (LinearEquiv.ofInjective M hinj).finrank_eq, finrank_restrictTotalDegree] at hb
  have he := φ.finrank_range_add_finrank_ker
  rw [finrank_restrictTotalDegree] at he
  omega

/-- Uniform Hilbert bound for any linear tests that annihilate the multiples of `f`.
It also works below the degree of `f`, where there is no space of multiples to subtract. -/
theorem finrank_range_le_degree_mul_pow {V : Type*} [AddCommGroup V] [Module K V]
    (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0)
    (φ : restrictTotalDegree (Fin m) K k →ₗ[K] V) (hkill : ∀ u, f ∣ u.val → φ u = 0) :
    finrank K φ.range ≤ f.totalDegree * (k+1)^(m-1) := by
  by_cases hd : f.totalDegree ≤ k
  · let s := k - f.totalDegree
    have hs : s + f.totalDegree = k := Nat.sub_add_cancel hd
    have h := finrank_range_add_choose_le f hnz (s := s) (by omega) φ hkill
    cases m with
    | zero => simp only [Nat.choose_zero_right] at h; omega
    | succ r =>
      have h' := choose_growth s f.totalDegree r
      rw [hs] at h'
      simp only [Nat.succ_sub_one]
      omega
  · have h := φ.finrank_range_le
    rw [finrank_restrictTotalDegree] at h
    apply h.trans ((Nat.choose_add_le_add_one_pow k m).trans ?_)
    cases m with
    | zero => simpa using (show 1 ≤ f.totalDegree by omega)
    | succ r =>
      simpa only [pow_succ', Nat.succ_sub_one] using
        Nat.mul_le_mul_right ((k+1)^r) (Nat.lt_of_not_ge hd)

section Indexed

variable {ι : Type*} [Fintype ι] (z : ι → Fin m → K)

private def evalAt (k : ℕ) : restrictTotalDegree (Fin m) K k →ₗ[K] (ι → K) where
  toFun q i := eval (z i) q.val
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp [smul_eval]

variable (p : ι → MvPolynomial (Fin m) K) (hdeg : ∀ i, (p i).totalDegree ≤ k)
    (hdiag : ∀ i, eval (z i) (p i) ≠ 0) (hoff : ∀ i j, i ≠ j → eval (z j) (p i) = 0)

include hdeg hdiag hoff

/-- Normalized delta polynomials span all functions on the index set under evaluation. -/
private theorem finrank_evalAt : finrank K (evalAt z k).range = Fintype.card ι := by
  classical
  let A (i : ι) : restrictTotalDegree (Fin m) K k :=
    ⟨p i, (mem_restrictTotalDegree _ _ _).mpr (hdeg i)⟩
  have hsurj : Function.Surjective (evalAt z k) := by
    intro v
    refine ⟨∑ i, (v i / eval (z i) (p i)) • A i, ?_⟩
    funext j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · exact div_mul_cancel₀ _ (hdiag j)
    · intro i _ hij
      change _ * eval (z j) (p i) = 0
      rw [hoff i j hij, mul_zero]
    · simp
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi]

/-- Ambient bound for an indexed family: an injectivity hypothesis on `z` is not needed. -/
theorem fintype_card_le_choose : Fintype.card ι ≤ (k+m).choose m := by
  rw [← finrank_evalAt z p hdeg hdiag hoff, ← finrank_restrictTotalDegree K m k]
  exact (evalAt z k).finrank_range_le

/-- Power bound for an indexed family with delta interpolants. -/
theorem fintype_card_le_pow : Fintype.card ι ≤ (k+1)^m :=
  (fintype_card_le_choose z p hdeg hdiag hoff).trans (Nat.choose_add_le_add_one_pow k m)

/-- A hypersurface of degree `d` saves one exponent at a cost of at most `d`. -/
theorem fintype_card_le_degree_mul_pow (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0)
    (hzero : ∀ i, eval (z i) f = 0) : Fintype.card ι ≤ f.totalDegree * (k+1)^(m-1) := by
  rw [← finrank_evalAt z p hdeg hdiag hoff]
  apply finrank_range_le_degree_mul_pow f hnz
  rintro u ⟨q, hq⟩
  funext i
  change eval (z i) u.val = 0
  rw [hq, map_mul, hzero i, zero_mul]

/-- Quadratic hypersurface cap for labeled points, also valid for `k = 0` or `m = 0`. -/
theorem fintype_card_le_two_mul_pow (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0)
    (hfdeg : f.totalDegree ≤ 2) (hzero : ∀ i, eval (z i) f = 0) :
    Fintype.card ι ≤ 2 * (k+1)^(m-1) :=
  (fintype_card_le_degree_mul_pow z p hdeg hdiag hoff f hnz hzero).trans
    (Nat.mul_le_mul_right _ hfdeg)

end Indexed

section Finset

variable (X : Finset (Fin m → K)) (p : X → MvPolynomial (Fin m) K)
    (hdeg : ∀ x, (p x).totalDegree ≤ k) (hdiag : ∀ x : X, eval x.val (p x) ≠ 0)
    (hoff : ∀ x y : X, x ≠ y → eval y.val (p x) = 0)

include hdeg hdiag hoff

/-- A degree-`k` interpolated finset is bounded by the affine Hilbert function. -/
theorem card_le_choose : X.card ≤ (k+m).choose m := by
  simpa only [Fintype.card_coe] using fintype_card_le_choose Subtype.val p hdeg hdiag hoff

/-- The ambient cap, with constant `1` in every dimension. -/
theorem card_le_pow : X.card ≤ (k+1)^m :=
  (card_le_choose X p hdeg hdiag hoff).trans (Nat.choose_add_le_add_one_pow k m)

/-- The hypersurface cap with its actual degree as the constant. -/
theorem card_le_degree_mul_pow (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0)
    (hzero : ∀ x ∈ X, eval x f = 0) : X.card ≤ f.totalDegree * (k+1)^(m-1) := by
  simpa only [Fintype.card_coe] using fintype_card_le_degree_mul_pow Subtype.val p hdeg hdiag hoff
    f hnz (fun x : X => hzero x.val x.property)

/-- The quadratic hypersurface cap, with constant `2` independent of dimension and coefficients. -/
theorem card_le_two_mul_pow (f : MvPolynomial (Fin m) K) (hnz : f ≠ 0)
    (hfdeg : f.totalDegree ≤ 2) (hzero : ∀ x ∈ X, eval x f = 0) :
    X.card ≤ 2 * (k+1)^(m-1) :=
  (card_le_degree_mul_pow X p hdeg hdiag hoff f hnz hzero).trans (Nat.mul_le_mul_right _ hfdeg)

end Finset

/-- In zero variables a nonzero polynomial is a nonzero constant: its zero set is empty,
without any interpolation assumption. -/
theorem eq_empty_of_vanish_fin_zero (X : Finset (Fin 0 → K)) (f : MvPolynomial (Fin 0) K)
    (hnz : f ≠ 0) (hzero : ∀ x ∈ X, eval x f = 0) : X = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hz := hzero x hx
  rw [f.eq_C_of_isEmpty, eval_C] at hz
  exact hnz ((f.eq_C_of_isEmpty).trans (by rw [hz, map_zero]))

end

end RootHilbert
