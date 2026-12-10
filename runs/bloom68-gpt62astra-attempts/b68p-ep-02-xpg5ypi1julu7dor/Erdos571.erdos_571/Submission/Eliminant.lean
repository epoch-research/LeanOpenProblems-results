import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

namespace RootedPowerEliminant
open MvPolynomial
open Cardinal

/-- A polynomial parameterization with fewer inputs than outputs has an annihilator.
The extra input used for an inverse determinant is already included in `n`. -/
theorem map_relation {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {O : Type} [Fintype O] (hlt : n < Fintype.card O)
    (f : O → MvPolynomial (Fin n) R) :
    ∃ P : MvPolynomial O R, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! h
  have ha : AlgebraicIndependent R f := algebraicIndependent_iff.mpr (fun P hp =>
    by_contra fun hP => h P hP hp)
  have hi := ha.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hi
  have ht : Fintype.card O ≤ n := by simpa using hi
  omega

/-- A single nonzero polynomial works for all finitely many charts, as a formal
identity; this makes the annihilator independent of the finite field size. -/
theorem finite_map_relation {R : Type} [CommRing R] [IsDomain R]
    {I : Type*} [Fintype I] {n : I → ℕ} {O : Type} [Fintype O] (hlt : ∀ i, n i < Fintype.card O)
    (f : (i : I) → O → MvPolynomial (Fin (n i)) R) :
    ∃ P : MvPolynomial O R, P ≠ 0 ∧ ∀ i, aeval (f i) P = 0 := by
  classical
  choose h hn hz using fun i => map_relation (hlt i) (f i)
  refine ⟨∏ i, h i, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), ?_⟩
  intro i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

/-- The formal identity on a chart remains an identity after all parameter
values are chosen, including reduction from integer coefficients to a prime field. -/
theorem on_chart {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {O : Type} {n : ℕ} {f : O → MvPolynomial (Fin n) R} {P : MvPolynomial O R}
    (h : aeval f P = 0) (x : Fin n → K) : aeval (fun j => aeval x (f j)) P = 0 := by
  rw [← comp_aeval_apply, h, map_zero]

/-- Choose a single tuple of integer coefficient values and test scalars
before reducing modulo primes. -/
theorem integer_witness {O : Type} {P : MvPolynomial O ℤ} (h : P ≠ 0) :
    ∃ x : O → ℤ, eval x P ≠ 0 := by
  by_contra! hh
  apply h
  exact MvPolynomial.funext (fun x => by simp [hh x])

/-- If a nonzero polynomial vanishes on a Cartesian power, the width of the
Cartesian power is bounded by its degree. -/
theorem grid_bound {R : Type} [CommRing R] [IsDomain R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} (hp : P ≠ 0) (S : Finset R)
    (hz : ∀ x : Fin m → R, (∀ i, x i ∈ S) → eval x P = 0) : S.card ≤ P.totalDegree := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have he : {x ∈ (Fintype.piFinset fun _ : Fin m => S) | eval x P = 0} =
      (Fintype.piFinset fun _ : Fin m => S) := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp, Fintype.mem_piFinset]
    exact hz x
  have h := schwartz_zippel_totalDegree hp S
  rw [he] at h
  have hh : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  simpa [Fintype.card_piFinset, hh.ne', div_le_div_iff_of_pos_right hh, le_div_iff₀ hh] using h

/-- A diagonal factor; repeats do not need to be represented by a disjoint-copy chart. -/
noncomputable def diagonalFactor (R : Type) [CommRing R] (s : ℕ) : MvPolynomial (Fin s) R :=
  ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (X j - X i)

theorem diagonalFactor_ne_zero (R : Type) [CommRing R] [IsDomain R] (s : ℕ) :
    diagonalFactor R s ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr (fun h => (Finset.mem_Ioi.mp hj).ne' (X_injective h))

theorem eval_diagonalFactor_eq_zero {R : Type} [CommRing R] {s : ℕ} {z : Fin s → R}
    (hz : ¬ Function.Injective z) : eval z (diagonalFactor R s) = 0 := by
  classical
  unfold Function.Injective at hz
  push Not at hz
  obtain ⟨i, j, hij, hne⟩ := hz
  rw [diagonalFactor, map_prod]
  rcases lt_or_gt_of_ne hne with h | h
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr h)
    simp [hij]
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr h)
    simp [hij]

theorem distinct_grid_bound {R : Type} [CommRing R] [IsDomain R] {s : ℕ}
    {P : MvPolynomial (Fin s) R} (hp : P ≠ 0) (S : Finset R)
    (hz : ∀ x : Fin s → R, Function.Injective x → (∀ i, x i ∈ S) → eval x P = 0) :
    S.card ≤ (P * diagonalFactor R s).totalDegree := by
  apply grid_bound (mul_ne_zero hp (diagonalFactor_ne_zero R s))
  intro x hx
  by_cases hinj : Function.Injective x
  · simp [hz x hinj hx]
  · simp [eval_diagonalFactor_eq_zero hinj]

/-- Multivariate interpolation on any ordered list of distinct edge inputs:
there is a polynomial of degree at most `m - 1` with indicator values at the inputs. -/
theorem point_indicator {K : Type} [Field K] {d m : ℕ} (x : Fin m → Fin d → K)
    (hx : Function.Injective x) (i : Fin m) :
    ∃ Q : MvPolynomial (Fin d) K, Q.totalDegree ≤ m - 1 ∧
      ∀ j, eval (x j) Q = if i = j then 1 else 0 := by
  classical
  let U := Finset.univ.erase i
  have hw (j : ↥U) : ∃ k, x i k ≠ x (j : Fin m) k := by
    by_contra! hh
    have he := hx (funext hh)
    exact (Finset.mem_erase.mp j.property).1 he.symm
  choose k hk using hw
  let Q (j : ↥U) : MvPolynomial (Fin d) K :=
    (x i (k j) - x j (k j))⁻¹ • (X (k j) + C (-x j (k j)))
  have hd (j : ↥U) : (Q j).totalDegree ≤ 1 :=
    (totalDegree_smul_le ..).trans ((totalDegree_add ..).trans (by simp))
  refine ⟨∏ j : ↥U, Q j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j : ↥U, (Q j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : ↥U, 1 := Finset.sum_le_sum fun j _ => hd j
      _ = m - 1 := by simp [U, Finset.card_erase_of_mem]
  · intro j
    rw [map_prod]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro j _
      simp only [Q, smul_eq_C_mul, map_mul, eval_C, map_add, eval_X, ← sub_eq_add_neg,
        inv_mul_cancel₀ (sub_ne_zero.mpr (hk j))]
    · rw [if_neg he]
      have hj : j ∈ U := Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : ↥U))
      simp [Q]

/-- Specialize the coefficient coordinates of an integral polynomial, leaving its tag
coordinates symbolic. -/
noncomputable def fixCoeffs {c s : ℕ} (u : Fin c → ℤ)
    (P : MvPolynomial (Fin c ⊕ Fin s) ℤ) : MvPolynomial (Fin s) ℤ :=
  aeval (Sum.elim (fun i => C (u i)) (fun i => X i)) P

theorem eval_fixCoeffs {K : Type} [CommRing K] {c s : ℕ} (u : Fin c → ℤ)
    (P : MvPolynomial (Fin c ⊕ Fin s) ℤ) (z : Fin s → K) :
    aeval z (fixCoeffs u P) = aeval (Sum.elim (fun i => (u i : K)) z) P := by
  rw [fixCoeffs, comp_aeval_apply]
  congr 2
  funext i
  cases i <;> simp

/-- The generic specialization / bounded Cartesian power lemma used by the construction.
The charts must include *all* ordered injective tag tuples. One integer coefficient
vector and one bound work in every field in which a fixed nonzero integer survives. -/
theorem specialize_charts {c s : ℕ} {I : Type} [Fintype I] {n : I → ℕ}
    (f : (i : I) → Fin c ⊕ Fin s → MvPolynomial (Fin (n i)) ℤ)
    (hlt : ∀ i, n i < c + s) :
    ∃ (u : Fin c → ℤ) (v : ℤ) (D : ℕ), v ≠ 0 ∧
      ∀ (K : Type) [Field K], (v : K) ≠ 0 → ∀ S : Finset K,
        (∀ z : Fin s → K, Function.Injective z → (∀ i, z i ∈ S) →
          ∃ (i : I) (x : Fin (n i) → K),
            (fun l => aeval x (f i l)) = Sum.elim (fun l => (u l : K)) z) →
        S.card ≤ D := by
  classical
  obtain ⟨P, hP, hPf⟩ := finite_map_relation (by simpa using hlt) f
  obtain ⟨y, hy⟩ := integer_witness hP
  let u : Fin c → ℤ := y ∘ Sum.inl
  let z₀ : Fin s → ℤ := y ∘ Sum.inr
  let Q := fixCoeffs u P
  have hv : eval z₀ Q ≠ 0 := by
    have he : Sum.elim (fun i => (u i : ℤ)) z₀ = y := funext fun i => by cases i <;> rfl
    change aeval z₀ (fixCoeffs u P) ≠ 0
    rw [eval_fixCoeffs]
    simp only [Int.cast_id, he]
    exact hy
  refine ⟨u, eval z₀ Q, (Q * diagonalFactor ℤ s).totalDegree, hv, ?_⟩
  intro K _ hvK S hS
  let φ : ℤ →+* K := Int.castRingHom K
  let QK := map φ Q
  have hQK : QK ≠ 0 := by
    intro h
    apply hvK
    change φ (eval z₀ Q) = 0
    rw [map_eval, show map φ Q = 0 from h, map_zero]
  have hz (z : Fin s → K) (hzi : Function.Injective z) (hzm : ∀ i, z i ∈ S) : eval z QK = 0 := by
    obtain ⟨i, x, hx⟩ := hS z hzi hzm
    change eval z (map φ (fixCoeffs u P)) = 0
    rw [eval_map]
    change aeval z (fixCoeffs u P) = 0
    rw [eval_fixCoeffs, ← hx]
    exact on_chart (hPf i) x
  apply (distinct_grid_bound hQK S hz).trans
  have he : QK * diagonalFactor K s = map φ (Q * diagonalFactor ℤ s) := by
    simp [QK, diagonalFactor]
  rw [he]
  exact Finset.sup_mono (support_map_subset ..)

/-- Recovery of all pivot coefficients using only one scalar inverse, the choice of
that inverse being the only extra input needed by the polynomial chart. -/
theorem pivot_recovery {K : Type} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (c : Fin m → K) (w : K) (hw : w * A.det = 1) :
    w • A.adjugate.mulVec (A.mulVec c) = c := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, hw, one_smul]

end RootedPowerEliminant
