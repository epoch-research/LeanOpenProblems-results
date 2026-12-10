import Submission.LowerDependence

/-! Avoiding vanishing on grids of solutions, and separating finite point sets. -/

open Finset Fintype Matrix MvPolynomial
open scoped Matrix

namespace Erdos571.AlgebraicLower

private lemma eval_grid {s : ℕ} {K : Type} [Field K] (P : MvPolynomial (Fin s) K)
    (hp : P ≠ 0) (S : Finset K) (hs : P.totalDegree < S.card) :
    ∃ z : Fin s → K, (∀ i, z i ∈ S) ∧ eval z P ≠ 0 := by
  classical
  by_contra! h
  have hz := schwartz_zippel_totalDegree hp S
  rw [Finset.filter_eq_self.mpr (fun z hz => h z (mem_piFinset.mp hz)), card_piFinset] at hz
  have hs0 : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs0' : 0 < (S.card : ℚ≥0) := by exact_mod_cast hs0
  simp [hs0'.ne'] at hz
  rw [le_div_iff₀ hs0', one_mul] at hz
  exact hs.not_ge (by exact_mod_cast hz)

private lemma eval_expand {O C k K : Type} [Field k] [Field K] [Algebra k K]
    (z : O → K) (c : C → K) (P : MvPolynomial (O ⊕ C) k) :
    eval z (MvPolynomial.map (aeval c).toRingHom ((sumAlgEquiv k O C) P)) =
      aeval (Sum.elim z c) P := by
  induction P using induction_on with
  | C a => simp
  | add p q ih₁ ih₂ => simp only [map_add, *]
  | mul_X p i ih => rcases i with i | i <;> simp only [map_mul, ih] <;> simp

private lemma totalDegree_map_le' {k K U : Type} [CommRing k] [CommRing K] (f : k →+* K)
    (P : MvPolynomial U k) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  exact support_map_subset ..

/-- Given a nonzero `P(z,c)` in two sets of variables, for generic `c`, any
set `S` such that `P(z,c)` vanishes on all ordered *distinct* tuples in `S`
has bounded size. The bound and genericity condition are uniform in the field. -/
lemma bounded_distinct_tuples {k C : Type} [Field k] {s : ℕ}
    (P : MvPolynomial (Fin s ⊕ C) k) (h : P ≠ 0) :
    ∃ Q : MvPolynomial C k, Q ≠ 0 ∧ ∃ n, ∀ (K : Type) [Field K] [Algebra k K]
      (c : C → K) (S : Finset K), (aeval c) Q ≠ 0 →
      (∀ z : Fin s → K, (∀ i, z i ∈ S) → Function.Injective z → (aeval (Sum.elim z c)) P = 0) →
      S.card ≤ n := by
  classical
  let Z : Fin s → MvPolynomial (Fin s ⊕ C) k := fun i => X (.inl i)
  let D := (vandermonde Z).det
  have hD : D ≠ 0 := det_vandermonde_ne_zero_iff.mpr (MvPolynomial.X_injective.comp Sum.inl_injective)
  let H := (sumAlgEquiv k (Fin s) C) (P * D)
  have hH : H ≠ 0 := (sumAlgEquiv k (Fin s) C).injective.ne (mul_ne_zero h hD) |>.trans_eq (by simp)
  obtain ⟨m, hm⟩ := (support_nonempty.mpr hH)
  refine ⟨H.coeff m, mem_support_iff.mp hm, H.totalDegree, ?_⟩
  intro K _ _ c S hc hz
  let G := MvPolynomial.map (aeval c).toRingHom H
  have hG : G ≠ 0 := fun hg => hc (by
    change (aeval c).toRingHom (coeff m H) = 0
    rw [← coeff_map]; change coeff m G = 0; simp [hg])
  by_contra! hlt
  obtain ⟨z, hzS, hzG⟩ := eval_grid G hG S ((totalDegree_map_le' _ H).trans_lt hlt)
  change eval z (MvPolynomial.map (aeval c).toRingHom ((sumAlgEquiv _ _ _) (P * D))) ≠ 0 at hzG
  rw [eval_expand, map_mul, mul_ne_zero_iff] at hzG
  have hd : (vandermonde z).det ≠ 0 := by
    let e := (aeval (R := k) (Sum.elim z c)).toRingHom
    have He : e.mapMatrix (vandermonde Z) = vandermonde z := by
      ext i j
      change (aeval (Sum.elim z c)) (Z i ^ j.val) = z i ^ j.val
      simp [Z]
    have hh : e D = (vandermonde z).det := (e.map_det _).trans (congrArg Matrix.det He)
    rw [← hh]
    exact hzG.2
  exact hzG.1 (hz z hzS (det_vandermonde_ne_zero_iff.mp hd))

/-- For `e` pairwise distinct coordinate vectors, some linear projection defined over the
base field distinguishes all of them. -/
lemma separate_points {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {e d : ℕ} (hz : e * e < Fintype.card k) (v : Fin e → Fin d → K) (hv : Function.Injective v) :
    ∃ t : Fin d → k, Function.Injective (fun i => ∑ j, algebraMap k K (t j) * v i j) := by
  classical
  let V (i : Fin e) : MvPolynomial (Fin d) K := ∑ j, C (v i j) * X j
  have coeffV (i : Fin e) (j : Fin d) : coeff (Finsupp.single j 1) (V i) = v i j := by
    simp [V, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, mul_ite]
  have hV : Function.Injective V := by
    intro i j h
    apply hv
    funext l
    rw [← coeffV i l, h, coeffV]
  let P := (vandermonde V).det
  have hp : P ≠ 0 := det_vandermonde_ne_zero_iff.mpr hV
  have hdeg1 (i : Fin e) : (V i).totalDegree ≤ 1 := by
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le _)
    intro j _
    apply (totalDegree_mul _ _).trans
    simp
  have hpdeg : P.totalDegree ≤ e * e := by
    rw [show P = _ from det_vandermonde V]
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin e, e := by
        gcongr with i
        apply (totalDegree_finsetProd _ _).trans
        calc _ ≤ ∑ _j ∈ Ioi i, 1 := by
                gcongr with j
                exact (totalDegree_sub _ _).trans (max_le (hdeg1 _) (hdeg1 _))
             _ ≤ e := by simpa using (Ioi i).card_le_univ
      _ = _ := by simp
  let S := univ.image (algebraMap k K)
  have hS : S.card = Fintype.card k := card_image_of_injective _ (algebraMap k K).injective
  obtain ⟨t', ht', htV⟩ := eval_grid P hp S (hS ▸ (hpdeg.trans_lt hz))
  have hchoose (i : Fin d) : ∃ u : k, algebraMap k K u = t' i := by
    simpa [S] using ht' i
  choose t H using hchoose
  refine ⟨t, det_vandermonde_ne_zero_iff.mp ?_⟩
  have pcalc : (eval t') P = (vandermonde (fun i => ∑ j, algebraMap k K (t j) * v i j)).det := by
    rw [(eval t').map_det]
    congr 1
    ext i j
    change (eval t') ((V i) ^ j.val) = (∑ l, algebraMap k K (t l) * v i l) ^ j.val
    simp [V, H, mul_comm]
  rwa [← pcalc]

end Erdos571.AlgebraicLower
