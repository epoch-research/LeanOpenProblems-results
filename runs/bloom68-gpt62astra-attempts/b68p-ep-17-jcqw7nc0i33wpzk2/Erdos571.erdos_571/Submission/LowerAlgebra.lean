import Submission.Rooted

/-! Algebraic tools for the clean-power lower bound. All the relations below
are over one fixed ground field, not over a growing host field. -/

namespace E571.Lower

open MvPolynomial

/-- The outputs of a rational chart with more outputs than parameters satisfy
one nonzero, extension-uniform polynomial relation. -/
theorem rational_relation {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (dim : Fintype.card I < Fintype.card J) (d : MvPolynomial I K)
    (N : J → MvPolynomial I K) :
    ∃ P : MvPolynomial J K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (x : I → F) (y : J → F),
        aeval x d ≠ 0 → (∀ j, y j * aeval x d = aeval x (N j)) → aeval y P = 0 := by
  classical
  by_cases hd : d = 0
  · exact ⟨1, one_ne_zero, fun F _ _ x y h => False.elim (h (by simp [hd]))⟩
  let A := MvPolynomial I K
  let L := Localization.Away d
  let : IsDomain L := Localization.Away.isDomain hd
  let : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  let : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (.powers d)
  let v : J → L := fun j => algebraMap A L (N j) * IsLocalization.Away.invSelf d
  have h : ¬ AlgebraicIndependent K v := by
    intro hv
    have hle := hv.cardinalMk_le_trdeg
    rw [← trdeg_add_eq K A, (trdeg_eq_zero : Algebra.trdeg A L = 0), add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
      Cardinal.mk_fintype, Cardinal.mk_fintype] at hle
    exact dim.not_ge (by exact_mod_cast hle)
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P, he, hP⟩ := h
  refine ⟨P, hP, ?_⟩
  intro F _ _ x y hxd hy
  let f : L →ₐ[K] F := IsLocalization.Away.liftAlgHom d (f := aeval x) (isUnit_iff_ne_zero.mpr hxd)
  have hf (a : A) : f (algebraMap A L a) = aeval x a := by
    exact IsLocalization.Away.lift_eq (S := L) d (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hxd) a
  have hv (j : J) : f (v j) = y j := by
    apply mul_right_cancel₀ hxd
    rw [hy, ← hf d, ← map_mul]
    dsimp [v]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf d), IsLocalization.Away.mul_invSelf,
      mul_one, hf]
  have hh := DFunLike.congr_fun (comp_aeval v f) P
  simpa [hv, he] using hh.symm

/-- The moment-curve direction indexed by `l`. -/
noncomputable def project {K S : Type} [CommSemiring K] [CommSemiring S] [Algebra K S]
    {m : ℕ} (l : K) (z : Fin m → S) : S :=
  ∑ i, z i * (algebraMap K S l) ^ (i : ℕ)

@[simp] theorem map_project {K S F : Type} [CommSemiring K] [CommSemiring S] [CommSemiring F]
    [Algebra K S] [Algebra K F] (f : S →ₐ[K] F) {m : ℕ} (l : K) (z : Fin m → S) :
    f (project l z) = project l (fun i => f (z i)) := by simp [project]

/-- A fixed finite set of directions separates the nodes in every extension. -/
theorem exists_separating {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {m l : ℕ} (hbig : l*l*m < Fintype.card K) (z : Fin l → Fin m → F)
    (hz : Function.Injective z) : ∃ k : K, Function.Injective (fun i => project k (z i)) := by
  classical
  let Q (e : Fin l × Fin l) : Polynomial F := if e.1 = e.2 then 1 else
    Polynomial.ofFn m (z e.1) - Polynomial.ofFn m (z e.2)
  have hQ (e) : Q e ≠ 0 := by
    dsimp [Q]; split_ifs with he
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (fun h => he (hz (Polynomial.injective_ofFn m h)))
  have hdeg (e) : (Q e).natDegree ≤ m := by
    by_cases hm : m = 0
    · subst m; dsimp [Q]; split_ifs <;> simp
    · dsimp [Q]; split_ifs
      · simp
      · exact Polynomial.natDegree_sub_le _ _ |>.trans (max_le
          (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hm) _).le
          (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hm) _).le)
  let P := ∏ e, Q e
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hQ e
  have hd : P.natDegree < Fintype.card K := by
    apply lt_of_le_of_lt _ hbig
    calc
      P.natDegree ≤ ∑ e, (Q e).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _e : Fin l × Fin l, m := Finset.sum_le_sum fun e _ => hdeg e
      _ = l*l*m := by simp
  obtain ⟨k, hk⟩ : ∃ k : K, P.eval (algebraMap K F k) ≠ 0 := by
    by_contra! hn
    exact hP (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (algebraMap K F).injective hn hd)
  refine ⟨k, fun i j hij => ?_⟩
  by_contra hn
  have hproj (v : Fin m → F) : (Polynomial.ofFn m v).eval (algebraMap K F k) = project k v := by
    simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, project]
  apply hk
  rw [show P.eval (algebraMap K F k) = ∏ e, (Q e).eval (algebraMap K F k) by
    simp [P, Polynomial.eval_prod]]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  simp [Q, hn, Polynomial.eval_sub, hproj, hij]

private theorem degree_map_le {K F I : Type} [CommSemiring K] [CommSemiring F]
    (f : K →+* F) (P : MvPolynomial I K) (i : I) :
    ((map f) P).degreeOf i ≤ P.degreeOf i := by
  classical
  exact Multiset.count_le_of_le _ degrees_map_le

/-- Evaluate a polynomial in two blocks by specializing the coefficients first. -/
theorem eval_blocks {Y C K F : Type} [Field K] [Field F] [Algebra K F]
    (P : MvPolynomial (Y ⊕ C) K) (y : Y → F) (c : C → F) :
    eval y (map (aeval c).toRingHom (sumAlgEquiv K Y C P)) = aeval (Sum.elim y c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, hp] <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

/-- Outside the zero set of a nonzero coefficient, a relation cannot vanish on
any sufficiently large product grid of recorded coordinates. -/
theorem specialize_relation {K C Y : Type} [Field K] [Fintype C] [Fintype Y]
    (P : MvPolynomial (Y ⊕ C) K) (hP : P ≠ 0) :
    ∃ d q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      q₀ < Fintype.card F → ∃ c : C → F, ∀ S : Y → Finset F,
        (∀ i, d < (S i).card) →
          ∃ y : Y → F, (∀ i, y i ∈ S i) ∧ aeval (Sum.elim y c) P ≠ 0 := by
  classical
  let Q := sumAlgEquiv K Y C P
  have hQ : Q ≠ 0 := (sumAlgEquiv K Y C).injective.ne (by simpa using hP)
  obtain ⟨u, hu⟩ : ∃ u, Q.coeff u ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.ext _ _ fun u => by simp [h])
  let H := Q.coeff u
  refine ⟨Q.totalDegree, H.totalDegree, ?_⟩
  intro F _ _ _ hbig
  obtain ⟨c, hc⟩ : ∃ c : C → F, aeval c H ≠ 0 := by
    by_contra! h
    have hz := eq_zero_of_eval_zero_at_prod_finset (map (algebraMap K F) H) (fun _ => Finset.univ)
      (fun i => (degree_map_le _ _ i |>.trans (degreeOf_le_totalDegree _ i)).trans_lt (by simpa using hbig))
      (fun x _ => by simpa [eval_map, aeval_def] using h x)
    exact hu ((map_injective (algebraMap K F) (algebraMap K F).injective) (by simpa using hz))
  refine ⟨c, fun S hS => ?_⟩
  by_contra! h
  let Q' := map (aeval c).toRingHom Q
  have hz : Q' = 0 := eq_zero_of_eval_zero_at_prod_finset _ S
    (fun i => (degree_map_le _ _ i |>.trans (degreeOf_le_totalDegree _ i)).trans_lt (hS i))
    (fun x hx => (eval_blocks P x c).trans (h x hx))
  have he := congrArg (coeff u) hz
  exact hc (by simpa [Q', H, coeff_map] using he)

end E571.Lower
