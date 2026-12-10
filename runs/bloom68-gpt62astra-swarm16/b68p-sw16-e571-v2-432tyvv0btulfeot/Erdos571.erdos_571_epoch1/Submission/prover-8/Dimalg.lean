import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde

open MvPolynomial

namespace Dimalg

variable {K : Type} [Field K]

lemma exists_parametric_relation {A P : Type} [Fintype A] [Fintype P]
    (h : Fintype.card A < Fintype.card P)
    (chart : P → MvPolynomial A K) :
    ∃ p : MvPolynomial P K, p ≠ 0 ∧ aeval chart p = 0 := by
  have ni : ¬ AlgebraicIndependent K chart := by
    intro ai
    have h' := ai.cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
      Cardinal.mk_fintype, Nat.cast_le] at h'
    omega
  simp only [algebraicIndependent_iff, not_forall] at ni
  obtain ⟨p, hp0, hp⟩ := ni
  exact ⟨p, hp, hp0⟩

/-- An extension-independent polynomial annihilates a finite union of lower-parameter polynomial images. -/
lemma exists_chart_cover_relation {I P : Type} [Fintype I] [Fintype P]
    {A : I → Type} [∀ i, Fintype (A i)]
    (small : ∀ i, Fintype.card (A i) < Fintype.card P)
    (chart : (i : I) → P → MvPolynomial (A i) K) :
    ∃ R : MvPolynomial P K, R ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (v : P → F),
        (∃ i : I, ∃ x : A i → F, ∀ j, v j = aeval x (chart i j)) → aeval v R = 0 := by
  classical
  choose R hR hzero using fun i => exists_parametric_relation (small i) (chart i)
  refine ⟨∏ i, R i, Finset.prod_ne_zero_iff.mpr (fun i _ => hR i), ?_⟩
  intro F _ _ v h
  obtain ⟨i, x, hv⟩ := h
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [show v = fun j => aeval x (chart i j) from funext hv,
      ← aeval_bind₁, ← aeval_eq_bind₁, hzero i, map_zero]

lemma eval_map_sum {U V F : Type} [Field F] [Algebra K F]
    (u : U → F) (v : V → F) (P : MvPolynomial (U ⊕ V) K) :
    eval u (map (aeval v).toRingHom (sumAlgEquiv K U V P)) =
      aeval (Sum.elim u v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; cases i <;> simp

/-- One nonzero base-parameter polynomial guards a uniform upper bound on sizes of grids
    contained in the zero set of a fixed nonzero polynomial. -/
lemma exists_uniform_grid_bound {U V : Type} [Fintype U]
    (P : MvPolynomial (U ⊕ V) K) (hP : P ≠ 0) :
    ∃ B : MvPolynomial V K, B ≠ 0 ∧ ∃ L : ℕ,
      ∀ (F : Type) [Field F] [Algebra K F] (v : V → F),
        aeval v B ≠ 0 → ∀ S : Finset F,
        (∀ u : U → F, (∀ i, u i ∈ S) → aeval (Sum.elim u v) P = 0) → S.card ≤ L := by
  classical
  let p := sumAlgEquiv K U V P
  have hp : p ≠ 0 := (map_ne_zero_iff (sumAlgEquiv K U V) (sumAlgEquiv K U V).injective).mpr hP
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  refine ⟨p.coeff m, MvPolynomial.mem_support_iff.mp hm, p.totalDegree, ?_⟩
  intro F _ _ v hB S hS
  by_contra! hL
  let q := map (aeval v).toRingHom p
  have hq : q ≠ 0 := by
    intro h
    apply hB
    change (aeval v).toRingHom (p.coeff m) = 0
    rw [← coeff_map, show (map (aeval v).toRingHom) p = 0 from h, coeff_zero]
  apply hq
  refine eq_zero_of_eval_zero_at_prod_finset q (fun _ => S) (fun i => ?_) (fun u hu => ?_)
  · apply lt_of_le_of_lt _ hL
    apply le_trans _ (degreeOf_le_totalDegree p i)
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset _ p)
  · exact (eval_map_sum u v P).trans (hS u hu)

lemma exists_nonzero_specialization {V F : Type} [Fintype V] [Field F] [Fintype F] [Algebra K F]
    (B : MvPolynomial V K) (hB : B ≠ 0) (hF : B.totalDegree < Fintype.card F) :
    ∃ c : V → F, aeval c B ≠ 0 := by
  classical
  by_contra! bad
  have h := eq_zero_of_eval_zero_at_prod_finset (map (algebraMap K F) B) (fun _ : V => Finset.univ)
    (fun i => ?_) (fun c _ => ?_)
  · have := MvPolynomial.map_injective (σ := V) (algebraMap K F) ((algebraMap K F).injective)
    exact hB (this (by simpa using h))
  · simp only [Finset.card_univ]
    apply lt_of_le_of_lt _ hF
    apply le_trans _ (degreeOf_le_totalDegree B i)
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset _ B)
  · simpa [eval_map, aeval_def] using bad c

section linearChart
variable {V U Z I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Polynomial charts for independent systems with a common nonsingular pivot matrix.
`x` assigns variables to the original labels, the free coefficients, and one inverse determinant. -/
lemma exists_linear_system_chart (M : Matrix I I (MvPolynomial V K))
    (N : Matrix I J (MvPolynomial V K)) (rhs : Z → I → MvPolynomial V K)
    (obs : U → MvPolynomial V K) :
    ∃ chart : (U ⊕ (Z × (I ⊕ J))) → MvPolynomial (V ⊕ ((Z × J) ⊕ Unit)) K,
      ∀ (F : Type) [Field F] [Algebra K F] (v : V → F)
        (a : Z → I → F) (b : Z → J → F),
        (M.map (aeval v)).det ≠ 0 →
        (∀ z, (M.map (aeval v)).mulVec (a z) + (N.map (aeval v)).mulVec (b z) =
          fun i => aeval v (rhs z i)) →
        ∃ x : V ⊕ ((Z × J) ⊕ Unit) → F, ∀ i,
          (Sum.elim (fun u => aeval v (obs u))
            (fun h : Z × (I ⊕ J) => Sum.elim (a h.1) (b h.1) h.2) i) = aeval x (chart i) := by
  classical
  let A := V ⊕ ((Z × J) ⊕ Unit)
  let liftP : MvPolynomial V K →ₐ[K] MvPolynomial A K := rename Sum.inl
  let rhs' (z : Z) (i : I) : MvPolynomial A K :=
    liftP (rhs z i) - ∑ j, liftP (N i j) * X (.inr (.inl (z,j)))
  let recov (z : Z) (j : I) : MvPolynomial A K :=
    X (.inr (.inr ())) * ∑ i, liftP (M.adjugate j i) * rhs' z i
  refine ⟨Sum.elim (liftP ∘ obs) (fun h => Sum.elim (recov h.1) (fun j => X (.inr (.inl (h.1,j)))) h.2), ?_⟩
  intro F _ _ v a b hdet hsys
  let MV := M.map (aeval v)
  let NV := N.map (aeval v)
  let x : A → F := Sum.elim v (Sum.elim (fun h : Z × J => b h.1 h.2) (fun _ => MV.det⁻¹))
  have hLift (p : MvPolynomial V K) : aeval x (liftP p) = aeval v p := by simp [x, liftP, aeval_rename, Function.comp_def]
  have hRhs (z : Z) (i : I) : aeval x (rhs' z i) = MV.mulVec (a z) i := by
    have hv := congrFun (hsys z) i
    simp only [Pi.add_apply] at hv
    dsimp only [rhs']; rw [map_sub, hLift, map_sum]
    simp_rw [map_mul, hLift, aeval_X]
    change _ - NV.mulVec (b z) i = MV.mulVec (a z) i
    exact sub_eq_of_eq_add hv.symm
  have hAdj (j i : I) : aeval v (M.adjugate j i) = MV.adjugate j i := by
    exact congrArg (fun m : Matrix I I F => m j i) ((aeval v).map_adjugate M)
  refine ⟨x, ?_⟩
  rintro (u | ⟨z, i | j⟩)
  · exact (hLift _).symm
  · change a z i = aeval x (recov z i)
    dsimp only [recov]; rw [map_mul, aeval_X, map_sum]
    simp_rw [map_mul, hLift, hAdj, hRhs]
    change _ = MV.det⁻¹ * (MV.adjugate.mulVec (MV.mulVec (a z)) i)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [hdet, MV]
  · simp [x]

end linearChart

section separate
open Polynomial

/-- Polynomial encoding a coordinate vector as the coefficients of a univariate polynomial. -/
noncomputable def coordPoly {k : ℕ} {F : Type} [Field F] (x : Fin k → F) : F[X] :=
  ∑ i, Polynomial.monomial i.val (x i)

lemma coeff_coordPoly {k : ℕ} {F : Type} [Field F] (x : Fin k → F) (i : Fin k) :
    (coordPoly x).coeff i.val = x i := by
  classical
  simp [coordPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj]

lemma natDegree_coordPoly_le {k : ℕ} {F : Type} [Field F] (x : Fin k → F) :
    (coordPoly x).natDegree ≤ k := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [coordPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    show ∀ i : Fin k, i.val ≠ n by intro i; omega]

lemma eval_coordPoly {k : ℕ} {F : Type} [Field F] (x : Fin k → F) (t : F) :
    (coordPoly x).eval t = ∑ i, x i * t ^ i.val := by
  simp [coordPoly, Polynomial.eval_finsetSum]

/-- A finite list of base-field linear forms separates any bounded number of
vectors at once, even if the vector entries lie in an extension field. -/
lemma exists_separating_direction {k : ℕ} [Fintype K] {F I : Type} [Field F] [Algebra K F]
    [Fintype I] (x : I → Fin k → F) (hx : Function.Injective x)
    (hK : (Fintype.card I)^2 * k < Fintype.card K) :
    ∃ t : K, Function.Injective (fun i => ∑ j, x i j * (algebraMap K F t)^j.val) := by
  classical
  let d (s : I × I) : F[X] := if s.1 = s.2 then 1 else coordPoly (x s.1) - coordPoly (x s.2)
  let D := ∏ s, d s
  have hd (s : I × I) : d s ≠ 0 := by
    dsimp [d]
    split_ifs with he
    · exact one_ne_zero
    · intro hzero; have hh := sub_eq_zero.mp hzero; apply he; apply hx; funext i
      simpa [coeff_coordPoly] using congrArg (fun p : F[X] => p.coeff i.val) hh
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s _ => hd s)
  have hdeg : D.natDegree ≤ (Fintype.card I)^2 * k := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : I × I, k := Finset.sum_le_sum fun s _ => by
        dsimp [d]; split_ifs
        · simp
        · exact (Polynomial.natDegree_sub_le ..).trans (max_le (natDegree_coordPoly_le _) (natDegree_coordPoly_le _))
      _ = _ := by simp [pow_two]
  obtain ⟨t, ht⟩ : ∃ t : K, D.eval (algebraMap K F t) ≠ 0 := by
    by_contra! hh
    have hcard := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ.image (algebraMap K F)) (p := D) (by
      intro a ha
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      exact (Polynomial.mem_roots hD).mpr (hh u))
    rw [Finset.card_image_of_injective _ (algebraMap K F).injective, Finset.card_univ] at hcard
    omega
  refine ⟨t, fun {i j} hij => ?_⟩
  by_contra hne
  apply ht
  change (Polynomial.evalRingHom (algebraMap K F t)) D = 0
  dsimp only [D]
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  simp [d, hne, eval_coordPoly, hij]

end separate

section relation
variable {V U Z I J D : Type} [Fintype V] [Fintype U] [Fintype Z] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype D]

lemma exists_pivot_relation (split' : I ⊕ J ≃ D) (M : Matrix I D (MvPolynomial V K))
    (rhs : Z → I → MvPolynomial V K) (obs : U → MvPolynomial V K)
    (small : Fintype.card V + 1 < Fintype.card U + Fintype.card Z * Fintype.card I) :
    ∃ P : MvPolynomial (U ⊕ (Z × D)) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (v : V → F) (c : Z × D → F),
        ((M.submatrix id (split' ∘ Sum.inl)).map (aeval v)).det ≠ 0 →
        (∀ z, (M.map (aeval v)).mulVec (fun d => c (z,d)) = fun i => aeval v (rhs z i)) →
        aeval (Sum.elim (fun u => aeval v (obs u)) c) P = 0 := by
  classical
  let ML := M.submatrix id (split' ∘ Sum.inl)
  let MR := M.submatrix id (split' ∘ Sum.inr)
  obtain ⟨chart, hchart⟩ := exists_linear_system_chart ML MR rhs obs
  let φ (i : U ⊕ (Z × D)) := chart (i.map id (Prod.map id split'.symm))
  have hcard : Fintype.card (V ⊕ ((Z × J) ⊕ Unit)) < Fintype.card (U ⊕ (Z × D)) := by
    rw [Fintype.card_sum] at *
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
    have h := Fintype.card_congr split'
    simp only [Fintype.card_sum] at h
    rw [← h, Nat.mul_add]
    omega
  obtain ⟨P, hP, hzero⟩ := exists_parametric_relation hcard φ
  refine ⟨P, hP, ?_⟩
  intro F _ _ v c hdet hsys
  let a (z : Z) (i : I) := c (z, split' (Sum.inl i))
  let b (z : Z) (j : J) := c (z, split' (Sum.inr j))
  have hs (z : Z) : (ML.map (aeval v)).mulVec (a z) + (MR.map (aeval v)).mulVec (b z) =
      fun i => aeval v (rhs z i) := by
    ext i
    have hs := congrFun (hsys z) i
    change (∑ d, _) = _ at hs
    rw [← Equiv.sum_comp split', Fintype.sum_sum_type] at hs
    exact hs
  obtain ⟨x, hx⟩ := hchart F v a b hdet hs
  have hx' : Sum.elim (fun u => aeval v (obs u)) c = fun i => aeval x (φ i) := by
    ext (u | ⟨z,d⟩)
    · exact hx (.inl u)
    · obtain ⟨i | j, rfl⟩ := split'.surjective d
      · simpa [φ] using hx (.inr (z, .inl i))
      · simpa [φ] using hx (.inr (z, .inr j))
  rw [hx', ← aeval_bind₁, ← aeval_eq_bind₁, hzero, map_zero]

end relation

section family
variable {k m n : ℕ} [Fintype K]
variable {V U Z : Type} [Fintype V] [Fintype U] [Fintype Z]

/-- Basis function for the polynomial map defining the host graph. -/
noncomputable def feature {A : Type} [CommSemiring A] [Algebra K A] (x : Fin k → A)
    (d : K × Fin m) : A := (∑ j, x j * (algebraMap K A d.1)^j.val)^d.2.val

lemma exists_direction_relation (t : K) (hm : n ≤ m) (pts : Fin n → Fin k → MvPolynomial V K)
    (rhs : Z → Fin n → MvPolynomial V K) (obs : U → MvPolynomial V K)
    (small : Fintype.card V + 1 < Fintype.card U + Fintype.card Z * n) :
    ∃ P : MvPolynomial (U ⊕ (Z × (K × Fin m))) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (v : V → F) (c : Z × (K × Fin m) → F),
        Function.Injective (fun i => ∑ j, aeval v (pts i j) * (algebraMap K F t)^j.val) →
        (∀ z i, (∑ d, feature (fun j => aeval v (pts i j)) d * c (z,d)) = aeval v (rhs z i)) →
        aeval (Sum.elim (fun u => aeval v (obs u)) c) P = 0 := by
  classical
  let emb (i : Fin n) : K × Fin m := (t, Fin.castLE hm i)
  have inj : Function.Injective emb := fun _ _ h => Fin.castLE_injective hm (congrArg Prod.snd h)
  let J := {d : K × Fin m // d ∉ Set.range emb}
  let split' : Fin n ⊕ J ≃ K × Fin m :=
    ((Equiv.ofInjective emb inj).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range emb))
  have hsplit (i : Fin n) : split' (Sum.inl i) = (t, Fin.castLE hm i) := rfl
  let M : Matrix (Fin n) (K × Fin m) (MvPolynomial V K) := fun i d => feature (pts i) d
  obtain ⟨P,hP,h⟩ := exists_pivot_relation split' M rhs obs (by simpa using small)
  refine ⟨P,hP,?_⟩
  intro F _ _ v c hin hsys
  apply h F v c
  · let nodes (i : Fin n) := ∑ j, aeval v (pts i j) * (algebraMap K F t)^j.val
    have eqM : ((M.submatrix id (split' ∘ Sum.inl)).map (aeval v)) = Matrix.vandermonde nodes := by
      ext i j
      change aeval v (feature (pts i) (split' (.inl j))) = nodes i ^ j.val
      rw [hsplit]; simp [feature, nodes]
    exact eqM ▸ Matrix.det_vandermonde_ne_zero_iff.mpr hin
  · intro z; ext i
    change (∑ d, aeval v (feature (pts i) d) * c (z, d)) = _
    simpa [feature] using hsys z i

/-- One nonzero annihilator works for arbitrary distinct sites; its specialization to every
    coefficient/evaluation assignment satisfying the system is zero. -/
lemma exists_pattern_relation (hm : n ≤ m) (hK : m^2 * k < Fintype.card K)
    (pts : Fin n → Fin k → MvPolynomial V K) (rhs : Z → Fin n → MvPolynomial V K)
    (obs : U → MvPolynomial V K)
    (small : Fintype.card V + 1 < Fintype.card U + Fintype.card Z * n) :
    ∃ P : MvPolynomial (U ⊕ (Z × (K × Fin m))) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (v : V → F) (c : Z × (K × Fin m) → F),
        Function.Injective (fun i j => aeval v (pts i j)) →
        (∀ z i, (∑ d, feature (fun j => aeval v (pts i j)) d * c (z,d)) = aeval v (rhs z i)) →
        aeval (Sum.elim (fun u => aeval v (obs u)) c) P = 0 := by
  classical
  choose P hP h using fun (t:K) => exists_direction_relation t hm pts rhs obs small
  refine ⟨∏ t, P t, Finset.prod_ne_zero_iff.mpr (fun t _ => hP t), ?_⟩
  intro F _ _ v c hinj hsys
  have hKF : Fintype.card (Fin n)^2 * k < Fintype.card K := by
    simp only [Fintype.card_fin]; exact (Nat.mul_le_mul_right k (Nat.pow_le_pow_left hm 2)).trans_lt hK
  obtain ⟨t,ht⟩ := exists_separating_direction (K := K) _ hinj hKF
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (h t F v c ht hsys)

end family

/-- Uniform (both in the field extension and in the tuple of witnesses) projection size
bound for any finite list of combinatorial incidence patterns. The parameters `v` include
all vertex coordinates; in a graph application there are `n i` distinct edges for pattern `i`,
`Z` equations per edge, and `U` one-scalar observations (one per copy).
No geometry, field closure, or probability is used. -/
theorem exists_incidence_avoiding_coefficients {k m : ℕ} [Fintype K]
    {I U Z : Type} [Fintype I] [Fintype U] [Fintype Z] {V : I → Type} [∀ i, Fintype (V i)]
    (n : I → ℕ) (hm : ∀ i, n i ≤ m) (hK : m^2 * k < Fintype.card K)
    (pts : (i : I) → Fin (n i) → Fin k → MvPolynomial (V i) K)
    (rhs : (i : I) → Z → Fin (n i) → MvPolynomial (V i) K)
    (obs : (i : I) → U → MvPolynomial (V i) K)
    (small : ∀ i, Fintype.card (V i) + 1 < Fintype.card U + Fintype.card Z * n i) :
    ∃ L Q : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F], Q < Fintype.card F →
      ∃ c : Z × (K × Fin m) → F, ∀ S : Finset F,
        (∀ u : U → F, (∀ j, u j ∈ S) → ∃ i : I, ∃ v : V i → F,
          Function.Injective (fun e j => aeval v (pts i e j)) ∧
          (∀ z e, (∑ d, feature (fun j => aeval v (pts i e j)) d * c (z,d)) = aeval v (rhs i z e)) ∧
          (∀ j, u j = aeval v (obs i j))) → S.card ≤ L := by
  classical
  choose p hp h using fun i => exists_pattern_relation (hm i) hK (pts i) (rhs i) (obs i) (small i)
  let P := ∏ i, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  obtain ⟨B, hB, L, hguard⟩ := exists_uniform_grid_bound P hP
  refine ⟨L, B.totalDegree, ?_⟩
  intro F _ _ _ hsize
  obtain ⟨c, hc⟩ := exists_nonzero_specialization (F := F) B hB hsize
  refine ⟨c, fun S hS => hguard F c hc S (fun u hu => ?_)⟩
  obtain ⟨i, v, hinj, hsys, huv⟩ := hS u hu
  change aeval (Sum.elim u c) (∏ i, p i) = 0
  rw [map_prod, show u = _ from funext huv]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h i F v c hinj hsys)

#print axioms exists_incidence_avoiding_coefficients

end Dimalg
