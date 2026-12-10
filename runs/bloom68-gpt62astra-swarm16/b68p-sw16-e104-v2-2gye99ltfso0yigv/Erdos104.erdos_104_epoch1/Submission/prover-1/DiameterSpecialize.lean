import Submission.SquareTaylorTensor

/-! # Generic split diameter specialization
Construct two endpoint embeddings on the three-parameter generic split diameter
and pull diameter rigidity back to the original endpoint fields. -/

noncomputable section
namespace Erdos104.DiameterSpecialize

open Erdos104.DiameterAffine Erdos104.SquareTaylor IntermediateField
open scoped TensorProduct IntermediateField
universe u
variable {k : Type u} [Field k]

section Independence
variable {K : Type*} [Field K] [Algebra k K]

theorem pair_iff {x y : K} (hx : Transcendental k x) :
    AlgebraicIndependent k ![x,y] ↔ ¬ Univariate k x y := by
  have h : AlgebraicIndependent k ![x] := algebraicIndependent_iff_transcendental.mpr hx
  let f : Option (Fin 1) → K := fun o => o.elim y ![x]
  let e := finSuccEquiv' (1 : Fin 2)
  have he : f ∘ e = ![x,y] := by funext i; fin_cases i <;> rfl
  have hs : Set.range ![x] = {x} := Set.ext fun z => by
    simp only [Set.mem_range, Set.mem_singleton_iff]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
    · rintro rfl; exact ⟨0,rfl⟩
  rw [← he, algebraicIndependent_equiv e]
  change AlgebraicIndependent k (fun o : Option (Fin 1) => o.elim y ![x]) ↔ _
  rw [h.option_iff_transcendental, hs]
  exact not_congr IntermediateField.isAlgebraic_adjoin_iff.symm

lemma univariate_map {E : Type*} [Field E] [Algebra k E] {x z : E}
    (hx : Transcendental k x) (hz : Univariate k x z) (e : E →ₐ[k] K) :
    Univariate k (e x) (e z) := by
  by_contra hn
  have ht : Transcendental k (e x) := mt (isAlgebraic_algHom_iff e e.injective).mp hx
  have hi := (pair_iff ht).mpr hn
  have he : (e ∘ ![x,z]) = ![e x,e z] := by funext i; fin_cases i <;> rfl
  have hj : AlgebraicIndependent k ![x,z] := .of_comp e (he ▸ hi)
  exact (pair_iff hx).mp hj hz

lemma pair_of_derivations [CharZero k] {x y : K} (D T : Derivation k K K)
    (hx : D x ≠ 0) (htx : T x = 0) (hty : T y ≠ 0) : AlgebraicIndependent k ![x,y] := by
  have hxt : Transcendental k x := by
    intro ha
    have hu : Univariate k (0 : K) x := ha.tower_top _
    exact hx (deriv_eq_zero D hu (map_zero D))
  exact (pair_iff hxt).mpr fun h => hty (deriv_eq_zero T h htx)

lemma shifted_independent [CharZero k] {x y s : K} (hi : AlgebraicIndependent k ![x,y,s]) :
    AlgebraicIndependent k ![x+s,y+4/s] := by
  obtain ⟨D,hD⟩ := exists_derivation hi ![1,0,0]
  obtain ⟨T,hT⟩ := exists_derivation hi ![0,1,0]
  apply pair_of_derivations D T
  · rw [map_add, show D x = 1 from hD 0, show D s = 0 from hD 2, add_zero]
    exact one_ne_zero
  · rw [map_add, show T x = 0 from hT 0, show T s = 0 from hT 2, add_zero]
  · have h4 : T (4 : K) = 0 := by simpa only [map_ofNat] using T.map_algebraMap (4 : k)
    simp [show T y = 1 from hT 1, T.leibniz_div_const _ _ (show T s = 0 from hT 2), h4]

end Independence

/-- Any two field embeddings of a shared parameter field embed compatibly in another field. -/
theorem amalgamate {S E L : Type u} [Field S] [Field E] [Field L] [Algebra k S] [Algebra k E]
    [Algebra k L] (j : S →ₐ[k] E) (l : S →ₐ[k] L) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (e : E →ₐ[k] K) (f : L →ₐ[k] K),
      ∀ z, e (j z) = f (l z) := by
  let : Algebra S E := j.toRingHom.toAlgebra
  let : Algebra S L := l.toRingHom.toAlgebra
  let : IsScalarTower k S E := IsScalarTower.of_algHom j
  let : IsScalarTower k S L := IsScalarTower.of_algHom l
  let R := E ⊗[S] L
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let : I.IsMaximal := hI
  let K := I.ResidueField
  let g : R →ₐ[S] K := IsScalarTower.toAlgHom S R K
  let e := (g.comp Algebra.TensorProduct.includeLeft).restrictScalars k
  let f := (g.comp Algebra.TensorProduct.includeRight).restrictScalars k
  refine ⟨K, inferInstance, inferInstance, e, f, ?_⟩
  intro z
  change g (Algebra.TensorProduct.includeLeft (R := S) (S := S) ((algebraMap S E) z)) =
    g (Algebra.TensorProduct.includeRight (R := S) ((algebraMap S L) z))
  simp only [AlgHom.commutes]

private def paramMap {K : Type*} [Field K] [Algebra k K] {b : Fin 2 → K}
    (h : AlgebraicIndependent k b) : FractionRing (MvPolynomial (Fin 2) k) →ₐ[k] K :=
  IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp h)

private lemma paramMap_var {K : Type*} [Field K] [Algebra k K] {b : Fin 2 → K}
    (h : AlgebraicIndependent k b) (i : Fin 2) :
    paramMap h (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X i)) = b i := by simp [paramMap]

/-- Embed two algebraically independent pairs with matching values in an overfield. -/
theorem amalgamate_pairs {E L : Type u} [Field E] [Field L] [Algebra k E] [Algebra k L]
    {a : Fin 2 → E} {b : Fin 2 → L} (ha : AlgebraicIndependent k a)
    (hb : AlgebraicIndependent k b) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (e : E →ₐ[k] K) (f : L →ₐ[k] K),
      ∀ i, e (a i) = f (b i) := by
  obtain ⟨K,hK,haK,e,f,H⟩ := amalgamate (paramMap ha) (paramMap hb)
  exact ⟨K,hK,haK,e,f,fun i => by simpa only [paramMap_var] using H (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X i))⟩

private theorem map_pair {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L]
    {x y : E} (h : AlgebraicIndependent k ![x,y]) (e : E →ₐ[k] L) :
    AlgebraicIndependent k ![e x, e y] := by
  have he : (e ∘ ![x,y]) = ![e x,e y] := by funext i; fin_cases i <;> rfl
  exact he ▸ h.map' e.injective

private theorem map_triple {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L]
    {x y s : E} (h : AlgebraicIndependent k ![x,y,s]) (e : E →ₐ[k] L) :
    AlgebraicIndependent k ![e x, e y, e s] := by
  have he : (e ∘ ![x,y,s]) = ![e x,e y,e s] := by funext i; fin_cases i <;> rfl
  exact he ▸ h.map' e.injective

/-- The generic three-parameter diameter is realizable by embeddings of the *whole*
endpoint fields. -/
theorem diameter_embeddings [CharZero k] {E L : Type u} [Field E] [Field L]
    [Algebra k E] [Algebra k L] {x y : E} {u v : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v]) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (e : E →ₐ[k] K) (l : L →ₐ[k] K) (s : K),
      AlgebraicIndependent k ![e x,e y,s] ∧ l u = e x + s ∧ l v = e y + 4 / s := by
  let R := MvPolynomial (Fin 3) k
  let W := FractionRing R
  let z : Fin 3 → W := algebraMap R W ∘ MvPolynomial.X
  have hz : AlgebraicIndependent k z := (MvPolynomial.algebraicIndependent_X ..).map'
    (f := IsScalarTower.toAlgHom k R W) (IsFractionRing.injective R W)
  have heq : z ∘ Fin.castSucc = ![z 0,z 1] := by funext i; fin_cases i <;> rfl
  have hz01 := heq ▸ hz.comp Fin.castSucc (Fin.castSucc_injective 2)
  obtain ⟨A,hA,ha,j,i,H⟩ := amalgamate_pairs h hz01
  have h0 : j x = i (z 0) := H 0
  have h1 : j y = i (z 1) := H 1
  have hI : AlgebraicIndependent k ![j x, j y, i (z 2)] := by
    rw [h0,h1]
    have hzz : z = ![z 0,z 1,z 2] := by funext n; fin_cases n <;> rfl
    exact map_triple (hzz ▸ hz) i
  have hm := shifted_independent hI
  obtain ⟨K,hK,haK,l,d,G⟩ := amalgamate_pairs g hm
  refine ⟨K,hK,haK,d.comp j,l,d (i (z 2)),map_triple hI d,?_,?_⟩
  · change l u = d (j x) + d (i (z 2)); rw [← map_add]
    exact G 0
  · change l v = d (j y) + 4 / d (i (z 2))
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_div₀, map_ofNat] using G 1

/-- Agreement on the generic diameter forces the *same* affinities on the original,
separate endpoint fields. The two fresh coordinate pairs need only be coordinatewise
algebraic over the corresponding old inputs. -/
theorem affine_from_diameter [CharZero k] [IsAlgClosed k] {E L : Type u} [Field E] [Field L]
    [Algebra k E] [Algebra k L] {x y X Y : E} {u v U V : L}
    (h : AlgebraicIndependent k ![x,y]) (g : AlgebraicIndependent k ![u,v])
    (hXY : AlgebraicIndependent k ![X,Y])
    (hX : Univariate k x X) (hY : Univariate k y Y) (hU : Univariate k u U) (hV : Univariate k v V)
    (test : ∀ (K : Type u) [Field K] [Algebra k K] (e : E →ₐ[k] K) (l : L →ₐ[k] K),
      splitD (e x) (e y) (l u) (l v) = 4 → disc (splitD (e X) (e Y) (l U) (l V)) = 0) :
    ∃ A B C : k, A ≠ 0 ∧ X = algebraMap k E A * x + algebraMap k E B ∧
      U = algebraMap k L A * u + algebraMap k L B ∧ Y = algebraMap k E (A⁻¹) * y + algebraMap k E C ∧
      V = algebraMap k L (A⁻¹) * v + algebraMap k L C := by
  obtain ⟨K,hK,haK,e,l,s,hi,hu,hv⟩ := diameter_embeddings h g
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hs : s ≠ 0 := fun hs => hi.transcendental 2 (hs ▸ isAlgebraic_zero)
  have hd : splitD (e x) (e y) (l u) (l v) = 4 := by simp [splitD,hu,hv]; field_simp
  obtain h1 | h2 | h4 := disc_splitD_eq_zero_iff.mp (test K e l hd)
  · obtain ⟨D,hD⟩ := exists_derivation hi ![0,0,1]
    have dx : D (e x) = 0 := hD 0
    have ds : D s = 1 := hD 2
    have du : D (l u) ≠ 0 := by simp [hu,dx,ds]
    have hh := isAlgebraic_of_two_inputs D dx du (univariate_map (h.transcendental 0) hX e)
      (h1 ▸ univariate_map (g.transcendental 0) hU l)
    exact False.elim ((map_pair hXY e).transcendental 0 hh)
  · obtain ⟨D,hD⟩ := exists_derivation hi ![0,0,1]
    have dy : D (e y) = 0 := hD 1
    have ds : D s = 1 := hD 2
    have d4 : D (4 : K) = 0 := by simpa only [map_ofNat] using D.map_algebraMap (4 : k)
    have dv : D (l v) ≠ 0 := by simp [hv,dy,ds,Derivation.leibniz_div, smul_eq_mul,d4,hs]
    have hh := isAlgebraic_of_two_inputs D dy dv (univariate_map (h.transcendental 1) hY e)
      (h2 ▸ univariate_map (g.transcendental 1) hV l)
    exact False.elim ((map_pair hXY e).transcendental 1 hh)
  · have nX : e X ∉ Set.range (algebraMap k K) := by
      rintro ⟨a,ha⟩
      exact (map_pair hXY e).transcendental 0 (ha ▸ isAlgebraic_algebraMap a)
    obtain ⟨A,B,C,ha,hX',hU',hY',hV'⟩ := diameter_affine hi
      (univariate_map (h.transcendental 0) hX e) (hu ▸ univariate_map (g.transcendental 0) hU l)
      (univariate_map (h.transcendental 1) hY e) (hv ▸ univariate_map (g.transcendental 1) hV l) nX h4
    refine ⟨A,B,C,ha,e.injective ?_,l.injective ?_,e.injective ?_,l.injective ?_⟩
    · simpa using hX'
    · simpa [hu] using hU'
    · simpa using hY'
    · simpa [hv] using hV'

end Erdos104.DiameterSpecialize
