import FormalConjecturesUtil
/-! .                                                                                     
                                           -/
namespace Erdos1083
namespace AC
noncomputable section
open PrimeSpectrum MvPolynomial
variable {K : Type*} [Field K] {σ τ : Type*}

abbrev Basic (K : Type*) [Field K] (σ : Type*) := BasicConstructibleSetData (MvPolynomial σ K)
abbrev Code (K : Type*) [Field K] (σ : Type*) := ConstructibleSetData (MvPolynomial σ K)

def evalCode (S : Code K σ) : Set (σ → K) := pointToPoint ⁻¹' S.toSet

theorem mem_evalCode {S : Code K σ} {x : σ → K} :
    x ∈ evalCode S ↔ ∃ D ∈ S, (∀ j, aeval x (D.g j) = 0) ∧ aeval x D.f ≠ 0 := by
  simp only [evalCode, Set.mem_preimage, ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop,
    BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, MvPolynomial.pointToPoint,
    MvPolynomial.mem_vanishingIdeal_singleton_iff]

/-- .                                                                                    -/
def onPoints (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (x : σ → K) : τ → K :=
  fun j => aeval x (φ (X j))

theorem aeval_onPoints (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (x : σ → K) :
    aeval (onPoints φ x) = (aeval x).comp φ := by ext; simp [onPoints]

theorem pointToPoint_onPoints (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) (x : σ → K) :
    pointToPoint (k := K) (onPoints φ x) = PrimeSpectrum.comap φ.toRingHom (pointToPoint x) := by
  ext p
  change p ∈ vanishingIdeal K {onPoints φ x} ↔ φ p ∈ vanishingIdeal K {x}
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, aeval_onPoints]
  rfl

variable [IsAlgClosed K]

/-- .                                                -/
theorem poly_image_iff [Finite σ] (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
    (S : Code K σ) (y : τ → K) :
    pointToPoint (k := K) y ∈ PrimeSpectrum.comap φ.toRingHom '' S.toSet ↔ y ∈ onPoints φ '' evalCode S := by
  classical
  constructor
  · rintro ⟨P, hP, hPy⟩
    obtain ⟨D, hDS, hD⟩ : ∃ D ∈ S, P ∈ D.toSet := by
      simpa only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] using hP
    obtain ⟨hg, hf⟩ : (∀ j, D.g j ∈ P.asIdeal) ∧ D.f ∉ P.asIdeal := by
      simpa only [BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] using hD
    have hex : ∃ (x : σ → K), x ∈ MvPolynomial.zeroLocus K P.asIdeal ∧ aeval x D.f ≠ 0 := by
      by_contra! hn
      exact hf ((MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P.asIdeal).le (hn : _ ∈ vanishingIdeal K _))
    obtain ⟨x, hx, hxf⟩ := hex
    refine ⟨x, mem_evalCode.mpr ⟨D, hDS, fun j => hx _ (hg j), hxf⟩, ?_⟩
    funext j
    have hmem : X j - C (y j) ∈ (pointToPoint (k := K) y).asIdeal := by
      change _ ∈ vanishingIdeal K {y}
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    rw [← hPy] at hmem
    have eq := hx _ (Ideal.mem_comap.mp hmem)
    change (aeval x) (φ (X j - C (y j))) = 0 at eq
    simpa [onPoints, MvPolynomial.algebraMap_eq, sub_eq_zero] using eq
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pointToPoint x, hx, (pointToPoint_onPoints _ _).symm⟩

/-- .                                                                            -/
theorem exists_evalCode_image {n m : ℕ} (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K)
    (s : Code K (Fin m)) (k : ℕ) (d : Multiset (Fin m))
    (hk : ∀ D ∈ s, D.n ≤ k) (hd : ∀ D ∈ s, ∀ j, (D.g j).degrees ≤ d)
    (hφ : ∀ j, (φ (X j)).degrees ≤ d) :
    ∃ t : Code K (Fin n), evalCode t = onPoints φ '' evalCode s ∧
      ∀ D ∈ t, D.n ≤ ChevalleyThm.numBound k m n d ∧
        ∀ i j, (D.g i).degreeOf j ≤ ChevalleyThm.degBound k m n d := by
  obtain ⟨t, ht, hb⟩ := chevalley_mvPolynomial_mvPolynomial φ k d s hk hd hφ
  refine ⟨t, ?_, hb⟩
  ext y
  exact (show pointToPoint (k := K) y ∈ t.toSet ↔ _ from ht ▸ poly_image_iff φ s y)

/-- .                                                                           -/
theorem exists_code_image [Finite σ] [Finite τ] (φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
    (s : Code K σ) : ∃ t : Code K τ, evalCode t = onPoints φ '' evalCode s := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial τ K) (MvPolynomial σ K) := IsScalarTower.of_algHom φ
  have hfin : φ.toRingHom.FinitePresentation :=
    Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.of_restrictScalars_finiteType K _ _)
  obtain ⟨t, ht⟩ := exists_constructibleSetData_iff.mpr <|
    isConstructible_comap_image hfin s.isConstructible_toSet
  refine ⟨t, ?_⟩
  ext y
  exact (show pointToPoint (k := K) y ∈ t.toSet ↔ _ from ht.symm ▸ poly_image_iff φ s y)

variable {ι : Type*}
/-- .                                                                    -/
def specialize (u : ι → K) : MvPolynomial (ι ⊕ σ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim (fun i ↦ C (u i)) X)

omit [IsAlgClosed K] in
@[simp] theorem onPoints_specialize (u : ι → K) (x : σ → K) :
    onPoints (specialize u) x = Sum.elim u x := by
  funext i; cases i <;> simp [onPoints, specialize]

omit [IsAlgClosed K] in
@[simp] theorem evalCode_specialize (s : Code K (ι ⊕ σ)) (u : ι → K) :
    evalCode (s.map (specialize u).toRingHom) = (Sum.elim u) ⁻¹' evalCode s := by
  ext x
  change pointToPoint x ∈ (s.map _).toSet ↔ pointToPoint (k := K) (Sum.elim u x) ∈ s.toSet
  rw [ConstructibleSetData.toSet_map, ← onPoints_specialize, pointToPoint_onPoints]
  rfl

omit [IsAlgClosed K] in
/-- .                                                                                       
                                    -/
theorem exists_degree_bound_specialize (F : MvPolynomial (ι ⊕ σ) K) :
    ∃ N : ℕ, ∀ u : ι → K, ((specialize u) F).totalDegree ≤ N := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun u => by simp [specialize]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨max a b, fun u => by rw [map_add]; exact (totalDegree_add _ _).trans (max_le_max (ha u) (hb u))⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a + 1, fun u => ?_⟩
    rw [map_mul]
    apply (totalDegree_mul _ _).trans
    exact Nat.add_le_add (ha u) (by cases i <;> simp [specialize])

/-- .                                                                                    -/
def Bounded (D : ℕ) (s : Code K σ) : Prop := s.card ≤ D ∧ ∀ C ∈ s,
  C.n ≤ D ∧ C.f.totalDegree ≤ D ∧ ∀ j, (C.g j).totalDegree ≤ D

omit [IsAlgClosed K] in
theorem exists_bound_code_specialize (s : Code K (ι ⊕ σ)) :
    ∃ D, ∀ u : ι → K, Bounded D (s.map (specialize u).toRingHom) := by
  classical
  choose D hD using exists_degree_bound_specialize (K := K) (ι := ι) (σ := σ)
  let b (C : Basic K (ι ⊕ σ)) := max C.n (max (D C.f) (Finset.univ.sup fun j => D (C.g j)))
  refine ⟨max s.card (s.sup b), ?_⟩
  intro u
  constructor
  · exact Finset.card_image_le.trans (le_max_left ..)
  rintro _ hC
  obtain ⟨C, hCs, rfl⟩ := Finset.mem_image.mp hC
  have hc : b C ≤ max s.card (s.sup b) := (Finset.le_sup hCs).trans (le_max_right ..)
  refine ⟨le_trans (le_max_left ..) hc, (hD C.f u).trans ?_, fun i => (hD (C.g i) u).trans ?_⟩
  · exact ((le_max_left ..).trans (le_max_right ..)).trans hc
  · exact (((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..)).trans (le_max_right ..)).trans hc

/-- .                                                                                    
                                                                                          -/
theorem exists_code_projection_family [Finite ι] [Finite σ] [Finite τ]
    (s : Code K (ι ⊕ (σ ⊕ τ))) :
    ∃ t : Code K (ι ⊕ σ), ∀ (u : ι → K) (x : σ → K),
      Sum.elim u x ∈ evalCode t ↔ ∃ y : τ → K, Sum.elim u (Sum.elim x y) ∈ evalCode s := by
  let incl : ι ⊕ σ → ι ⊕ (σ ⊕ τ) := Sum.map id Sum.inl
  let φ := MvPolynomial.rename (R := K) incl
  obtain ⟨t, ht⟩ := exists_code_image φ s
  refine ⟨t, fun u x => ?_⟩
  rw [ht]
  have hcomp (z) : onPoints φ z = z ∘ incl := by funext i; simp [onPoints, φ]
  constructor
  · rintro ⟨z, hz, heq⟩
    refine ⟨z ∘ Sum.inr ∘ Sum.inr, ?_⟩
    rw [hcomp] at heq
    have hwhole : Sum.elim u (Sum.elim x (z ∘ Sum.inr ∘ Sum.inr)) = z := by
      ext (i | (j|k))
      · exact (congrFun heq (Sum.inl i)).symm
      · exact (congrFun heq (Sum.inr j)).symm
      · rfl
    rwa [hwhole]
  · rintro ⟨y, hy⟩
    refine ⟨_, hy, (hcomp _).trans ?_⟩
    funext j; cases j <;> rfl

/-- .                                                                                
                                             -/
theorem uniform_elimination [Finite ι] [Finite σ] [Finite τ]
    (s : Code K (ι ⊕ (σ ⊕ τ))) :
    ∃ D, ∀ u : ι → K, ∃ t : Code K σ, Bounded D t ∧
      ∀ x : σ → K, x ∈ evalCode t ↔ ∃ y : τ → K, Sum.elim u (Sum.elim x y) ∈ evalCode s := by
  obtain ⟨q, hq⟩ := exists_code_projection_family s
  obtain ⟨D, hD⟩ := exists_bound_code_specialize q
  refine ⟨D, fun u => ⟨_, hD u, ?_⟩⟩
  intro x
  rw [evalCode_specialize]
  exact hq u x

omit [IsAlgClosed K] in
/-- .                                                                                        -/
lemma exists_code_compl (q : Code K σ) : ∃ t : Code K σ, evalCode t = (evalCode q)ᶜ := by
  obtain ⟨t, ht⟩ := exists_constructibleSetData_iff.mpr q.isConstructible_toSet.compl
  exact ⟨t, by rw [evalCode, ht]; rfl⟩

/-- .                                                                      -/
def DefSet (s : Set (σ → K)) : Prop := ∃ C : Code K σ, evalCode C = s

omit [IsAlgClosed K] in theorem DefSet.compl {s : Set (σ → K)} (hs : DefSet s) : DefSet sᶜ := by
  obtain ⟨C,rfl⟩ := hs
  exact exists_code_compl C

omit [IsAlgClosed K] in theorem DefSet.union {s t : Set (σ → K)} (hs : DefSet s) (ht : DefSet t) :
    DefSet (s ∪ t) := by
  classical
  obtain ⟨C,rfl⟩ := hs
  obtain ⟨D,rfl⟩ := ht
  refine ⟨C ∪ D, ?_⟩
  ext x
  simp only [mem_evalCode, Finset.mem_union, Set.mem_union]; aesop

omit [IsAlgClosed K] in theorem DefSet.inter {s t : Set (σ → K)} (hs : DefSet s) (ht : DefSet t) :
    DefSet (s ∩ t) := by simpa using (hs.compl.union ht.compl).compl

omit [IsAlgClosed K] in theorem defSet_empty : DefSet (∅ : Set (σ → K)) := by
  refine ⟨∅, ?_⟩
  ext x; simp [mem_evalCode]

omit [IsAlgClosed K] in theorem defSet_univ : DefSet (Set.univ : Set (σ → K)) := by
  simpa using defSet_empty (σ := σ) (K := K) |>.compl

omit [IsAlgClosed K] in theorem defSet_iUnion_fin {ι : Type*} [Finite ι] (s : ι → Set (σ → K))
    (h : ∀ i, DefSet (s i)) : DefSet (⋃ i, s i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ b : Finset ι, DefSet (⋃ i ∈ b, s i) by simpa using this .univ
  intro b
  induction b using Finset.induction_on with
  | empty => simpa using defSet_empty (σ := σ) (K := K)
  | insert i b hi hb => simpa using (h i).union hb

omit [IsAlgClosed K] in theorem defSet_iInter_fin {ι : Type*} [Finite ι] (s : ι → Set (σ → K))
    (h : ∀ i, DefSet (s i)) : DefSet (⋂ i, s i) := by
  simpa using (defSet_iUnion_fin (fun i => (s i)ᶜ) (fun i => (h i).compl)).compl

omit [IsAlgClosed K] in theorem defSet_poly_zero (f : MvPolynomial σ K) :
    DefSet {x : σ → K | aeval x f = 0} := by
  let C : Basic K σ := ⟨1, 1, fun _ => f⟩
  refine ⟨{C}, ?_⟩
  ext x; simp [mem_evalCode, C]

/-- .                                                                       -/
theorem DefSet.exists_ [Finite ι] [Finite σ] {s : Set (ι ⊕ σ → K)} (hs : DefSet s) :
    DefSet {u : ι → K | ∃ x : σ → K, Sum.elim u x ∈ s} := by
  obtain ⟨C,rfl⟩ := hs
  let φ := MvPolynomial.rename (R := K) (@Sum.inl ι σ)
  obtain ⟨D,hD⟩ := exists_code_image φ C
  refine ⟨D, hD.trans ?_⟩
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    use y ∘ Sum.inr
    have h : Sum.elim (onPoints φ y) (y ∘ Sum.inr) = y := by
      funext i; cases i <;> simp [onPoints, φ]
    simpa only [h] using hy
  · rintro ⟨x,hx⟩
    exact ⟨_,hx,by ext i; simp [φ, onPoints]⟩

theorem DefSet.forall_ [Finite ι] [Finite σ] {s : Set (ι ⊕ σ → K)} (hs : DefSet s) :
    DefSet {u : ι → K | ∀ x : σ → K, Sum.elim u x ∈ s} := by
  convert! hs.compl.exists_.compl using 1
  ext u; simp

/-- .                                                                              -/
def PolyDense (s : Set (σ → K)) : Prop :=
  ∀ f : MvPolynomial σ K, (∀ x ∈ s, aeval x f = 0) → f = 0

omit [IsAlgClosed K] in theorem polyDense_basic [Infinite K] (C : Basic K σ) :
    PolyDense (evalCode {C}) ↔ C.f ≠ 0 ∧ ∀ i, C.g i = 0 := by
  constructor
  · intro hd
    constructor
    · intro hz
      apply one_ne_zero (hd 1 ?_)
      intro x hx
      simp [mem_evalCode, hz] at hx
    · intro i
      apply hd _
      intro x hx
      obtain ⟨D, hD, hg, -⟩ := mem_evalCode.mp hx
      obtain rfl := Finset.mem_singleton.mp hD
      exact hg i
  · rintro ⟨hf, hg⟩ p hp
    apply (mul_eq_zero.mp _).resolve_right hf
    apply MvPolynomial.funext
    intro x
    by_cases hxf : aeval x C.f = 0
    · simpa [MvPolynomial.aeval_eq_eval₂Hom] using congrArg ((aeval x p) * ·) hxf
    · have hxp : aeval x p = 0 := hp x (mem_evalCode.mpr ⟨_, Finset.mem_singleton_self _, by simp [hg], hxf⟩)
      simpa using congrArg (· * aeval x C.f) hxp

omit [IsAlgClosed K] in theorem polyDense_code [Infinite K] (s : Code K σ) :
    PolyDense (evalCode s) ↔ ∃ C ∈ s, PolyDense (evalCode {C}) := by
  classical
  constructor
  · intro hp
    by_contra! H
    simp only [PolyDense, not_forall] at H
    choose p hpBad using H
    let f (C : s) : MvPolynomial σ K := p C.1 C.2
    have hg (C : s) : (∀ x ∈ evalCode {C.1}, aeval x (f C) = 0) ∧ f C ≠ 0 := by
      obtain ⟨a,b⟩ := hpBad C.1 C.2
      exact ⟨a,b⟩
    have hn : ∏ C : s, f C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun C _ => (hg C).2)
    apply hn <| hp _ ?_
    intro x hx
    obtain ⟨C, hC, hCg, hCf⟩ := mem_evalCode.mp hx
    have hxC : x ∈ evalCode {C} := mem_evalCode.mpr ⟨C, Finset.mem_singleton_self _, hCg, hCf⟩
    rw [map_prod, Finset.prod_eq_zero_iff]
    exact ⟨⟨C,hC⟩, Finset.mem_univ _, (hg ⟨C, hC⟩).1 _ hxC⟩
  · rintro ⟨C,hC,hd⟩ f hf
    apply hd _
    intro x hx
    obtain ⟨D,hD,hg,hn⟩ := mem_evalCode.mp hx
    obtain rfl := Finset.mem_singleton.mp hD
    exact hf _ (mem_evalCode.mpr ⟨D,hC,hg,hn⟩)

omit [IsAlgClosed K] in
theorem specialize_eq_zero_iff [Infinite K] (G : MvPolynomial (ι ⊕ σ) K) (u : ι → K) :
    specialize u G = 0 ↔ ∀ x : σ → K, aeval (Sum.elim u x) G = 0 := by
  have he (x : σ → K) : aeval (Sum.elim u x) G = aeval x (specialize u G) := by
    rw [← onPoints_specialize, aeval_onPoints]; rfl
  simp_rw [he]
  exact ⟨fun h x => by rw [h,map_zero], fun h => MvPolynomial.funext (fun x => by simpa using h x)⟩

omit [IsAlgClosed K] in
theorem polyDense_fiber_iff [Infinite K] (s : Code K (ι ⊕ σ)) (u : ι → K) :
    PolyDense ((Sum.elim u) ⁻¹' evalCode s) ↔ ∃ C ∈ s,
      (∃ x : σ → K, aeval (Sum.elim u x) C.f ≠ 0) ∧
      ∀ j (x : σ → K), aeval (Sum.elim u x) (C.g j) = 0 := by
  rw [← evalCode_specialize, polyDense_code]
  simp only [ConstructibleSetData.map, Finset.exists_mem_image, polyDense_basic]
  change (∃ C ∈ s, specialize u C.f ≠ 0 ∧ ∀ i, specialize u (C.g i) = 0) ↔ _
  simp only [ne_eq, specialize_eq_zero_iff, not_forall]

/-- .                                                                                  
                                                                                         -/
theorem defSet_polyDense_fiber [Finite ι] [Finite σ] (s : Code K (ι ⊕ σ)) :
    DefSet {u : ι → K | PolyDense ((Sum.elim u) ⁻¹' evalCode s)} := by
  let a (C : s) : Set (ι → K) := {u | ∃ x : σ → K, aeval (Sum.elim u x) C.1.f ≠ 0}
  let b (C : s) (j : Fin C.1.n) : Set (ι → K) := {u | ∀ x : σ → K, aeval (Sum.elim u x) (C.1.g j) = 0}
  have h : {u : ι → K | PolyDense ((Sum.elim u) ⁻¹' evalCode s)} =
      ⋃ C : s, (a C ∩ ⋂ j, b C j) := by
    ext u
    simp [polyDense_fiber_iff, a,b,Subtype.exists, and_left_comm]
  rw [h]
  apply defSet_iUnion_fin
  intro C
  exact (defSet_poly_zero C.1.f).compl.exists_.inter
    (defSet_iInter_fin (b C) fun j => (defSet_poly_zero (C.1.g j)).forall_)

/-- .                                                                                      -/
theorem defSet_polyDense_proj [Finite ι] [Finite σ] [Finite τ] (s : Code K (ι ⊕ σ))
    (coord : τ → σ) :
    DefSet {u : ι → K | PolyDense ((· ∘ coord) '' ((Sum.elim u) ⁻¹' evalCode s))} := by
  let incl : ι ⊕ τ → ι ⊕ σ := Sum.map id coord
  let φ := MvPolynomial.rename (R := K) incl
  obtain ⟨t, ht⟩ := exists_code_image φ s
  have hcomp (z) : onPoints φ z = z ∘ incl := by ext i; simp [φ, onPoints]
  have hfiber (u : ι → K) : (Sum.elim u) ⁻¹' evalCode t =
      (· ∘ coord) '' ((Sum.elim u) ⁻¹' evalCode s) := by
    ext v
    rw [Set.mem_preimage, ht]
    constructor
    · rintro ⟨w,hw,hv⟩
      have hi : Sum.elim u (w ∘ Sum.inr) = w := by
        funext j; cases j with
        | inl i => exact (congrFun hv (Sum.inl i)).symm.trans (congrFun (hcomp w) _)
        | inr j => rfl
      exact ⟨w ∘ Sum.inr, by simpa only [Set.mem_preimage, hi] using hw, funext fun i =>
        ((congrFun (hcomp w) (Sum.inr i)).symm.trans (congrFun hv _))⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,(hcomp _).trans <| funext fun i => by cases i <;> rfl⟩
  simpa only [← hfiber] using defSet_polyDense_fiber t

end
end AC
end Erdos1083
#print axioms Erdos1083.AC.uniform_elimination
