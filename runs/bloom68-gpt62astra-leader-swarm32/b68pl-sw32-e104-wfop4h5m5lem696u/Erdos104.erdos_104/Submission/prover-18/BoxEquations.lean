import Submission.GateJacobian
import Submission.FiberReduction

/-! # From a sparse generic component to a square local fiber system

Coordinate transcendence bases can be chosen from the original labeled coordinates, even
when the labels include repeats. Freezing this single basis over its field of fractions,
we keep independent rows of the old sparse system. Only a bounded number of dense rows
is needed, so the sum of *all* side lengths of the separator exponent box is linear in the
number of seeds. In particular no term in this estimate contains the size of the original
catalogue of constraints.
-/

namespace Erdos104.BoxEquations
open MvPolynomial Finset

variable {s a b k K E : Type*} [Field k] [Field K] [Algebra k K]

/-- Coordinate basis, with labels in the original index type, not merely a subset of values. -/
theorem coordinate_basis (x : s → K) (hg : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ B : Set s, IsTranscendenceBasis k (fun i : B ↦ x i) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hg, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨T,hT,ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  choose f hf using fun i : T ↦ hT i.2
  let e := Equiv.ofInjective f (show Function.Injective f from fun i j h ↦
    Subtype.ext ((hf i).symm.trans ((congrArg x h).trans (hf j))))
  refine ⟨Set.range f, (isTranscendenceBasis_equiv' e.symm ?_).mpr ht⟩
  funext i
  change (e.symm i : K) = x i
  rw [← hf, show f (e.symm i) = (i:s) from congrArg Subtype.val (e.apply_symm_apply i)]

def base (k : Type*) [Field k] [Algebra k K] (y : b → K) := IntermediateField.adjoin k (Set.range y)

/-- The un-frozen coordinates generate as an algebra over the frozen coefficient field;
algebra generation, not only field generation, is used by the tensor separator. -/
theorem algebra_generates (y : a → K) (c : b → K) (hc : IsTranscendenceBasis k c)
    (hg : IntermediateField.adjoin k (Set.range (Sum.elim y c)) = ⊤) :
    Algebra.adjoin (base k c) (Set.range y) = ⊤ := by
  have : Algebra.IsAlgebraic (base k c) K := hc.isAlgebraic_field
  rw [← IntermediateField.adjoin_toSubalgebra]
  suffices h : IntermediateField.adjoin (base k c) (Set.range y) = ⊤ by simp [h]
  apply (IntermediateField.restrictScalars_eq_top_iff (K := k)).mp
  rw [IntermediateField.restrictScalars_adjoin]
  apply top_unique
  rw [← hg]
  apply IntermediateField.adjoin.mono
  rw [Set.Sum.elim_range]
  exact Set.union_subset (Set.subset_union_right ..)
    ((IntermediateField.subset_adjoin k _).trans (Set.subset_union_left ..))

/-- Sum of coordinate degrees; constant in the number of ambient variables for bounded
arity, bounded-degree equations, unlike the trivial dimension-times-degree estimate. -/
noncomputable def budget {R : Type*} [CommSemiring R] [Fintype s] (p : MvPolynomial s R) : ℕ :=
  ∑ j, degreeOf j p

section Relabel
variable {R : Type*} [CommRing R]

private theorem eval_ren (φ : R →+* K) (e : a ≃ s) (x : s → K) (P : MvPolynomial s R) :
    eval₂ φ (x ∘ e) (rename e.symm P) = eval₂ φ x P := by
  simp only [eval₂_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

private theorem deriv_ren (φ : R →+* K) (e : a ≃ s) (x : s → K) (P : MvPolynomial s R) (j : a) :
    eval₂ φ (x ∘ e) (pderiv j (rename e.symm P)) = eval₂ φ x (pderiv (e j) P) := by
  have h := pderiv_rename e.symm.injective (e j) P
  rw [e.symm_apply_apply] at h
  rw [h, eval_ren]

theorem jac_rank_rename [Fintype s] [Fintype a] (φ : R →+* K) (e : a ≃ s) (x : s → K)
    (P : E → MvPolynomial s R) :
    (GateJacobian.derivMatrix φ (x ∘ e) (rename e.symm ∘ P)).rank =
      (GateJacobian.derivMatrix φ x P).rank := by
  have h : GateJacobian.derivMatrix φ (x ∘ e) (rename e.symm ∘ P) =
      (GateJacobian.derivMatrix φ x P).submatrix (Equiv.refl E) e := by
    ext i j
    exact deriv_ren ..
  rw [h, Matrix.rank_submatrix]

theorem budget_rename [Fintype s] [Fintype a] (e : a ≃ s) (p : MvPolynomial s R) :
    budget (rename e.symm p) = budget p := by
  apply Fintype.sum_equiv e
  intro j
  have h := degreeOf_rename_of_injective (p := p) e.symm.injective (e j)
  rwa [e.symm_apply_apply] at h

/-- Reparameterize both the minimal-prime condition and the zero by an arbitrary
surjective homomorphism compatible with evaluation. -/
private theorem min_surj {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (hf : Function.Surjective f) (g : C →+* K) (I : Ideal A)
    (h : I.IsMinimalPrime (RingHom.ker (g.comp f))) :
    (I.map f).IsMinimalPrime (RingHom.ker g) := by
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.mpr h.le⟩, ?_⟩
  intro q hq hqp
  have := hq.1
  have hh : RingHom.ker (g.comp f) ≤ q.comap f := h.2
    ⟨Ideal.IsPrime.comap f, Ideal.map_le_iff_le_comap.mp hq.2⟩ (Ideal.comap_mono hqp)
  intro z hz
  obtain ⟨p,rfl⟩ := hf z
  exact hh hz

theorem minimal_rename (φ : R →+* K) (e : a ≃ s) (x : s → K) (P : E → MvPolynomial s R)
    (hm : (Ideal.span (Set.range P)).IsMinimalPrime (RingHom.ker (eval₂Hom φ x))) :
    (Ideal.span (Set.range (rename e.symm ∘ P))).IsMinimalPrime
      (RingHom.ker (eval₂Hom φ (x ∘ e))) := by
  let f := (renameEquiv R e.symm).toRingEquiv.toRingHom
  have he : (eval₂Hom φ (x ∘ e)).comp f = eval₂Hom φ x := by
    apply RingHom.ext; intro p
    exact eval_ren ..
  have hh := min_surj f (renameEquiv R e.symm).surjective (eval₂Hom φ (x ∘ e)) _ (he ▸ hm)
  change (Ideal.span (Set.range P)).map f |>.IsMinimalPrime _ at hh
  rwa [Ideal.map_span, ← Set.range_comp] at hh

/-- Permutation sending the first block to a prescribed injective list. -/
noncomputable def extend (f : a → s) (hf : Function.Injective f) : a ⊕ ↥((Set.range f)ᶜ : Set s) ≃ s := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

@[simp] theorem extend_inl (f : a → s) (hf : Function.Injective f) (j : a) :
    extend f hf (.inl j) = f j := rfl

end Relabel

/-- The specialized equations, not their radical, isolate the point after coefficient
extension. The residue may be nonreduced and other components may have any dimension. -/
def Isolated (x : s → K) (q : E → MvPolynomial s k) : Prop :=
  (Ideal.span (Set.range (MvPolynomial.map (algebraMap k K) ∘ q))).IsMinimalPrime
    (RingHom.ker (eval x))

theorem Isolated.zero {x : s → K} {q : E → MvPolynomial s k} (h : Isolated x q) (i : E) :
    aeval x (q i) = 0 := by
  have hh := h.le (Ideal.subset_span (Set.mem_range_self (f := MvPolynomial.map (algebraMap k K) ∘ q) i))
  exact (eval₂_eq_eval_map ..).trans hh

theorem Isolated.ren {x : s → K} {q : E → MvPolynomial s k} (h : Isolated x q) (e : a ≃ s) :
    Isolated (x ∘ e) (rename e.symm ∘ q) := by
  have H := minimal_rename (RingHom.id K) e x (MvPolynomial.map (algebraMap k K) ∘ q) h
  simpa only [Isolated, eval, Function.comp_def, map_rename] using H

theorem Isolated.reps {x : s → K} {q : E → MvPolynomial s k} (h : Isolated x q) (g : b ≃ E) :
    Isolated x (q ∘ g) := by
  simpa only [Isolated, ← Function.comp_assoc, EquivLike.range_comp] using h

variable [Fintype s] [Fintype E]

/-- Choose a square family over the original coefficient field, with a single Jacobian
minor supplying its sparse rows. This version does *not* require that the ambient labels
are already partitioned into pivot and supplementary columns. -/
theorem square_rows [Infinite k] (x : s → K) (q : E → MvPolynomial s k)
    (h : Isolated x q) (B M : ℕ) (hr : Fintype.card s ≤
      (GateJacobian.derivMatrix (algebraMap k K) x q).rank + B) (hq : ∀ e, budget (q e) ≤ M) :
    ∃ p : s → MvPolynomial s k, Isolated x p ∧ ∑ i, budget (p i) ≤ Fintype.card s * ((B+1)*M) := by
  classical
  let H := GateJacobian.derivMatrix (algebraMap k K) x q
  obtain ⟨row,col,_hr,hc,hd⟩ := GateJacobian.rank_minor H
  let u := Fin H.rank
  let v := ↥((Set.range col)ᶜ : Set s)
  let d : u ⊕ v ≃ s := extend col hc
  let y := x ∘ d
  let Q := rename d.symm ∘ q
  have hi : Isolated y Q := h.ren d
  let P := Q ∘ row
  have hdet : (FiberReduction.pivot P y).det ≠ 0 := by
    have hm : FiberReduction.pivot P y = H.submatrix row col := by
      ext i j
      exact deriv_ren (algebraMap k K) d x (q (row i)) (.inl j)
    rwa [hm]
  obtain ⟨w,hw⟩ := FiberReduction.partial_system P Q y (fun i ↦ hi.zero (row i)) hdet hi
  let S := Sum.elim P (fun j ↦ ∑ e, C (w j e) * Q e)
  have hS : Isolated y S := hw
  let p := rename d ∘ S ∘ d.symm
  have hp : Isolated x p := by
    have hh := (hS.ren d.symm).reps d.symm
    simpa only [p,y,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,Equiv.symm_symm] using hh
  refine ⟨p,hp,?_⟩
  have nc := Fintype.card_congr d
  rw [Fintype.card_sum] at nc
  have nu : Fintype.card u = H.rank := Fintype.card_fin _
  change Fintype.card s ≤ H.rank + B at hr
  have nv : Fintype.card v ≤ B := by omega
  have nq (i) : budget (Q i) ≤ M := (budget_rename d _).le.trans (hq i)
  have nl (i) (l : u ⊕ v) : degreeOf l (Q i) ≤ M :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (degreeOf j (Q i))) (mem_univ l)).trans (nq i)
  have nb (j : v) : budget (S (.inr j)) ≤ Fintype.card s * M := calc
    _ ≤ ∑ _ : u ⊕ v, M := Finset.sum_le_sum fun l _ ↦
      (FiberReduction.supplementary_degree Q (w j) l).trans (Finset.sup_le fun i _ ↦ nl i l)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_sum, nc, nsmul_eq_mul, Nat.cast_id]
  have hsum : ∑ i, budget (p i) = ∑ j, budget (S j) := by
    apply Fintype.sum_equiv d.symm
    intro i
    exact budget_rename d.symm _
  rw [hsum, Fintype.sum_sum_type]
  have h1 : ∑ i : u, budget (S (.inl i)) ≤ Fintype.card u * M := calc
    _ ≤ ∑ _ : u, M := Finset.sum_le_sum fun i _ ↦ nq (row i)
    _ = _ := by simp
  have h2 : ∑ j : v, budget (S (.inr j)) ≤ Fintype.card v * (Fintype.card s * M) := calc
    _ ≤ ∑ _ : v, Fintype.card s * M := Finset.sum_le_sum fun j _ ↦ nb j
    _ = _ := by simp
  calc
    _ ≤ Fintype.card u * M + Fintype.card v * (Fintype.card s * M) := add_le_add h1 h2
    _ ≤ Fintype.card s * M + B * (Fintype.card s * M) := by gcongr; omega
    _ = _ := by ring

/-- Polynomial in the local increment variables, over the residue field. This is the
same explicit evaluation as `ArtinBasis.atRoot`. -/
noncomputable def atRoot (x : s → K) (p : MvPolynomial s k) : MvPolynomial s K :=
  eval₂ ((C : K →+* MvPolynomial s K).comp (algebraMap k K)) (fun j ↦ C (x j) + X j) p

omit [Fintype E] in
/-- Translate the local certificates to the precise augmentation-ideal form of the
socle determinant, without assuming a simple root. -/
theorem Isolated.powers {x : s → K} {q : E → MvPolynomial s k} (h : Isolated x q) (i : s) :
    ∃ (g : MvPolynomial s K) (n : ℕ), constantCoeff g ≠ 0 ∧
      g * X i ^ (n+1) ∈ Ideal.span (Set.range (fun j ↦ atRoot x (q j))) := by
  classical
  obtain ⟨N,hN,hh⟩ := FiberIsolation.uniform_local_power _ _ h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨d,hd,hg⟩ := hh i
  let T := eval₂Hom (C : K →+* MvPolynomial s K) (fun j ↦ C (x j) + X j)
  have ht : constantCoeff.comp T = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [T]
    · intro j; simp [T]
  refine ⟨T d,n,?_,?_⟩
  · exact fun h0 ↦ hd ((RingHom.congr_fun ht d).symm.trans h0)
  have hmem := Ideal.mem_map_of_mem T hg
  have hx : T (X i - C (x i)) = X i := by simp [T]
  have hq (j) : T ((MvPolynomial.map (algebraMap k K)) (q j)) = atRoot x (q j) := eval₂_map ..
  simpa only [map_mul, map_pow, hx, Ideal.map_span, ← Set.range_comp, Function.comp_def, hq] using hmem

/-- The information consumed by the multivariate socle determinant. -/
def Prepared {F : Type*} [Field F] [Algebra F K] (x : s → K) (T : ℕ) : Prop :=
  Algebra.adjoin F (Set.range x) = ⊤ ∧ ∃ p : s → MvPolynomial s F,
    (∀ j, aeval x (p j) = 0) ∧
    (∀ i, ∃ (g : MvPolynomial s K) (n : ℕ), constantCoeff g ≠ 0 ∧
      g * X i ^ (n+1) ∈ Ideal.span (Set.range (fun j ↦ atRoot x (p j)))) ∧
    (∑ l, ∑ i, degreeOf l (p i)) ≤ T

/-- Specialize the sparse equations at any already-exposed coordinate transcendence
basis, and assemble their full-rank subfamily with boundedly many supplementary rows. -/
theorem prepare_split [Infinite k] [Fintype b] (y : s → K) (c : b → K)
    (hc : IsTranscendenceBasis k c) (hg : IntermediateField.adjoin k (Set.range (Sum.elim y c)) = ⊤)
    (P : E → MvPolynomial (s ⊕ b) k)
    (hm : (Ideal.span (Set.range P)).IsMinimalPrime (RingHom.ker (aeval (Sum.elim y c))))
    (B M : ℕ) (hr : Fintype.card (s ⊕ b) ≤ (GateJacobian.derivMatrix (algebraMap k K)
      (Sum.elim y c) P).rank + B) (hP : ∀ e, budget (P e) ≤ M) :
    Prepared (F := base k c) y (Fintype.card s * ((B+1)*M)) := by
  classical
  let F := base k c
  let cF : b → F := fun j ↦ ⟨c j, IntermediateField.subset_adjoin k _ (Set.mem_range_self j)⟩
  let f := FiberIsolation.sectionMap (k := k) (s := s) (RingHom.id F) cF
  let Q := f ∘ P
  let g := FiberIsolation.sectionMap (k := k) (s := s) (RingHom.id K) c
  have hF : (MvPolynomial.map (σ := s) (algebraMap F K)).comp f = g :=
    FiberIsolation.sectionMap_descend _ _ _ _ (fun j ↦ rfl) (by ext j; rfl)
  have hQ (j) : (MvPolynomial.map (algebraMap F K)) (Q j) = g (P j) := RingHom.congr_fun hF _
  have hmin : Isolated y Q := by
    have hi := FiberIsolation.minimalPrime_of_basis (RingHom.id K) c hc y _ hm
    change (Ideal.span (Set.range P)).map g |>.IsMinimalPrime (RingHom.ker (eval y)) at hi
    simpa only [Isolated, Ideal.map_span, ← Set.range_comp, Function.comp_def, hQ] using hi
  let H := GateJacobian.derivMatrix (algebraMap k K) (Sum.elim y c) P
  have hJ : GateJacobian.derivMatrix (algebraMap F K) y Q = H.submatrix id Sum.inl := by
    ext i j
    change eval₂ (algebraMap F K) y (pderiv j (Q i)) = _
    rw [eval₂_eq_eval_map, ← pderiv_map, hQ]
    exact GateJacobian.fiber_derivative (RingHom.id K) y c (P i) j
  have hB : Fintype.card s ≤ (GateJacobian.derivMatrix (algebraMap F K) y Q).rank + B := by
    rw [hJ]; exact GateJacobian.restrict_columns H B hr
  have hsize (i : E) : budget (Q i) ≤ M := by
    refine (Finset.sum_le_sum (fun j _ ↦ FiberIsolation.sectionMap_degree (RingHom.id F) cF j (P i))).trans ?_
    have hS := hP i
    rw [budget, Fintype.sum_sum_type] at hS
    omega
  have : Infinite F := Infinite.of_injective _ (algebraMap k F).injective
  obtain ⟨p,hp,hdeg⟩ := square_rows y Q hmin B M hB hsize
  exact ⟨algebra_generates y c hc hg,p,hp.zero,hp.powers,by rwa [Finset.sum_comm]⟩

/-- Full coordinate choice and sparse local-power preparation for the Artin basis.
No chosen transcendence basis, minor, supplementary rows, local generators or
pre-specified partition of seed labels are required as inputs. -/
theorem prepare [Infinite k] [DecidableEq s] (x : s → K)
    (hg : IntermediateField.adjoin k (Set.range x) = ⊤) (P : E → MvPolynomial s k)
    (hm : (Ideal.span (Set.range P)).IsMinimalPrime (RingHom.ker (aeval x))) (B M : ℕ)
    (hr : Fintype.card s ≤ (GateJacobian.derivMatrix (algebraMap k K) x P).rank + B)
    (hP : ∀ e, budget (P e) ≤ M) :
    ∃ J : Finset s, IsTranscendenceBasis k (fun j : J ↦ x j) ∧
      Prepared (F := base k (fun j : J ↦ x j)) (fun i : {i // i ∉ J} ↦ x i)
        (Fintype.card s * ((B+1)*M)) := by
  classical
  obtain ⟨T,hT⟩ := coordinate_basis x hg
  let J := T.toFinite.toFinset
  have hJ : IsTranscendenceBasis k (fun j : J ↦ x j) := by
    change IsTranscendenceBasis k (fun j : (J : Set s) ↦ x j)
    rw [show (J : Set s) = T from Set.Finite.coe_toFinset ..]; exact hT
  refine ⟨J,hJ,?_⟩
  let a := {i // i ∉ J}
  let b := ↥J
  let e : a ⊕ b ≃ s := (Equiv.sumComm ..).trans (Equiv.sumCompl (· ∈ J))
  let y : a → K := fun i ↦ x i
  let c : b → K := fun i ↦ x i
  have he : Sum.elim y c = x ∘ e := funext fun i ↦ by cases i <;> rfl
  let Q := rename e.symm ∘ P
  have hh : (Ideal.span (Set.range Q)).IsMinimalPrime (RingHom.ker (aeval (Sum.elim y c))) := by
    rw [he]; exact minimal_rename (algebraMap k K) e x P hm
  have hd (i) : budget (Q i) ≤ M := (budget_rename e _).le.trans (hP i)
  have hrr : Fintype.card (a ⊕ b) ≤ (GateJacobian.derivMatrix (algebraMap k K) (Sum.elim y c) Q).rank + B := by
    rw [he, Fintype.card_congr e, jac_rank_rename]; exact hr
  have h := prepare_split y c hJ (by rw [he,EquivLike.range_comp]; exact hg) Q hh B M hrr hd
  obtain ⟨hgen,p,hz,hi,hb⟩ := h
  refine ⟨hgen,p,hz,hi, hb.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le (fun i ↦ i ∉ J))

section Templates
variable {R t : Type*} [CommRing R] [Fintype t]

/-- A fixed polynomial template has a fixed budget after substituting any set of labels,
including if the labeling identifies several of the input slots. -/
theorem budget_template (p : MvPolynomial t R) (l : t → s) :
    budget (rename l p) ≤ Fintype.card t * p.totalDegree := by
  classical
  let q := rename l p
  have h0 (j : s) (h : j ∉ q.vars) : degreeOf j q = 0 :=
    not_ne_iff.mp (fun hh ↦ h (mem_vars_iff_degreeOf_ne_zero.mpr hh))
  have hb := Finset.sum_subset (Finset.subset_univ q.vars) (f := (fun j ↦ degreeOf j q))
    (fun j _ hj ↦ h0 j hj)
  change (∑ j, degreeOf j q) ≤ _
  rw [← hb]
  have hn : q.vars.card ≤ Fintype.card t := (Finset.card_le_card (vars_rename l p)).trans
    (Finset.card_image_le.trans (Finset.card_le_univ _))
  have hdeg : ∑ i ∈ q.vars, degreeOf i q ≤ ∑ _ ∈ q.vars, p.totalDegree :=
    sum_le_sum fun i _ ↦ (degreeOf_le_totalDegree q i).trans (totalDegree_rename_le l p)
  exact hdeg.trans (by simpa using Nat.mul_le_mul_right p.totalDegree hn)

/-- Pullback of a bounded-arity sparse score under bounded-arity rational seed recipes
has budget bounded by the product of the two uniform budgets. -/
theorem budget_clear (N D : t → MvPolynomial s R) (p : MvPolynomial t R)
    (C : ℕ) (h : ∀ i, budget (N i) + budget (D i) ≤ C) :
    budget (GateJacobian.clearNum N D p) ≤ budget p * C ∧
      budget (GateJacobian.clearDen D p) ≤ budget p * C := by
  classical
  let H (i : t) (j : s) := max (degreeOf j (N i)) (degreeOf j (D i))
  have hs (i) : ∑ j, H i j ≤ C := calc
    _ ≤ ∑ j, (degreeOf j (N i) + degreeOf j (D i)) :=
      sum_le_sum fun j _ ↦ max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
    _ ≤ _ := by rw [sum_add_distrib]; exact h i
  have hh : (∑ j, ∑ i, degreeOf i p * H i j) ≤ budget p * C := by
    rw [sum_comm, budget, sum_mul]
    exact sum_le_sum fun i _ ↦ by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (hs i)
  exact ⟨(sum_le_sum fun j _ ↦ (GateJacobian.clear_degrees N D p j).1).trans hh,
    (sum_le_sum fun j _ ↦ (GateJacobian.clear_degrees N D p j).2).trans hh⟩

end Templates
end Erdos104.BoxEquations
