import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Polynomial interpolation, specialization, and finite-field graph lemmas for
excluding large powers of rooted graphs. -/

noncomputable section
namespace CleanPowerCertificates

section Elimination
open MvPolynomial Finset

/-- A polynomial parametrization with fewer parameters than outputs satisfies a
nontrivial formal polynomial identity (not just an identity of field-valued functions). -/
theorem dependence {K : Type} [Field K] {h l : ℕ} (hlt : h < l)
    (f : Fin l → MvPolynomial (Fin h) K) :
    ∃ P : MvPolynomial (Fin l) K, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent K f := algebraicIndependent_iff.mpr fun P hP => by
    by_contra hp; exact hn P hp hP
  have hc := hi.cardinalMk_le_trdeg
  have : l ≤ h := by simpa using hc
  omega

/-- The same symbolic certificate vanishes after substituting parameters in any extension. -/
theorem point_certificate {K : Type} [Field K] {h l : ℕ} (hlt : h < l)
    (f : Fin l → MvPolynomial (Fin h) K) :
    ∃ P : MvPolynomial (Fin l) K, P ≠ 0 ∧ ∀ {L : Type} [CommRing L] [Algebra K L]
      (x : Fin h → L), aeval (fun i => aeval x (f i)) P = 0 := by
  obtain ⟨P,hP,h⟩ := dependence hlt f
  refine ⟨P,hP,?_⟩
  intro L _ _ x
  rw [← aeval_bind₁ x f P, ← aeval_eq_bind₁, h, map_zero]

/-- Avoid a certificate hypersurface over any sufficiently large finite field extension. -/
theorem avoid {K L : Type*} [Field K] [Field L] [Fintype L] [Algebra K L]
    {σ : Type*} [Finite σ] (P : MvPolynomial σ K) (hP : P ≠ 0)
    (hq : P.totalDegree < Fintype.card L) : ∃ x : σ → L, aeval x P ≠ 0 := by
  classical
  by_contra! hall
  let f : K →+* L := algebraMap K L
  have hm : map f P ≠ 0 := fun h => hP (map_injective f f.injective (by simpa using h))
  apply hm
  apply eq_zero_of_eval_zero_at_prod_finset (map f P) (fun _ => Finset.univ)
  · intro i
    rw [Finset.card_univ, degreeOf_def, degrees_map_of_injective P f.injective, ← degreeOf_def]
    exact (degreeOf_le_totalDegree P i).trans_lt hq
  · intro x _
    simpa [eval_map, aeval_def, f] using hall x

/-- Nonvanishing versus a prescribed product of sets (needed after coefficient specialization). -/
theorem no_grid {K : Type*} [Field K] {σ : Type*} [Finite σ]
    {P : MvPolynomial σ K} (hP : P ≠ 0) (S : σ → Finset K)
    (hd : ∀ i, P.totalDegree < (S i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ S i) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hall
  exact hP <| eq_zero_of_eval_zero_at_prod_finset _ _
    (fun i => (degreeOf_le_totalDegree P i).trans_lt (hd i)) hall


/-- Evaluation on the two sets of variables agrees with coefficient specialization. -/
lemma split_eval {K L : Type*} [Field K] [Field L] [Algebra K L] {σ τ : Type*}
    (P : MvPolynomial (σ ⊕ τ) K) (z : σ → L) (c : τ → L) :
    eval z (map (aeval c : MvPolynomial τ K →ₐ[K] L).toRingHom (sumAlgEquiv K σ τ P)) =
      aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp_all

/-- For one choice of coefficients, no large grid vanishes identically. Both
bounds are independent of the finite extension. -/
theorem fiber_grid {K : Type*} [Field K] {σ τ : Type*} [Finite σ] [Finite τ]
    {P : MvPolynomial (σ ⊕ τ) K} (hn : P ≠ 0) :
    ∃ D : ℕ, ∀ {L : Type} [Field L] [Fintype L] [Algebra K L], D < Fintype.card L →
      ∃ c : τ → L, ∀ S : Finset L, D < S.card →
        ∃ z : σ → L, (∀ i, z i ∈ S) ∧ aeval (Sum.elim z c) P ≠ 0 := by
  classical
  let Q := sumAlgEquiv K σ τ P
  have hQ : Q ≠ 0 := (sumAlgEquiv K σ τ).injective.ne (by simpa using hn)
  obtain ⟨e,he⟩ := support_nonempty.mpr hQ
  have he' : coeff e Q ≠ 0 := mem_support_iff.mp he
  refine ⟨Q.totalDegree + (coeff e Q).totalDegree, ?_⟩
  intro L _ _ _ hL
  obtain ⟨c,hc⟩ := avoid (L := L) (coeff e Q) he' (by omega)
  let f := (aeval c : MvPolynomial τ K →ₐ[K] L).toRingHom
  have hQ' : map f Q ≠ 0 := fun h => hc (by simpa [f, coeff_map] using congrArg (coeff e) h)
  refine ⟨c,fun S hS => ?_⟩
  by_contra! h
  apply hQ' <| eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S) (fun i => ?_) (fun z hz => ?_)
  · have hd : (map f Q).degreeOf i ≤ Q.degreeOf i := Multiset.count_le_of_le _ degrees_map_le
    exact hd.trans_lt <| (degreeOf_le_totalDegree Q i).trans_lt (by omega)
  · simpa only [f,Q,split_eval] using h z hz


/-- No finite union of lower-dimensional polynomial parametrizations can cover
all off-diagonal tuples in any large grid in this chosen parameter fiber. This
is the obstruction used for clean powers. -/
theorem finite_chart_obstruction {K J Z C : Type} [Field K] [Fintype J] [Fintype Z] [Fintype C]
    (I : J → Type) [∀ j, Fintype (I j)]
    (hdim : ∀ j, Fintype.card (I j) < Fintype.card (Z ⊕ C))
    (f : ∀ j, Z ⊕ C → MvPolynomial (I j) K) :
    ∃ D : ℕ, ∀ {L : Type} [Field L] [Fintype L] [Algebra K L], D < Fintype.card L →
      ∃ c : C → L, ∀ S : Finset L, D < S.card →
        ∃ z : Z → L, (∀ i, z i ∈ S) ∧ Function.Injective z ∧
          ∀ j (x : I j → L), (fun i => aeval x (f j i)) ≠ Sum.elim z c := by
  classical
  have hr (j : J) : ∃ p : MvPolynomial (Z ⊕ C) K, p ≠ 0 ∧ aeval (f j) p = 0 := by
    by_contra! hn
    have hi : AlgebraicIndependent K (f j) := algebraicIndependent_iff.mpr fun p hp => by
      by_contra h; exact hn p h hp
    have hc := hi.cardinalMk_le_trdeg
    have hc' : Fintype.card (Z ⊕ C) ≤ Fintype.card (I j) := by simpa [Cardinal.mk_fintype, ← Nat.cast_add] using hc
    exact (hdim j).not_ge hc'
  choose p hn hz using hr
  let V : MvPolynomial (Z ⊕ C) K := ∏ i : Z, ∏ j ∈ univ.erase i, (X (Sum.inl i) - X (Sum.inl j))
  have hV : V ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr <| X_injective.ne <| Sum.inl_injective.ne (mem_erase.mp hj).1.symm
  obtain ⟨D,hD⟩ := fiber_grid <| mul_ne_zero hV (show (∏ j : J, p j) ≠ 0 from prod_ne_zero_iff.mpr fun j _ => hn j)
  refine ⟨D, ?_⟩
  intro L _ _ _ hL
  obtain ⟨c,hc⟩ := hD hL
  refine ⟨c, ?_⟩; intro S hS
  obtain ⟨z, hmem, hgood⟩ := hc S hS
  have hgood' : aeval (Sum.elim z c) V ≠ 0 ∧ ∀ j, aeval (Sum.elim z c) (p j) ≠ 0 := by
    simpa [map_prod, prod_ne_zero_iff] using hgood
  refine ⟨z,hmem,?_,?_⟩
  · have h := hgood'.1
    simp only [V, map_prod, prod_ne_zero_iff, mem_univ, true_implies, map_sub, aeval_X,
      Sum.elim_inl, sub_ne_zero, mem_erase, and_true] at h
    intro i j heq
    by_contra hne
    exact h i j (Ne.symm hne) heq
  · intro j x heq
    apply hgood'.2 j
    rw [← heq, ← aeval_bind₁ x (f j) (p j), ← aeval_eq_bind₁, hz, map_zero]

end Elimination

section Separation
open Polynomial Finset
variable {I K : Type*} [Fintype I] [Field K]

/-- A fixed set of sufficiently many scalars tests the injectivity of any small
list of distinct, bounded-degree polynomials, even when their coefficients live
in an extension of the field used to choose those test scalars. -/
theorem separating_node (g : I → Polynomial K) (hg : Function.Injective g)
    (S : Finset K) {d : ℕ} (hd : ∀ i, (g i).natDegree ≤ d)
    (hS : (Fintype.card I)^2 * d < S.card) :
    ∃ l ∈ S, Function.Injective (fun i => (g i).eval l) := by
  classical
  let J := (univ : Finset (I × I)).filter (fun z => z.1 ≠ z.2)
  let diff (z : I × I) := g z.1 - g z.2
  let p := ∏ z ∈ J, diff z
  have hn : p ≠ 0 := prod_ne_zero_iff.mpr <| fun z hz => sub_ne_zero.mpr (hg.ne (mem_filter.mp hz).2)
  have hdif (z : I × I) : (diff z).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le (hd _) (hd _))
  have hp : p.natDegree < S.card := calc
    _ ≤ ∑ z ∈ J, (diff z).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ J, d := sum_le_sum fun z _ => hdif z
    _ = J.card * d := by simp
    _ ≤ (Fintype.card I)^2 * d := Nat.mul_le_mul_right _ (by simpa [sq] using J.card_le_univ)
    _ < _ := hS
  obtain ⟨l, hl, hnz⟩ : ∃ l ∈ S, p.eval l ≠ 0 := by
    by_contra! h
    exact hn <| eq_zero_of_degree_lt_of_eval_finset_eq_zero S ((degree_le_natDegree).trans_lt (by exact_mod_cast hp)) h
  refine ⟨l,hl,fun i j h => ?_⟩
  by_contra hne
  have hz : (i,j) ∈ J := mem_filter.mpr ⟨mem_univ _,hne⟩
  have heval : ∏ z ∈ J, (diff z).eval l ≠ 0 := by simpa only [p,eval_prod] using hnz
  exact prod_ne_zero_iff.mp heval (i,j) hz (by simp [diff, h])

end Separation

section Interpolation
open Polynomial Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]

def den (v : I → A) (i : I) : A := ∏ j ∈ univ.erase i, (v i - v j)

/-- No division: this can be formed over a multivariate polynomial parameter ring. -/
def chartInterpolant (v r : I → A) (w : A) : Polynomial A :=
  ∑ i, C (w * (∏ j ∈ univ.erase i, den v j) * r i) * ∏ j ∈ univ.erase i, (X - C (v j))

lemma chartInterpolant_map {B : Type*} [CommRing B] (φ : A →+* B) (v r : I → A) (w : A) :
    (chartInterpolant v r w).map φ = chartInterpolant (φ ∘ v) (φ ∘ r) (φ w) := by
  simp [chartInterpolant, den, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul]

variable {K : Type*} [Field K]
lemma den_prod_ne_zero {v : I → K} (hv : Function.Injective v) : ∏ i, den v i ≠ 0 := by
  apply prod_ne_zero_iff.mpr; intro i _; unfold den; apply prod_ne_zero_iff.mpr; intro j hj
  exact sub_ne_zero.mpr (hv.ne <| Ne.symm (mem_erase.mp hj).1)

theorem chartInterpolant_eq (v r : I → K) (w : K) (hw : w * (∏ i, den v i) = 1) :
    chartInterpolant v r w = Lagrange.interpolate univ v r := by
  classical
  rw [chartInterpolant, Lagrange.interpolate_apply]
  apply sum_congr rfl; intro i hi
  have h : w * (∏ j ∈ univ.erase i, den v j) * den v i = 1 := by
    rw [mul_assoc, prod_erase_mul _ _ hi, hw]
  have eq : w * (∏ j ∈ univ.erase i, den v j) = (den v i)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [eq, Lagrange.basis]
  simp only [Lagrange.basisDivisor, prod_mul_distrib, ← map_prod, ← prod_inv_distrib,
    den, map_mul]
  ring

/-- A degree-bounded block is recovered by a division-free chart, using one extra parameter. -/
theorem block_recovery (v r : I → K) (hv : Function.Injective v) (f : Polynomial K)
    (hd : f.degree < Fintype.card I) (hf : ∀ i, f.eval (v i) = r i) :
    f = chartInterpolant v r (∏ i, den v i)⁻¹ := by
  rw [chartInterpolant_eq _ _ _ (inv_mul_cancel₀ (den_prod_ne_zero hv))]
  apply Lagrange.eq_interpolate_of_eval_eq _ hv.injOn (by simpa using hd) (fun i _ => hf i)

end Interpolation

section Host
open SimpleGraph Finset
variable {L W B : Type*} (f : L → W → B)

def funEdge (t : L × W) : Sym2 (L ⊕ W × B) := s(.inl t.1, .inr (t.2, f t.1 t.2))

theorem funEdge_injective : Function.Injective (funEdge f) := by
  rintro ⟨l,w⟩ ⟨l',w'⟩ he
  simp_all [funEdge]

def functionGraph := fromEdgeSet (Set.range (funEdge f))

theorem functionGraph_adj (l : L) (w : W) (b : B) : (functionGraph f).Adj (.inl l) (.inr (w,b)) ↔ b = f l w := by
  simp [functionGraph,fromEdgeSet_adj,Set.mem_range,funEdge, eq_comm]

open scoped Classical in
theorem functionGraph_card [Fintype L] [Fintype W] [Fintype B] :
    (functionGraph f).edgeFinset.card = Fintype.card L * Fintype.card W := by
  classical
  let e : L × W ↪ Sym2 (L ⊕ W × B) := ⟨_, funEdge_injective f⟩
  have h : (functionGraph f).edgeFinset = univ.map e := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, Finset.coe_map, Finset.coe_univ, Set.image_univ]
    ext y
    simp only [functionGraph,edgeSet_fromEdgeSet, Set.mem_sdiff,Set.mem_range,
      e,Function.Embedding.coeFn_mk]
    constructor
    · exact And.left
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x,rfl⟩, by simp [funEdge]⟩
  rw [h, card_map, card_univ, Fintype.card_prod]

end Host

section Projection
open Finset
/-- A large set of different vectors has a large one-coordinate projection. -/
theorem many_values {I K : Type*} [Fintype I] [DecidableEq K] {b D : ℕ}
    (v : I → Fin b → K) (hv : Function.Injective v) (h : D ^ b < Fintype.card I) :
    ∃ j : Fin b, D < (univ.image (fun i => v i j)).card := by
  classical
  by_contra! hall
  let S (j : Fin b) := univ.image (fun i => v i j)
  let f (i : I) (j : Fin b) : S j := ⟨v i j, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    exact hv <| funext fun j => congrArg Subtype.val (congrFun hpq j)
  apply h.not_ge
  calc Fintype.card I ≤ Fintype.card ((j : Fin b) → S j) := Fintype.card_le_of_injective _ hf
    _ = ∏ j : Fin b, (S j).card := by simp
    _ ≤ ∏ _ : Fin b, D := Finset.prod_le_prod' fun j _ => hall j
    _ = _ := by simp

end Projection

end CleanPowerCertificates
