import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Independent tools for the lower-bound argument; no assumption about the Erdős problem. -/
namespace Erdos571FiniteCharts
open MvPolynomial Finset
open Function (Injective)
open scoped Matrix
noncomputable section

/-- Every polynomial chart with fewer inputs than outputs satisfies a nonzero relation. -/
theorem chart_relation {k A I : Type} [Field k] [Fintype A] [Fintype I]
    (f : A → MvPolynomial I k) (hc : Fintype.card I < Fintype.card A) :
    ∃ Q : MvPolynomial A k, Q ≠ 0 ∧ aeval f Q = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.2 (fun p hp ↦ by
    by_contra hp'
    exact h p hp' hp)
  have hle := hi.cardinalMk_le_trdeg
  have : Fintype.card A ≤ Fintype.card I := by simpa [Cardinal.mk_fintype] using hle
  exact hc.not_ge this

/-- A finite union uses the product of the chart relations, not a single generic pivot. -/
theorem finite_chart_relation {k A J : Type} [Field k] [Fintype A] [Fintype J]
    (I : J → Type) [∀ j, Fintype (I j)] (f : ∀ j, A → MvPolynomial (I j) k)
    (hc : ∀ j, Fintype.card (I j) < Fintype.card A) :
    ∃ Q : MvPolynomial A k, Q ≠ 0 ∧ ∀ j, aeval (f j) Q = 0 := by
  classical
  choose q hq hz using fun j ↦ chart_relation (f j) (hc j)
  exact ⟨∏ j, q j, prod_ne_zero_iff.mpr (fun j _ ↦ hq j), fun j ↦ by
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) (hz j)⟩

/-- Base change cannot increase the total degree, even for a noninjective coefficient map. -/
theorem totalDegree_map_le {k K I : Type*} [CommSemiring k] [CommSemiring K]
    (φ : k →+* K) (P : MvPolynomial I k) : (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset φ P)

/-- A fixed nonzero base polynomial has a nonvanishing evaluation in every sufficiently
large finite extension. -/
theorem exists_nonzero_aeval {k K I : Type} [Field k] [Field K] [Fintype K] [Algebra k K]
    [Finite I] {P : MvPolynomial I k} (hP : P ≠ 0) (hK : P.totalDegree < Fintype.card K) :
    ∃ x : I → K, aeval x P ≠ 0 := by
  classical
  by_contra! hz
  have hm : MvPolynomial.map (algebraMap k K) P = 0 :=
    eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ univ) (fun i ↦ by
      simpa using ((degreeOf_le_totalDegree _ i).trans (totalDegree_map_le _ _)).trans_lt hK)
      (fun x _ ↦ by
        rw [← eval₂_eq_eval_map]
        exact hz x)
  exact hP ((MvPolynomial.map_injective _ (algebraMap k K).injective).eq_iff.mp (by simpa using hm))

/-- The diagonal correction vanishes on all repeated tuples and is still a nonzero polynomial. -/
def diagonal {k : Type*} [CommRing k] (H : Type*) [Fintype H] [DecidableEq H] :
    MvPolynomial H k := ∏ p ∈ (univ.filter fun p : H × H ↦ p.1 ≠ p.2), (X p.1 - X p.2)

theorem diagonal_ne_zero {k H : Type*} [Field k] [Fintype H] [DecidableEq H] :
    diagonal (k := k) H ≠ 0 := by
  classical
  exact prod_ne_zero_iff.mpr (fun p hp ↦ sub_ne_zero.mpr (fun h ↦
    (mem_filter.mp hp).2 (MvPolynomial.X_injective h)))

theorem diagonal_aeval_zero {k K H : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype H] [DecidableEq H] (z : H → K) (hz : ¬Injective z) :
    aeval z (diagonal (k := k) H) = 0 := by
  classical
  obtain ⟨i, j, hzij, hij⟩ : ∃ i j, z i = z j ∧ i ≠ j := by
    simpa [Function.Injective] using hz
  unfold diagonal
  rw [map_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ (i,j), hij⟩) (by simp [hzij])

/-- Split the mark variables from the coefficient variables, then evaluate. -/
theorem eval_specialization {k K H A : Type*} [Field k] [Field K] [Algebra k K]
    (P : MvPolynomial (H ⊕ A) k) (z : H → K) (c : A → K) :
    eval z (MvPolynomial.map (aeval (R := k) c).toRingHom (sumAlgEquiv k H A P)) =
      aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    cases i <;> simp

/-- Uniform grid obstruction for a finite system of lower-dimensional parametrizations.
The bound is independent of the extension field and also of the set S. -/
theorem generic_chart_grid {k H A J : Type} [Field k] [Fintype H] [Fintype A] [Fintype J]
    (I : J → Type) [∀ j, Fintype (I j)] (f : ∀ j, H ⊕ A → MvPolynomial (I j) k)
    (hc : ∀ j, Fintype.card (I j) < Fintype.card (H ⊕ A)) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], B < Fintype.card K →
      ∃ c : A → K, ∀ S : Finset K,
        (∀ z : H → K, (∀ i, z i ∈ S) → Injective z →
          ∃ (j : J) (y : I j → K), Sum.elim z c = fun s ↦ aeval y (f j s)) → S.card ≤ B := by
  classical
  obtain ⟨Q, hQ, hvan⟩ := finite_chart_relation I f hc
  let D := rename (Sum.inl : H → H ⊕ A) (diagonal (k := k) H)
  let P := Q * D
  have hD : D ≠ 0 := by
    exact (map_ne_zero_iff _ (rename_injective (R := k) _ Sum.inl_injective)).2 diagonal_ne_zero
  let W := sumAlgEquiv k H A P
  have hW : W ≠ 0 := (map_ne_zero_iff _ (sumAlgEquiv k H A).injective).2 (mul_ne_zero hQ hD)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hW
  have hm' : W.coeff m ≠ 0 := mem_support_iff.mp hm
  refine ⟨max W.totalDegree (W.coeff m).totalDegree, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hcm⟩ := exists_nonzero_aeval (K := K) hm' ((le_max_right ..).trans_lt hK)
  let Wc := MvPolynomial.map (aeval (R := k) c).toRingHom W
  have hWc : Wc ≠ 0 := fun heq ↦ hcm (by
    have h' := congrArg (coeff m) heq
    simpa [Wc, coeff_map] using h')
  refine ⟨c, fun S hs ↦ ?_⟩
  by_contra! hS
  apply hWc
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ S)
  · intro i
    exact ((degreeOf_le_totalDegree _ _).trans ((totalDegree_map_le _ _).trans (le_max_left ..))).trans_lt hS
  · intro z hz
    change eval z (MvPolynomial.map _ (sumAlgEquiv _ _ _ P)) = _
    rw [eval_specialization, show P = Q * D from rfl, map_mul, mul_eq_zero]
    by_cases hi : Injective z
    · left
      obtain ⟨j, y, hy⟩ := hs z hz hi
      rw [hy, ← comp_aeval_apply, hvan, map_zero]
    · right
      simpa [D, aeval_rename] using diagonal_aeval_zero (k := k) z hi

/-- From a scalar grid obstruction to a bound on the number of disjoint marked vectors. -/
theorem disjoint_mark_bound {K H V A T : Type} [Field K] [Fintype T] [Fintype V]
    (marked : T → V → K) (hm : Injective marked) (c : A → K)
    (points : (H ⊕ A → K) → Prop) {B : ℕ}
    (hgrid : ∀ S : Finset K, (∀ z : H → K, (∀ i, z i ∈ S) → Injective z →
      points (Sum.elim z c)) → S.card ≤ B)
    (hchart : ∀ i : V, ∀ t : H → T, Injective t →
      points (Sum.elim (fun h ↦ marked (t h) i) c)) : Fintype.card T ≤ B ^ Fintype.card V := by
  classical
  let S (i : V) := univ.image (fun t ↦ marked t i)
  have hB (i : V) : (S i).card ≤ B := by
    apply hgrid
    intro z hz hinj
    choose t _ ht using fun h ↦ Finset.mem_image.mp (hz h)
    have hit : Injective t := fun a b hab ↦ hinj ((ht a).symm.trans (hab ▸ ht b))
    simpa only [ht] using hchart i t hit
  let g (t : T) (i : V) : S i := ⟨_, mem_image_of_mem (fun t ↦ marked t i) (mem_univ t)⟩
  have hg : Injective g := fun t u he ↦ hm (funext fun i ↦ congrArg Subtype.val (congrFun he i))
  calc
    _ ≤ Fintype.card ((i : V) → S i) := Fintype.card_le_of_injective _ hg
    _ = ∏ i, (S i).card := by simp
    _ ≤ ∏ _ : V, B := Finset.prod_le_prod' (fun i _ ↦ hB i)
    _ = _ := by simp

/-- The finite hash dictionary of *all* linear forms with coefficients in S separates
any fixed tuple of distinct input points as soon as S is larger than the number of pairs. -/
theorem exists_separating_form {K W E : Type} [Field K] [Fintype W] [Fintype E]
    (w : E → W → K) (hw : Injective w) (S : Finset K) (hS : Fintype.card E ^ 2 < S.card) :
    ∃ weights : W → K, (∀ i, weights i ∈ S) ∧ Injective (fun e ↦ ∑ i, w e i * weights i) := by
  classical
  let J := univ.filter (fun p : E × E ↦ p.1 ≠ p.2)
  let f (e : E × E) : MvPolynomial W K := ∑ i, C (w e.1 i - w e.2 i) * X i
  have hdeg (e : E × E) : (f e).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul ..).trans (by simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])
  have hne (e : E × E) (he : e ∈ J) : f e ≠ 0 := by
    have h12 : e.1 ≠ e.2 := (mem_filter.mp he).2
    obtain ⟨i, hi⟩ : ∃ i, w e.1 i ≠ w e.2 i := by
      by_contra! h
      exact h12 (hw (funext h))
    intro hf
    apply hi
    apply sub_eq_zero.mp
    have hz := congrArg (eval (Pi.single i (1 : K))) hf
    simpa [f, Pi.single_apply, mul_ite] using hz
  let P := ∏ e ∈ J, f e
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr hne
  have hPJ : P.totalDegree ≤ J.card := calc
    _ ≤ ∑ e ∈ J, (f e).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _ ∈ J, 1 := Finset.sum_le_sum fun e _ ↦ hdeg e
    _ = _ := by simp
  have hJ : J.card ≤ Fintype.card E ^ 2 := by
    simpa [pow_two] using (Finset.card_le_univ J)
  obtain ⟨v, hvS, hPv⟩ : ∃ v : W → K, (∀ i, v i ∈ S) ∧ eval v P ≠ 0 := by
    by_contra! h
    exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S)
      (fun i ↦ ((degreeOf_le_totalDegree P i).trans (hPJ.trans hJ)).trans_lt hS) h)
  refine ⟨v, hvS, fun a b hab ↦ ?_⟩
  by_contra hn
  apply hPv
  rw [show P = ∏ e ∈ J, f e from rfl, map_prod]
  apply Finset.prod_eq_zero (i := (a,b)) (mem_filter.mpr ⟨mem_univ _, hn⟩)
  simpa [f, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr hab

/-- Polynomial recovery at a nonsingular chart, shared by all output equations.
The variable d is set to the reciprocal determinant in an actual realization. -/
theorem recover_pivots {R K E : Type*} [CommRing R] [Field K] [Fintype E] [DecidableEq E]
    (φ : R →+* K) (A : Matrix E E R) (b : E → R) (d : R) (v : E → K)
    (hd : φ d * (φ.mapMatrix A).det = 1) (hv : (φ.mapMatrix A) *ᵥ v = φ ∘ b) (i : E) :
    φ (d * (A.adjugate *ᵥ b) i) = v i := by
  rw [map_mul, φ.map_mulVec, ← RingHom.mapMatrix_apply, φ.map_adjugate, ← hv,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc, hd, one_mul]

section LinearChart
variable {k V E U C L H : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype U]

/-- Polynomial parameters are the original vertex coordinates, the nonpivot coefficients,
and a single inverse-determinant variable. -/
abbrev ChartSrc (V L U : Type) := V ⊕ ((L × U) ⊕ Unit)

def pivot (A : Matrix E C (MvPolynomial V k)) (split : E ⊕ U ≃ C) :
    Matrix E E (MvPolynomial (ChartSrc V L U) k) :=
  fun e j ↦ rename Sum.inl (A e (split (.inl j)))

def residual (A : Matrix E C (MvPolynomial V k)) (b : L → E → MvPolynomial V k)
    (split : E ⊕ U ≃ C) (l : L) (e : E) : MvPolynomial (ChartSrc V L U) k :=
  rename Sum.inl (b l e) - ∑ u, rename Sum.inl (A e (split (.inr u))) * X (.inr (.inl (l,u)))

def linearChart (A : Matrix E C (MvPolynomial V k)) (b : L → E → MvPolynomial V k)
    (mark : H → MvPolynomial V k) (split : E ⊕ U ≃ C) :
    H ⊕ (L × C) → MvPolynomial (ChartSrc V L U) k :=
  Sum.elim (fun h ↦ rename Sum.inl (mark h)) (fun lc ↦
    Sum.elim (fun e ↦ X (.inr (.inr ())) *
      ((pivot A split).adjugate *ᵥ residual A b split lc.1) e)
      (fun u ↦ X (.inr (.inl (lc.1,u)))) (split.symm lc.2))

/-- Every realization of a finite linear incidence system is covered by the designated
polynomial chart when its pivot determinant is nonzero. The coefficient matrix, right-hand
sides and marked coordinates may all depend polynomially on the common vertex coordinates. -/
theorem linearChart_covers {K : Type} [Field K] [Algebra k K] [Fintype C]
    (A : Matrix E C (MvPolynomial V k)) (b : L → E → MvPolynomial V k)
    (mark : H → MvPolynomial V k) (sp : E ⊕ U ≃ C) (x : V → K) (c : L × C → K)
    (hdet : (Matrix.of fun i j : E ↦ aeval x (A i (sp (.inl j)))).det ≠ 0)
    (hsys : ∀ l e, ∑ t, aeval x (A e t) * c (l,t) = aeval x (b l e)) :
    ∃ y : ChartSrc V L U → K,
      Sum.elim (fun h ↦ aeval x (mark h)) c = fun t ↦ aeval y (linearChart A b mark sp t) := by
  classical
  let M := Matrix.of fun i j : E ↦ aeval x (A i (sp (.inl j)))
  let y : ChartSrc V L U → K := Sum.elim x (Sum.elim (fun lu ↦ c (lu.1,sp (.inr lu.2)))
    (fun _ ↦ M.det⁻¹))
  let ev := (aeval (R := k) y).toRingHom
  have evalRename (p : MvPolynomial V k) : ev (rename Sum.inl p) = aeval x p := by
    exact aeval_rename _ _ _
  have evPivot : ev.mapMatrix (pivot (L := L) A sp) = M := by
    ext i j
    exact evalRename _
  have evRes (l : L) (e : E) : ev (residual A b sp l e) =
      aeval x (b l e) - ∑ u, aeval x (A e (sp (.inr u))) * c (l,sp (.inr u)) := by
    simp only [residual, map_sub, map_sum, map_mul, evalRename]
    simp [ev, y]
  have hsolve (l : L) : ev.mapMatrix (pivot A sp) *ᵥ (fun e ↦ c (l,sp (.inl e))) =
      ev ∘ residual A b sp l := by
    funext e
    rw [evPivot, Function.comp_apply, evRes]
    change (∑ i, aeval x (A e (sp (.inl i))) * c (l, _)) = _
    apply eq_sub_of_add_eq
    simpa [Fintype.sum_sum_type] using
      (sp.sum_comp (fun t ↦ aeval x (A e t) * c (l,t))).trans (hsys l e)
  have hd : ev (X (Sum.inr (Sum.inr ()))) * (ev.mapMatrix (pivot A sp)).det = 1 := by
    rw [evPivot]
    simpa [ev, y] using (inv_mul_cancel₀ (show M.det ≠ 0 from hdet))
  refine ⟨y, funext ?_⟩
  rintro (h | ⟨l,t⟩)
  · exact (evalRename _).symm
  obtain ⟨t, rfl⟩ := sp.surjective t
  rcases t with e | u
  · simp only [linearChart, Sum.elim_inr, Equiv.symm_apply_apply, Sum.elim_inl]
    exact (recover_pivots ev _ _ _ _ hd (hsolve l) e).symm
  · simp [linearChart, y]
end LinearChart

/-- A reusable uniform clean-packing estimate. For each coordinate of a disjointly marked
set, every ordered H-tuple must admit a linear incidence description on the finite chart list.
The coefficient tuple is chosen once, before any of the marked sets or tuples. -/
theorem uniform_linear_incidence_bound {k H J L C : Type} [Field k] [Fintype H] [Fintype J]
    [Fintype L] [Fintype C] (V E U : J → Type) [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
    [∀ j, DecidableEq (E j)] [∀ j, Fintype (U j)]
    (A : ∀ j, Matrix (E j) C (MvPolynomial (V j) k)) (b : ∀ j, L → E j → MvPolynomial (V j) k)
    (mark : ∀ j, H → MvPolynomial (V j) k) (sp : ∀ j, E j ⊕ U j ≃ C)
    (hsize : ∀ j, Fintype.card (V j) + Fintype.card L * Fintype.card (U j) + 1 <
      Fintype.card H + Fintype.card L * Fintype.card C) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], B < Fintype.card K →
      ∃ c : L × C → K, ∀ (T W : Type) [Fintype T] [Fintype W] (marked : T → W → K),
        Injective marked → (∀ i : W, ∀ t : H → T, Injective t →
          ∃ (j : J) (x : V j → K),
          (∀ h, marked (t h) i = aeval x (mark j h)) ∧
          (Matrix.of fun e u : E j ↦ aeval x (A j e (sp j (.inl u)))).det ≠ 0 ∧
          (∀ l e, ∑ s, aeval x (A j e s) * c (l,s) = aeval x (b j l e))) →
        Fintype.card T ≤ B ^ Fintype.card W := by
  classical
  let f j := linearChart (A j) (b j) (mark j) (sp j)
  obtain ⟨B, hB⟩ := generic_chart_grid (k := k) (fun j ↦ ChartSrc (V j) L (U j)) f
    (fun j ↦ by simpa [ChartSrc, add_assoc] using hsize j)
  refine ⟨B, fun K _ _ _ hK ↦ ?_⟩
  obtain ⟨c, hc⟩ := hB K hK
  refine ⟨c, fun T W _ _ marked hm cover ↦ ?_⟩
  refine disjoint_mark_bound (H := H) marked hm c (fun p ↦ ∃ j y, p = fun s ↦ aeval y (f j s)) hc ?_
  intro i t ht
  obtain ⟨j,x,hz,hd,hs⟩ := cover i t ht
  obtain ⟨y,hy⟩ := linearChart_covers (A j) (b j) (mark j) (sp j) x c hd hs
  exact ⟨j,y,by simpa only [hz, f] using hy⟩

section Graph
variable {X U Y : Type}

/-- The bipartite graph of a family of functions. Input pairs are actual edges, bijectively. -/
def evalGraph (f : X → U → Y) : SimpleGraph (X ⊕ (U × Y)) where
  Adj a b := match a, b with
    | .inl x, .inr (u,y) => f x u = y
    | .inr (u,y), .inl x => f x u = y
    | _, _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

def evalEdge (f : X → U → Y) (p : X × U) : (evalGraph f).edgeSet :=
  ⟨s(Sum.inl p.1, Sum.inr (p.2,f p.1 p.2)), (SimpleGraph.mem_edgeSet ..).mpr rfl⟩

theorem evalEdge_bijective (f : X → U → Y) : Function.Bijective (evalEdge f) := by
  constructor
  · rintro ⟨x,u⟩ ⟨x',u'⟩ h
    have hh := congrArg Subtype.val h
    change s(Sum.inl x, Sum.inr (u,f x u)) = s(Sum.inl x', Sum.inr (u',f x' u')) at hh
    simp at hh
    exact Prod.ext hh.1 hh.2.1
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases a with x | ⟨u,y⟩ <;> rcases b with x' | ⟨u',y'⟩
      · contradiction
      · change f x u' = y' at he
        exact ⟨(x,u'), Subtype.ext (by simp [evalEdge, he])⟩
      · change f x' u = y at he
        exact ⟨(x',u), Subtype.ext (by simp [evalEdge, he])⟩
      · contradiction

theorem evalGraph_card_edges (f : X → U → Y) [Finite X] [Finite U] :
    Nat.card (evalGraph f).edgeSet = Nat.card X * Nat.card U :=
  (Nat.card_congr (Equiv.ofBijective _ (evalEdge_bijective f)).symm).trans (Nat.card_prod _ _)

theorem evalGraph_isBipartite (f : X → U → Y) : (evalGraph f).IsBipartite := by
  let B := completeBipartiteGraph X (U × Y)
  have hB : B.IsBipartite := by simpa [B, SimpleGraph.IsBipartite] using
    (SimpleGraph.CompleteBipartiteGraph.bicoloring X (U × Y)).colorable
  have h : evalGraph f ≤ B := by
    intro a b hab
    cases a <;> cases b <;> simp_all [evalGraph, B, completeBipartiteGraph]
  exact hB.of_hom (SimpleGraph.Hom.ofLE h)
end Graph

end
end Erdos571FiniteCharts
