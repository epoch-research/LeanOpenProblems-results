import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic

/-! # Polynomial interpolation charts and packing bounds over finite fields -/
namespace CleanPowerLowerCore
noncomputable section
open MvPolynomial

/-- Polynomial coordinates with fewer inputs than outputs have a nonzero *integer*
relation. Using `ℤ` makes the identity usable in all characteristics. -/
theorem chartRelation {U O : Type} [Fintype U] [Fintype O]
    (g : O → MvPolynomial U ℤ) (h : Fintype.card U < Fintype.card O) :
    ∃ P : MvPolynomial O ℤ, P ≠ 0 ∧ aeval g P = 0 := by
  by_contra! hP
  have hi : AlgebraicIndependent ℤ g := algebraicIndependent_iff.mpr
    (fun p hp ↦ by by_contra hn; exact hP p hn hp)
  have hc := hi.cardinalMk_le_trdeg
  exact (show ¬ (Cardinal.mk O ≤ Algebra.trdeg ℤ (MvPolynomial U ℤ)) by
    simpa using h.not_ge) hc

/-- Evaluation of a chart relation after substitution in any commutative ring. -/
theorem eval_chart {U O K : Type} [CommRing K]
    (u : U → K) (g : O → MvPolynomial U ℤ) {P : MvPolynomial O ℤ}
    (h : aeval g P = 0) :
    aeval (fun i ↦ aeval u (g i)) P = 0 := by
  rw [aeval_eq_bind₁] at h
  rw [← aeval_bind₁, h, map_zero]

/-- A finite family of charts is obstructed by one nonzero polynomial. -/
theorem finiteCharts {I O : Type} [Fintype I] [Fintype O]
    (U : I → Type) [∀ i, Fintype (U i)] (g : ∀ i, O → MvPolynomial (U i) ℤ)
    (h : ∀ i, Fintype.card (U i) < Fintype.card O) :
    ∃ P : MvPolynomial O ℤ, P ≠ 0 ∧ ∀ i, aeval (g i) P = 0 := by
  classical
  choose P hn hz using fun i ↦ chartRelation (g i) (h i)
  refine ⟨∏ i, P i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i), fun i ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

/-- An integer evaluation can witness simultaneously generic coefficients and a
nonzero marker-polynomial specialization. -/
theorem integerWitness {O : Type} {P : MvPolynomial O ℤ} (hn : P ≠ 0) :
    ∃ u : O → ℤ, eval u P ≠ 0 := by
  by_contra! h
  exact hn (MvPolynomial.funext (fun u ↦ by simp [h u]))

theorem cast_witness_ne_zero {v : ℤ} (hv : v ≠ 0) {p : ℕ} (hp : v.natAbs < p) :
    (v : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hz
  have := Int.natAbs_le_of_dvd_ne_zero hd hv
  exact hp.not_ge (by simpa using this)

/-- A fixed list of sufficiently many distinct slopes separates any `m` distinct
vectors. The deliberately coarse bound avoids binomial arithmetic. -/
theorem separatingSlope {K : Type} [Field K] {d m : ℕ}
    {Λ : Type} [Fintype Λ] (s : Λ → K) (hs : Function.Injective s)
    (hlen : m * (m * d) < Fintype.card Λ) (v : Fin m → Fin d → K)
    (hv : Function.Injective v) :
    ∃ l, Function.Injective (fun e ↦ ∑ j : Fin d, v e j * s l ^ (j : ℕ)) := by
  classical
  let v' (e : Fin m) := (Polynomial.degreeLTEquiv K d).symm (v e)
  let w (e : Fin m) : Polynomial K := (v' e).val
  have hw : Function.Injective w := Subtype.val_injective.comp
    ((Polynomial.degreeLTEquiv K d).symm.injective.comp hv)
  let B := (Matrix.vandermonde w).det
  have hB : B ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hw
  have hdeg (e : Fin m) : (w e).natDegree ≤ d :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp (v' e).property).le
  have hdB : B.natDegree ≤ m * (m * d) := by
    dsimp only [B]; rw [Matrix.det_vandermonde]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _e : Fin m, m * d := Finset.sum_le_sum fun e _ ↦ by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc
          _ ≤ ∑ _j ∈ Finset.Ioi e, d := Finset.sum_le_sum fun j _ ↦
            (Polynomial.natDegree_sub_le (w j) (w e)).trans (max_le (hdeg j) (hdeg e))
          _ ≤ m * d := by simpa using Nat.mul_le_mul_right d (Finset.card_le_univ (Finset.Ioi e))
      _ = _ := by simp
  have hex : ∃ l, B.eval (s l) ≠ 0 := by
    by_contra! h
    exact hB (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero B hs h (hdB.trans_lt hlen))
  obtain ⟨l, hl⟩ := hex
  have hev (e : Fin m) : (w e).eval (s l) = ∑ j : Fin d, v e j * s l ^ (j : ℕ) := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv (v' e).property]
    simp [v']
  refine ⟨l, Matrix.det_vandermonde_ne_zero_iff.mp ?_⟩
  simpa only [B, Matrix.det_vandermonde, Polynomial.eval_prod, Polynomial.eval_sub, hev] using hl

/-- The interpolation chart. `U` consists of all vertex coordinates and all
unrecovered coefficients. `marks` also outputs the unrecovered coefficients. The
one additional input (`none`) stands for the inverse Vandermonde determinant. -/
theorem interpolateChart {U I O : Type} [Fintype U] [Fintype I] [Fintype O] {m : ℕ}
    (f : Fin m → MvPolynomial U ℤ) (y : I → Fin m → MvPolynomial U ℤ)
    (marks : O → MvPolynomial U ℤ)
    (h : Fintype.card U + 1 < Fintype.card I * m + Fintype.card O) :
    ∃ P : MvPolynomial ((I × Fin m) ⊕ O) ℤ, P ≠ 0 ∧
      ∀ (K : Type) [Field K] (u : U → K) (c : I → Fin m → K),
        Function.Injective (fun e ↦ aeval u (f e)) →
        (∀ i, (Matrix.vandermonde fun e ↦ aeval u (f e)).mulVec (c i) =
          fun e ↦ aeval u (y i e)) →
        aeval (Sum.elim (fun ij ↦ c ij.1 ij.2) (fun j ↦ aeval u (marks j))) P = 0 := by
  classical
  let A := Matrix.vandermonde f
  let g : ((I × Fin m) ⊕ O) → MvPolynomial (Option U) ℤ := Sum.elim
    (fun ij ↦ X none * rename some ((A.adjugate.mulVec (y ij.1)) ij.2))
    (fun j ↦ rename some (marks j))
  obtain ⟨P, hn, hP⟩ := chartRelation g (by simpa using h)
  refine ⟨P, hn, ?_⟩
  intro K _ u c hf he
  let φ := (aeval u : MvPolynomial U ℤ →ₐ[ℤ] K).toRingHom
  let M := Matrix.vandermonde fun e ↦ aeval u (f e)
  have hm : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hf
  let u' : Option U → K := fun o ↦ o.elim M.det⁻¹ u
  have hr (F : MvPolynomial U ℤ) : aeval u' (rename some F) = φ F := by
    rw [aeval_def, eval₂_rename]; rfl
  have ha : A.map φ = M := by ext i j; simp [A, M, Matrix.vandermonde_apply, φ]
  have hpt : (fun i ↦ aeval u' (g i)) = Sum.elim (fun ij ↦ c ij.1 ij.2)
      (fun j ↦ aeval u (marks j)) := by
    funext i
    cases i with
    | inr o => exact hr _
    | inl ij =>
      rcases ij with ⟨i,j⟩
      change aeval u' (X none * rename some ((A.adjugate.mulVec (y i)) j)) = (c i) j
      rw [map_mul, aeval_X, hr, RingHom.map_mulVec]
      have hadj : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
      rw [hadj, ha]
      change M.det⁻¹ * (M.adjugate.mulVec (fun e ↦ aeval u (y i e))) j = _
      rw [← he i, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  rw [← hpt]
  exact eval_chart u' g hP

/-- Vandermonde in marker indeterminates, to deal with repeated grid entries. -/
def diag {K : Type} [CommRing K] (t : ℕ) : MvPolynomial (Fin t) K :=
  (Matrix.vandermonde (X (σ := Fin t) (R := K))).det

theorem diag_ne_zero {K : Type} [CommRing K] [IsDomain K] {t : ℕ} :
    diag (K := K) t ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective

theorem eval_diag {K : Type} [CommRing K] {t : ℕ} (z : Fin t → K) :
    eval z (diag t) = (Matrix.vandermonde z).det := by
  simp [diag, Matrix.det_vandermonde]

/-- A nonzero marker polynomial cannot vanish on all ordered *injective*
tuples from a large set. -/
theorem injectiveGrid {K : Type} [CommRing K] [IsDomain K] {t : ℕ}
    (P : MvPolynomial (Fin t) K) (hn : P ≠ 0) (s : Finset K)
    (hz : ∀ z : Fin t → K, (∀ i, z i ∈ s) → Function.Injective z → eval z P = 0) :
    s.card ≤ (P * diag t).totalDegree := by
  by_contra! hg
  apply mul_ne_zero hn diag_ne_zero
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ s) (fun i ↦
    ((P * diag t).degreeOf_le_totalDegree i).trans_lt hg)
  intro z hzs
  rw [map_mul, eval_diag]
  by_cases hzi : Function.Injective z
  · rw [hz z hzs hzi, zero_mul]
  · have he : (Matrix.vandermonde z).det = 0 := not_ne_iff.mp (fun hn ↦ hzi (Matrix.det_vandermonde_ne_zero_iff.mp hn))
    rw [he, mul_zero]

/-- Specializing coefficients while keeping the marker variables formal. -/
def markerPoly {B : Type} {t : ℕ} (c : B → ℤ) (P : MvPolynomial (B ⊕ Fin t) ℤ) :
    MvPolynomial (Fin t) ℤ := bind₁ (Sum.elim (fun i ↦ C (c i)) X) P

theorem eval_markerPoly {B K : Type} [CommRing K] {t : ℕ} (z : Fin t → K)
    (c : B → ℤ) (P : MvPolynomial (B ⊕ Fin t) ℤ) :
    aeval z (markerPoly c P) = aeval (Sum.elim (fun i ↦ (c i : K)) z) P := by
  rw [markerPoly, aeval_bind₁]
  congr 2; funext i; cases i <;> simp

/-- Both the choice of coefficients and the grid bound are independent of the prime. -/
theorem uniformSpecialization {B : Type} {t : ℕ} (P : MvPolynomial (B ⊕ Fin t) ℤ) (hn : P ≠ 0) :
    ∃ (c : B → ℤ) (N D : ℕ), ∀ p > N, ∃ Q : MvPolynomial (Fin t) (ZMod p),
      Q ≠ 0 ∧ (Q * diag t).totalDegree ≤ D ∧
      ∀ z, eval z Q = aeval (Sum.elim (fun i ↦ (c i : ZMod p)) z) P := by
  obtain ⟨x, hx⟩ := integerWitness hn
  let c : B → ℤ := x ∘ Sum.inl
  let z : Fin t → ℤ := x ∘ Sum.inr
  let W := markerPoly c P
  have hv : eval z W ≠ 0 := by
    have he : Sum.elim (fun i ↦ (c i : ℤ)) z = x := by funext i; cases i <;> rfl
    have h := eval_markerPoly z c P
    simp only [Int.cast_id, he, MvPolynomial.aeval_eq_eval] at h
    exact h.trans_ne hx
  refine ⟨c, (eval z W).natAbs, (W * diag t).totalDegree, ?_⟩
  intro p hp
  let φ := Int.castRingHom (ZMod p)
  refine ⟨map φ W, ?_, ?_, ?_⟩
  · intro hz
    apply cast_witness_ne_zero hv hp
    change φ (eval z W) = 0
    rw [map_eval, hz, map_zero]
  · have hd : map φ (diag (K := ℤ) t) = diag (K := ZMod p) t := by
      simp [diag, Matrix.det_vandermonde]
    rw [← hd, ← map_mul]
    exact Finset.sup_mono (support_map_subset φ (W * diag t))
  · intro z'
    rw [← eval₂_eq_eval_map]
    exact eval_markerPoly z' c P

/-- `A` indexes a clean family on one side pattern. Each labelled marked vertex
has a distinct vector `x i`. A relation on markers for all ordered selections of
`t` distinct copies bounds the size of this family, not just one projection. -/
theorem boundedLabels {A K : Type} [Fintype A] [CommRing K] [IsDomain K]
    {t b : ℕ} (P : MvPolynomial (Fin t) K) (hn : P ≠ 0)
    (x : A → Fin b → K) (hx : Function.Injective x)
    (h : ∀ j (idx : Fin t ↪ A), eval (fun i ↦ x (idx i) j) P = 0) :
    Fintype.card A ≤ (P * diag t).totalDegree ^ b := by
  classical
  let s (j : Fin b) := Finset.univ.image (fun i : A ↦ x i j)
  have hs (j : Fin b) : (s j).card ≤ (P * diag t).totalDegree := by
    apply injectiveGrid P hn
    intro z hz hzi
    have hpre (i : Fin t) : ∃ a, x a j = z i := by simpa [s] using hz i
    choose a ha using hpre
    have hai : Function.Injective a := fun k l he ↦ hzi (by rw [← ha k, ← ha l, he])
    exact (congrArg (fun u ↦ eval u P) (funext ha)).symm.trans (h j ⟨a, hai⟩)
  let f (i : A) (j : Fin b) : s j := ⟨x i j, by simp [s]⟩
  have hf : Function.Injective f := fun k l hkl ↦ hx (funext fun j ↦ congrArg Subtype.val (congrFun hkl j))
  calc
    Fintype.card A ≤ Fintype.card ((j : Fin b) → s j) := Fintype.card_le_of_injective f hf
    _ = ∏ j, (s j).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _j : Fin b, (P * diag t).totalDegree := Finset.prod_le_prod' (g := fun _ : Fin b ↦ (P * diag t).totalDegree) fun j _ ↦ hs j
    _ = _ := by simp

section Host
variable {X U Y : Type}

/-- Each input gives exactly one undirected edge, with the two sides tagged. -/
def inputEdge (f : X → U → Y) (w : X × U) : Sym2 (X ⊕ U × Y) :=
  s(Sum.inl w.1, Sum.inr (w.2, f w.1 w.2))

theorem inputEdge_injective (f : X → U → Y) : Function.Injective (inputEdge f) := by
  rintro ⟨x,u⟩ ⟨x',u'⟩ h
  simp [inputEdge] at h
  exact Prod.ext h.1 h.2.1

def host (f : X → U → Y) : SimpleGraph (X ⊕ U × Y) :=
  SimpleGraph.fromEdgeSet (Set.range (inputEdge f))

theorem host_edgeSet (f : X → U → Y) : (host f).edgeSet = Set.range (inputEdge f) := by
  rw [host, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨w,rfl⟩
  simp [inputEdge, Sym2.mk_isDiag_iff]

theorem host_adj (f : X → U → Y) (x : X) (u : U) (y : Y) :
    (host f).Adj (.inl x) (.inr (u,y)) ↔ f x u = y := by
  simp [host, SimpleGraph.fromEdgeSet_adj, Set.mem_range, inputEdge]

open scoped Classical in
theorem host_edges [Fintype X] [Fintype U] [Fintype Y] (f : X → U → Y) :
    (host f).edgeFinset.card = Fintype.card X * Fintype.card U := by
  classical
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, host_edgeSet,
    Nat.card_congr (Equiv.ofInjective _ (inputEdge_injective f)).symm]
  simp

end Host
end
end CleanPowerLowerCore
