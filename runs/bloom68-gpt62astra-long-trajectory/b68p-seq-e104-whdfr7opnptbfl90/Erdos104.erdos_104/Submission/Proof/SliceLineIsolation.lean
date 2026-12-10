import Submission.Proof.SliceLineParameters
import Submission.Proof.SliceLineComponent
import Submission.Proof.SeedSeparatorRoot
import Mathlib.RingTheory.Polynomial.Basic

/-! # Isolated sheets after fixing generic parameters

For each seed, specialize a nonzero univariate annihilator with polynomial
parameter coefficients. These auxiliary polynomials are *not* appended to the
system. They confine the common roots on a principal open to a finite box. This
is ordinary (unbounded) open isolation, the input to `SeedSeparator`.
-/
namespace Audit104.SliceLine
noncomputable section
open MvPolynomial SeedSeparator

variable {k H L Ω τ ι : Type*} [Field k] [Field H] [Field L] [Field Ω] [Algebra k L] {b : ℕ}

/-- Only the original rows (mapped on coefficients) and coordinate-linear rows. -/
def equations (c : k →+* H) (f : ι → Poly b k) (p : τ → Fin b) (u : τ → H) :
    ι ⊕ τ → Poly b H := Sum.elim (fun l ↦ map c (f l)) (fun j ↦ X (p j) - C (u j))

theorem degree_equations (c : k →+* H) (f : ι → Poly b k) (p : τ → Fin b) (u : τ → H)
    {n : ℕ} (hf : ∀ l, (f l).totalDegree ≤ n) (r) :
    (equations c f p u r).totalDegree ≤ max n 1 := by
  cases r with
  | inl l => exact (Finset.sup_mono (support_map_subset c (f l))).trans ((hf l).trans (le_max_left ..))
  | inr j => exact (totalDegree_sub _ _).trans (by simp)

/-- The generic-point ideal of a tuple. -/
abbrev relations (k : Type*) [Field k] [Algebra k L] (z : Fin b → L) :=
  RingHom.ker (aeval (R := k) z).toRingHom

private def encode (p : τ → Fin b) (i : Fin b) (Q : Polynomial (MvPolynomial τ k)) : Poly b k :=
  Q.eval₂ (rename p).toRingHom (X i)

private theorem eval_encode (c : k →+* Ω) (w : Fin b → Ω) (p : τ → Fin b) (i : Fin b)
    (Q : Polynomial (MvPolynomial τ k)) :
    eval₂Hom c w (encode p i Q) = Q.eval₂ (eval₂Hom c (w ∘ p)) (w i) := by
  rw [encode, Polynomial.hom_eval₂, eval₂Hom_X']
  congr 1; exact RingHom.ext fun a ↦ eval₂Hom_rename ..

section BaseChange
variable (z : Fin b → L) (p : τ → Fin b) (hp : IsTranscendenceBasis k (z ∘ p))
  (c : k →+* H) (ρ : H →+* Ω) (φ : L →+* Ω)
  (hc : φ.comp (algebraMap k L) = ρ.comp c) (u : τ → H) (hu : ∀ j, φ (z (p j)) = ρ (u j))

include hc in
private theorem eval_image {σ : Type*} (z : σ → L) :
    eval₂Hom (ρ.comp c) (φ ∘ z) = φ.comp (aeval z).toRingHom := by
  change _ = φ.comp (eval₂Hom _ _)
  rw [comp_eval₂Hom, hc]; rfl

include hp hc hu in
/-- Polynomial relations for the fixed-parameter fiber of the component. No
bound is needed on their degrees. Nonvanishing is proved at the generic point,
not assumed on the other roots. -/
theorem specialized_relations : ∃ A : Fin b → Polynomial H, (∀ i, A i ≠ 0) ∧
    ∀ w : Fin b → Ω, relations k z ≤ RingHom.ker (eval₂Hom (ρ.comp c) w) →
      w ∘ p = ρ ∘ u → ∀ i, (A i).eval₂ ρ (w i) = 0 := by
  choose Q hn hz using fun i ↦ coordinate_relation hp (z i)
  let A i := (Q i).map (eval₂Hom c u)
  have he : ρ.comp (eval₂Hom c u) = φ.comp (aeval (z ∘ p)).toRingHom := by
    rw [comp_eval₂Hom, ← eval_image c ρ φ hc]
    congr 1; exact funext fun j ↦ (hu j).symm
  refine ⟨A, fun i h ↦ ?_, fun w hw hw' i ↦ ?_⟩
  · have h' := congrArg (Polynomial.map ρ) h
    simp only [A, Polynomial.map_map, he, Polynomial.map_zero] at h'
    rw [← Polynomial.map_map] at h'
    exact hn i ((Polynomial.map_eq_zero_iff φ.injective).mp h')
  · have hmem : encode p i (Q i) ∈ relations k z := by
      change eval₂Hom _ z _ = 0
      rw [eval_encode]; exact hz i
    have h := (show eval₂Hom (ρ.comp c) w _ = 0 from hw hmem)
    rw [eval_encode, hw'] at h
    simpa only [A, Polynomial.eval₂_map, comp_eval₂Hom, Function.comp_def] using h

include hp hc hu in
/-- Coordinate algebraicity over the line field, before using minimal primality. -/
theorem algebraic_image [Algebra H Ω] (hρ : ρ = algebraMap H Ω) (i : Fin b) :
    IsAlgebraic H (φ (z i)) := by
  obtain ⟨A,hn,ha⟩ := specialized_relations z p hp c ρ φ hc u hu
  have hw : relations k z ≤ RingHom.ker (eval₂Hom (ρ.comp c) (φ ∘ z)) := by
    rw [eval_image c ρ φ hc]; intro a ha; change φ (aeval z a) = 0; rw [show aeval z a = 0 from ha, map_zero]
  have hh := ha (φ ∘ z) hw (funext hu) i
  rw [hρ] at hh; exact ⟨A i, hn i, hh⟩

private theorem root_iff (f : ι → Poly b k) (w : Fin b → Ω) :
    (∀ r, eval w (map ρ (equations c f p u r)) = 0) ↔
      (∀ l, eval₂Hom (ρ.comp c) w (f l) = 0) ∧ w ∘ p = ρ ∘ u := by
  have hl l : eval w (map ρ (equations c f p u (.inl l))) = eval₂Hom (ρ.comp c) w (f l) := by
    change eval w (map ρ (map c _)) = _
    rw [map_map, eval_map]; rfl
  have hr j : eval w (map ρ (equations c f p u (.inr j))) = w (p j) - ρ (u j) := by
    simp [equations]
  exact ⟨fun h ↦ ⟨fun l ↦ (hl l).symm.trans (h _), funext fun j ↦ sub_eq_zero.mp ((hr j).symm.trans (h _))⟩,
    fun ⟨l,r⟩ i ↦ by cases i with
      | inl a => exact (hl a).trans (l a)
      | inr j => exact (hr j).trans (sub_eq_zero.mpr (congrFun r j))⟩

include hp hc hu in
/-- **Geometric isolation of the original system plus the linear rows**, in
any receiving field (in particular any geometric realization). The kernel need
only be minimal over the original ideal, not equal to it. -/
theorem isolated_image (f : ι → Poly b k)
    (hP : (Ideal.span (Set.range f)).IsMinimalPrime (relations k z)) :
    IsIsolatedRoot (fun r ↦ map ρ (equations c f p u r)) (φ ∘ z) := by
  classical
  let v := φ ∘ z
  let I := Ideal.span (Set.range f)
  obtain ⟨q,hq,hopen⟩ := exists_component_open hP
  let q' := map (ρ.comp c) q
  have hq' : eval v q' ≠ 0 := by
    dsimp only [q']; rw [eval_map]
    change eval₂Hom (ρ.comp c) v q ≠ 0
    rw [show v = φ ∘ z from rfl, eval_image c ρ φ hc]
    exact fun h ↦ hq ((map_eq_zero_iff φ φ.injective).mp h)
  have hroot := (root_iff p c ρ u f v).mpr (And.intro (fun l ↦ by
    change eval₂Hom (ρ.comp c) (φ ∘ z) _ = 0
    rw [eval_image c ρ φ hc]; exact (map_eq_zero_iff φ φ.injective).mpr
      (show aeval z (f l) = 0 from hP.le (Ideal.subset_span ⟨l,rfl⟩))) (funext hu))
  obtain ⟨A,hn,hA⟩ := specialized_relations z p hp c ρ φ hc u hu
  let B i := (A i).map ρ
  have hB i : B i ≠ 0 := (Polynomial.map_ne_zero_iff ρ.injective).mpr (hn i)
  let S i := (B i).roots.toFinset.erase (v i)
  let cut : Poly b Ω := ∏ i, ∏ a ∈ S i, (X i - C a)
  have hc' (w : Fin b → Ω) : eval w cut ≠ 0 ↔ ∀ i, ∀ a ∈ S i, w i ≠ a := by
    simp [cut, Finset.prod_ne_zero_iff, sub_eq_zero]
  refine ⟨hroot,q' * cut, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hq' ((hc' _).mpr fun i a ha ↦ (Finset.ne_of_mem_erase ha).symm)
  intro w hw hguard
  rw [map_mul, mul_ne_zero_iff, hc'] at hguard
  obtain ⟨hwf,hwp⟩ := (root_iff p c ρ u f w).mp hw
  let e := eval₂Hom (ρ.comp c) w
  have hwI : I ≤ RingHom.ker e := Ideal.span_le.mpr (fun _ ⟨l,hl⟩ ↦ hl ▸ hwf l)
  have hqe : e q ≠ 0 := by
    rw [show eval w q' = e q from eval_map ..] at hguard; exact hguard.1
  have hcomp := vanishes_on_component_open hopen e hwI hqe
  apply funext; intro i
  by_contra hi
  have root : w i ∈ (B i).roots := (Polynomial.mem_roots (hB i)).mpr (by
    dsimp only [Polynomial.IsRoot,B]; rw [Polynomial.eval_map]; exact hA w hcomp hwp i)
  exact hguard.2 i _ (Finset.mem_erase.mpr ⟨hi, Multiset.mem_toFinset.mpr root⟩) rfl

end BaseChange
end
end Audit104.SliceLine
