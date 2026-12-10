import Mathlib
namespace Erdos104.ThreePort
open Finset Function MvPolynomial
attribute [local instance low] Classical.propDecidable
open scoped PowerSeries
noncomputable section
abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev Plane := MvPolynomial (Fin 2) ℝ
def Foldable (H : Poly) : Prop :=
  Irreducible H ∧ (∀ i, H.degreeOf i ≠ 0) ∧
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : IsAlgClosed K)
      (s : Fin 3 → K⟦X⟧), aeval s H = 0 ∧
      (∀ i, Transcendental ℂ (PowerSeries.constantCoeff (s i))) ∧
      PowerSeries.coeff 1 (s 0) ≠ 0 ∧ PowerSeries.coeff 1 (s 1) = 0 ∧ PowerSeries.coeff 1 (s 2) = 0
def front (j : Fin 3) (H : Poly) := renameEquiv ℂ (Equiv.swap 0 j) H
theorem front_degree (j : Fin 3) (H : Poly) : (front j H).totalDegree = H.totalDegree :=
  totalDegree_renameEquiv ..
theorem front_eval {R : Type*} [CommSemiring R] [Algebra ℂ R] (j : Fin 3) (x : Fin 3 → R) (H : Poly) :
    aeval (x ∘ Equiv.swap 0 j) (front j H) = aeval x H := by
  rw [front,renameEquiv_apply,aeval_rename]
  have h : (x ∘ (Equiv.swap 0 j)) ∘ (Equiv.swap 0 j) = x := by funext i; simp
  rw [h]
theorem front_fold (j : Fin 3) {H : Poly} (irr : Irreducible H) (pos : ∀ i, H.degreeOf i ≠ 0)
    {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (s : Fin 3 → K⟦X⟧) (eqn : aeval s H = 0)
    (res : ∀ i, Transcendental ℂ (PowerSeries.constantCoeff (s i)))
    (move : PowerSeries.coeff 1 (s j) ≠ 0) (rest : ∀ i, i ≠ j → PowerSeries.coeff 1 (s i) = 0) :
    Foldable (front j H) := by
  refine ⟨(MulEquiv.irreducible_iff (renameEquiv ℂ (Equiv.swap 0 j))).mpr irr,?_,
    K,inferInstance,inferInstance,inferInstance,s ∘ Equiv.swap 0 j,(front_eval j s H).trans eqn,
    fun i => res _,by simpa using move,rest _ ?_,rest _ ?_⟩
  · intro i
    obtain ⟨l,rfl⟩ := (Equiv.swap 0 j).surjective i
    rw [front,renameEquiv_apply,degreeOf_rename_of_injective (Equiv.swap 0 j).injective]
    exact pos l
  all_goals rw [←Equiv.swap_apply_left (0 : Fin 3) j]; exact (Equiv.swap 0 j).injective.ne (by decide)
structure Slice {M : Type*} (E : Finset M) (p : M → Fin 3 → ℂ) (d : ℕ) where
  marks : Finset M
  sub : marks ⊆ E
  perm : Equiv.Perm (Fin 3)
  read : ℂ → ℝ
  separates : ∀ i, Set.InjOn read (↑(marks.image fun e => p e i) : Set ℂ)
  H : Poly
  folded : Foldable H
  degree : H.totalDegree ≤ d
  onSurf : ∀ e ∈ marks, eval (fun i => ((read (p e (perm i)) : ℝ):ℂ)) H = 0
def Slice.of_front {M : Type*} {E : Finset M} {p : M → Fin 3 → ℂ} {d : ℕ} (U : Finset M)
    (sub : U ⊆ E) (ρ : ℂ → ℝ) (separate : ∀ i, Set.InjOn ρ (↑(U.image fun e => p e i) : Set ℂ))
    {H : Poly} (degree : H.totalDegree ≤ d)
    (onH : ∀e∈U, eval (fun i => ((ρ (p e i) : ℝ):ℂ)) H = 0)
    (j : Fin 3) (fold : Foldable (front j H)) : Slice E p d where
  marks := U
  sub := sub
  perm := Equiv.swap 0 j
  read := ρ
  separates := separate
  H := front j H
  folded := fold
  degree := (front_degree j H).le.trans degree
  onSurf e he := (front_eval j (fun i => ((ρ (p e i) : ℝ):ℂ)) H).trans (onH e he)
def ChartLaw (D d C : ℕ) : Prop :=
  ∀ (Q : Finset ℂ) (p : Q → Fin 3 → ℂ) (F : Fin 3 → Plane) (n : ℕ),
    (∀i,(univ.image fun e => p e i).card ≤ n) →
    (∀e, Injective (p e)) → (∀e i, ‖p e i - e.val‖ = 1) →
    (∀i,F i ≠ 0 ∧ (F i).totalDegree ≤ D) →
    (∀ e i, eval ![(p e i).re,(p e i).im] (F i) = 0) →
    Q.card ≤ C*(n+1) ∨ ∃ Z : Slice univ p d, Q.card ≤ C*(n+1+Z.marks.card)
end
end Erdos104.ThreePort
