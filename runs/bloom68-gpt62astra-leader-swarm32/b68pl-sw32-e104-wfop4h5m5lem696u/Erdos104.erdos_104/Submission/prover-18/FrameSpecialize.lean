import Submission.PairFrame
import Submission.PairedFront
import Submission.SnapshotForms

/-! # Proper-frame specialization for the joint-bilinear-carrier quota

The geometric input `PairFrame.Law` is only about ordinary finite unit circles. A
single ring of regular site coordinates suffices to apply it to a form with any
field coefficients, including forms that do not themselves admit specialization.
-/
open scoped ComplexConjugate
namespace Erdos104.FrameSpecialize
open PairFrame
universe u v

/-- Only the two site coordinates, not the unknown carrier coefficients, must be
    regular and agree with the indicated proper realization. -/
def Snap {K I : Type*} [Field K] (z w : I → K) (p : I → ℂ) : Prop :=
  ∃ S : Subring K, ∃ g : S →+* ℂ, ∀ i, ∃ Z W : S,
    (Z : K) = z i ∧ (W : K) = w i ∧ g Z = p i ∧ g W = conj (p i)

private theorem both {I M : Type*} (p : I → ℂ) (a b : M → I)
    (h : SnapshotForms.Supported (p ∘ Sum.elim a b)) : Supported p a b := by
  rcases h with ⟨q,r,hr,h⟩|⟨x,y,z,hn,h⟩
  · exact Or.inl ⟨q,r,hr,fun e ↦ ⟨h (.inl e),h (.inr e)⟩⟩
  · exact Or.inr ⟨x,y,z,hn,fun e ↦ ⟨h (.inl e),h (.inr e)⟩⟩

/-- One nonzero field carrier on the indicated two roles specializes to one honest
    real circle/line supporting both roles in the same proper chart. -/
theorem specialize {K I M : Type*} [Field K] {z w : I → K} {p : I → ℂ} (s : Snap z w p)
    (a b : M → I) (c : Fin 4 → K) (hc : c ≠ 0)
    (h : ∀ e, PairedFront.quad c (z (a e)) (w (a e)) = 0 ∧ PairedFront.quad c (z (b e)) (w (b e)) = 0) :
    Supported p a b := by
  obtain ⟨S,g,hs⟩ := s
  choose Z W hz hw hp hq using hs
  let j := Sum.elim a b
  obtain ⟨r,hr,h'⟩ := SnapshotForms.specialize_form S.subtype g Subtype.val_injective
    (Z ∘ j) (W ∘ j) c hc (fun i ↦ by
      simp only [Function.comp_apply,Subring.subtype_apply,hz,hw]
      cases i with
      | inl e => exact (h e).1
      | inr e => exact (h e).2)
  apply both p a b
  apply SnapshotForms.support_form _ r hr
  intro i
  simpa only [Function.comp_apply,j,hp,hq] using h' i

/-- Pull back a proper family along an injection of marked circles. -/
def restrict {I M M' : Type*} {p : I → ℂ} {a b : M → I} (P : Realizes p a b)
    (f : M' → M) (hf : Function.Injective f) : Realizes p (a ∘ f) (b ∘ f) :=
  ⟨P.center ∘ f,P.third ∘ f,P.point_inj,P.center_inj.comp hf,
    fun e ↦ P.ab (f e),fun e ↦ P.ac (f e),fun e ↦ P.bc (f e),
    fun e ↦ P.hitA (f e),fun e ↦ P.hitB (f e),fun e ↦ P.hitC (f e)⟩

/-- For a full ordinary proper realization of `E`, *every* nonzero carrier over the
    original field misses all but the asserted subquadratic quota of the true pairs.
    The conclusion is the strict negation of the cardinal bound in the finite producer. -/
theorem quota {m N : ℕ} (law : Law.{u,u} m N) {I : Type u} [Fintype I] {K : Type*} [Field K]
    (E : Finset (I×I)) (z w : I → K) (p : I → ℂ) (s : Snap z w p)
    (P : Realizes p (fun e : E ↦ e.val.1) (fun e : E ↦ e.val.2)) (hn : N ≤ Fintype.card I)
    (c : Fin 4 → K) (hc : c ≠ 0) : m*(PairedFront.hits E z w c).card < (Fintype.card I)^2 := by
  classical
  let H := PairedFront.hits E z w c
  let f (e : H) : E := ⟨e.val,(Finset.mem_filter.mp e.property).1⟩
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (congrArg (fun e : E ↦ e.val) he)
  let W := restrict P f hf
  have hs := specialize s (fun e : H ↦ e.val.1) (fun e : H ↦ e.val.2) c hc
    (fun e ↦ (Finset.mem_filter.mp e.property).2)
  simpa only [Fintype.card_coe] using law _ _ _ W hn hs

/-- The threshold version covers every simple pair set at once. -/
theorem thresholds (cap : ∀m : ℕ, ∃ N, Law.{u,u} m N) (m : ℕ) :
    ∃ N, ∀ {I : Type u} [Fintype I] {K : Type v} [Field K] (E : Finset (I×I)) (z w : I → K)
      (p : I → ℂ), Snap z w p → Realizes p (fun e : E ↦ e.val.1) (fun e : E ↦ e.val.2) →
      N ≤ Fintype.card I → ∀ c : Fin 4 → K, c ≠ 0 → m*(PairedFront.hits E z w c).card < Fintype.card I^2 := by
  obtain ⟨N,hN⟩ := cap m
  exact ⟨N,fun E z w p ↦ quota hN E z w p⟩

/-- Ordinary finite tuple interface used for a snapshot whose three role labels may
    collide between different circles. Only *within-triple* sites must be distinct.
    The roster may be smaller than the supplied large comparison size `n`. -/
theorem complex_sites {m N n : ℕ} (law : Law.{0,v} m N) (hn : N≤n)
    (P : Finset ℂ) (hP : P.card≤n) {M : Type v} [Fintype M] (a b t o : M→ℂ)
    (ho : Function.Injective o) (mem : ∀e, a e∈P ∧ b e∈P ∧ t e∈P)
    (ne : ∀e, a e≠b e ∧ a e≠t e ∧ b e≠t e)
    (unit : ∀e, dist (a e) (o e)=1 ∧ dist (b e) (o e)=1 ∧ dist (t e) (o e)=1)
    (c : Fin 4 → ℂ) (hc : c≠0) (h : ∀e, PairedFront.quad c (a e) (conj (a e))=0 ∧
      PairedFront.quad c (b e) (conj (b e))=0) : m*Fintype.card M < n^2 := by
  obtain ⟨S,hS,hcard⟩ := Infinite.exists_superset_card_eq P n hP
  let A (e : M) : S := ⟨a e,hS (mem e).1⟩
  let B (e : M) : S := ⟨b e,hS (mem e).2.1⟩
  let T (e : M) : S := ⟨t e,hS (mem e).2.2⟩
  let r : Realizes (Subtype.val : S → ℂ) A B :=
    ⟨o,T,Subtype.val_injective,ho,fun e he ↦ (ne e).1 (congrArg Subtype.val he),
      fun e he ↦ (ne e).2.1 (congrArg Subtype.val he),fun e he ↦ (ne e).2.2 (congrArg Subtype.val he),
      fun e ↦ (unit e).1,fun e ↦ (unit e).2.1,fun e ↦ (unit e).2.2⟩
  have ss : Supported (Subtype.val : S → ℂ) A B := by
    apply both
    apply SnapshotForms.support_form _ c hc
    rintro (e|e)
    · exact (h e).1
    · exact (h e).2
  simpa [hcard] using law _ _ _ r (by simpa [hcard] using hn) ss

end Erdos104.FrameSpecialize
