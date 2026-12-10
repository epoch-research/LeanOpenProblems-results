import Submission.BoxEquations
import Submission.ArtinBasis
import Submission.ComponentModel

/-! # Linear-width monomial box for a sparse component of rational seed equations

The box rows are the *given* polynomial constraints, possibly followed by linear
combinations; the conclusion needs no smoothness or reducedness of the fiber. The input can
be the field of a prime selected by frequent ordinary snapshots. The output is a single
finite bank of monomials in the surviving seed coordinates spanning the component field
over the field of a chosen subset of seed parameters.
-/

namespace Erdos104.SeedBox
open MvPolynomial BoxEquations

variable {s k K L E : Type*} [Field k] [Field K] [Field L] [Fintype s]

/-- Evaluation of a monomial whose exponents lie in a specified box. -/
noncomputable def monomial (x : s → K) (d : s → ℕ) (u : (j : s) → Fin (d j + 1)) : K :=
  ∏ i, x i ^ (u i).val

/-- The local preparations suffice, including nonregular isolated roots. -/
theorem bank_of_prepared [Algebra k K] (x : s → K) (T : ℕ) (h : Prepared (F := k) x T) :
    ∃ d : s → ℕ, ∑ i, d i ≤ T ∧ Submodule.span k (Set.range (monomial x d)) = ⊤ := by
  classical
  obtain ⟨hgen,p,hz,hi,hB⟩ := h
  let d (l : s) := ∑ i, degreeOf l (p i)
  refine ⟨d,hB,?_⟩
  have hh := ArtinBasis.box_span_of_local_powers x hgen p hz hi
  apply top_unique
  rw [← hh]
  apply Submodule.span_mono
  rintro z ⟨e,he,rfl⟩
  exact ⟨fun j ↦ ⟨e j,Nat.lt_succ_of_le (he j)⟩, (e.prod_fintype _ (fun j ↦ pow_zero _)).symm⟩

/-- A *bounded width, base-field spanning* monomial box from the actual generic conditions. -/
theorem bank [Algebra k K] [Infinite k] [DecidableEq s] [Fintype E] (x : s → K)
    (hg : IntermediateField.adjoin k (Set.range x) = ⊤) (P : E → MvPolynomial s k)
    (hm : (Ideal.span (Set.range P)).IsMinimalPrime (RingHom.ker (aeval x))) (B M : ℕ)
    (hr : Fintype.card s ≤ (GateJacobian.derivMatrix (algebraMap k K) x P).rank + B)
    (hP : ∀ e, budget (P e) ≤ M) :
    ∃ J : Finset s, IsTranscendenceBasis k (fun j : J ↦ x j) ∧
      ∃ d : {i // i ∉ J} → ℕ, (∑ i, d i) ≤ Fintype.card s * ((B+1)*M) ∧
      Submodule.span (base k (fun j : J ↦ x j)) (Set.range (monomial (fun i : {i // i ∉ J} ↦ x i) d)) = ⊤ := by
  obtain ⟨J,hJ,hh⟩ := prepare x hg P hm B M hr hP
  exact ⟨J,hJ, bank_of_prepared _ _ hh⟩

/-- A nullity bound at one proper snapshot suffices. The generic point need not be a
regular point of any reduced presentation. -/
theorem component_bank [Infinite k] [DecidableEq s] [Fintype E] (P : E → MvPolynomial s k)
    (q : Ideal (MvPolynomial s k)) [q.IsPrime] (hmin : (Ideal.span (Set.range P)).IsMinimalPrime q)
    (σ : k →+* L) (y : s → L) (hspec : q ≤ RingHom.ker (eval₂Hom σ y)) (B M : ℕ)
    (hR : Fintype.card s ≤ (GateJacobian.derivMatrix σ y P).rank + B)
    (hP : ∀ e, budget (P e) ≤ M) :
    let x := ComponentModel.seed q
    ∃ J : Finset s, IsTranscendenceBasis k (fun j : J ↦ x j) ∧
      ∃ d : {i // i ∉ J} → ℕ, (∑ i, d i) ≤ Fintype.card s * ((B+1)*M) ∧
      Submodule.span (base k (fun j : J ↦ x j)) (Set.range (monomial (fun i : {i // i ∉ J} ↦ x i) d)) = ⊤ := by
  let x := ComponentModel.seed q
  apply bank x (ComponentModel.adjoin_seed q) P (by rwa [ComponentModel.generic_ker]) B M _ hP
  let A : Matrix E s (MvPolynomial s k) := fun i j ↦ pderiv j (P i)
  have hker : RingHom.ker (aeval (R := k) x).toRingHom ≤ RingHom.ker (eval₂Hom σ y) :=
    (ComponentModel.generic_ker q).le.trans hspec
  have hh := GateJacobian.rank_specialization (eval₂Hom σ y) (aeval (R := k) x).toRingHom hker A
  exact hR.trans (Nat.add_le_add_right hh _)

open Filter Topology

/-- Direct snapshot-to-component adapter. All discriminants that are only used for
nonvanishing may be tested at the ordinary snapshots. Each member of any designated
family of collapsing, nonzero observables is still transcendental on the resulting
component, simultaneously with one sparse finite bank. -/
theorem snapshots {U Z : Type*} [Infinite k] [DecidableEq s] [Fintype E]
    [IsAlgClosed k] [TopologicalSpace k] [T2Space k] (L : Filter U) (y : U → s → k)
    (P : E → MvPolynomial s k)
    (hI : ∃ᶠ u in L, Ideal.span (Set.range P) ≤ RingHom.ker (eval (y u)))
    (B M : ℕ) (hr : ∀ᶠ u in L, Fintype.card s ≤ (GateJacobian.derivMatrix (RingHom.id k) (y u) P).rank + B)
    (hP : ∀ e, budget (P e) ≤ M) (N D : Z → MvPolynomial s k)
    (hn : ∀ z, ∀ᶠ u in L, eval (y u) (D z) ≠ 0 ∧ eval (y u) (N z) ≠ 0)
    (ht : ∀ z, Tendsto (fun u ↦ eval (y u) (N z) / eval (y u) (D z)) L (𝓝 0)) :
    ∃ q ∈ (Ideal.span (Set.range P)).minimalPrimes, ∃ _ : q.IsPrime,
      (∃ᶠ u in L, q ≤ RingHom.ker (eval (y u))) ∧
      (∀ z, Transcendental k (ComponentModel.genericHom q (N z) / ComponentModel.genericHom q (D z))) ∧
      (let x := ComponentModel.seed q
       ∃ J : Finset s, IsTranscendenceBasis k (fun j : J ↦ x j) ∧ ∃ d : {i // i ∉ J} → ℕ,
       (∑ i, d i) ≤ Fintype.card s * ((B+1)*M) ∧
       Submodule.span (base k (fun j : J ↦ x j)) (Set.range (monomial (fun i : {i // i ∉ J} ↦ x i) d)) = ⊤) := by
  obtain ⟨_,q,hq,hh⟩ := ComponentModel.component L (fun _ ↦ ()) (fun _ ↦ Ideal.span (Set.range P)) y hI
  have hp := hq.isPrime
  have hf := hh.mono (fun _ h ↦ h.2)
  obtain ⟨j,hj,hR⟩ := (hf.and_eventually hr).exists
  exact ⟨q,hq,hp,hf,fun z ↦ ComponentModel.ratio_transcendental y _ _ (hf.and_eventually (hn z))
    (ht z), component_bank P q hq (RingHom.id k) (y j) hj B M hR hP⟩

end Erdos104.SeedBox
