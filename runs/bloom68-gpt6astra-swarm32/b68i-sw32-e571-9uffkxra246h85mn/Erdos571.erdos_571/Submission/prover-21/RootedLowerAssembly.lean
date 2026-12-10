import Submission.LowerFromCertificate
import Submission.RootedCopyGerms
import Submission.RootedFiberBound19
import Submission.RootedCopyEquations18

/-! Field extension and rooted-power interfaces for the algebraic lower bound. -/

namespace Erdos571.LowerAssembly31

open MvPolynomial SimpleGraph

/-- Rooted powers preserve absence of isolated vertices when at least one petal is present. -/
theorem power_no_isolated {V I : Type*} (F : SimpleGraph V) (R : Set V)
    [Nonempty I] (hF : ∀ v, ∃ w, F.Adj v w) :
    ∀ v : RootedPower.Vertex R I, ∃ w, (RootedPower.graph F R I).Adj v w := by
  classical
  intro v
  cases v with
  | inl r =>
    obtain ⟨w, hw⟩ := hF r
    let i : I := Classical.choice inferInstance
    refine ⟨RootedPower.inPetal R i w, ?_⟩
    have h := (RootedPower.petalCopy F R i).toHom.map_rel hw
    change (RootedPower.graph F R I).Adj (RootedPower.inPetal R i r) (RootedPower.inPetal R i w) at h
    simpa only [RootedPower.inPetal, dif_pos r.property] using h
  | inr iv =>
    obtain ⟨w, hw⟩ := hF iv.2
    refine ⟨RootedPower.inPetal R iv.1 w, ?_⟩
    have h := (RootedPower.petalCopy F R iv.1).toHom.map_rel hw
    change (RootedPower.graph F R I).Adj (RootedPower.inPetal R iv.1 iv.2)
      (RootedPower.inPetal R iv.1 w) at h
    simpa only [RootedPower.inPetal, dif_neg iv.2.property] using h

/-- Certificate evaluation commutes with embeddings fixing the ground field. -/
theorem eval₂_algHom {k K L Γ : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (c : Γ → K) (Q : MvPolynomial Γ k) :
    eval₂ (algebraMap k L) (φ ∘ c) Q = φ (eval₂ (algebraMap k K) c Q) := by
  have hcomp : φ.toRingHom.comp (algebraMap k K) = algebraMap k L := by
    ext z
    exact φ.commutes z
  change eval₂ (algebraMap k L) (φ.toRingHom ∘ c) Q = φ.toRingHom (eval₂ (algebraMap k K) c Q)
  simpa only [hcomp] using (MvPolynomial.eval₂_comp_left φ.toRingHom (algebraMap k K) c Q).symm

/-- Nonvanishing certificates remain nonzero after a field extension. -/
theorem eval₂_algHom_ne_zero {k K L Γ : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (c : Γ → K) (Q : MvPolynomial Γ k)
    (h : eval₂ (algebraMap k K) c Q ≠ 0) :
    eval₂ (algebraMap k L) (φ ∘ c) Q ≠ 0 := by
  rw [eval₂_algHom]
  intro hzero
  apply h
  apply φ.injective
  simpa using hzero

/-- Every finite field carrying a `ZMod 2`-algebra structure embeds in the same
algebraic closure, respecting the ground field. -/
noncomputable def finiteFieldEmbedding (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] : K →ₐ[ZMod 2] AlgebraicClosure (ZMod 2) := by
  letI : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  letI : Algebra.IsAlgebraic (ZMod 2) K := Algebra.IsAlgebraic.of_finite (ZMod 2) K
  exact IsAlgClosed.lift

/-- The canonical polynomial coefficients realize exactly our algebraic graph. -/
theorem algebraicGraph_realizes {η κ K : Type*} [Finite η] [Field K]
    (d : ℕ) (p : κ → restrictTotalDegree (η ⊕ η) K d) :
    RootedCopyEquations.Realizes (algebraicGraph d p)
      (fun m : BoundedMonomial (η ⊕ η) d => m.val)
      (boundedMultiCoefficientEquiv κ d p) := by
  constructor
  · intro x y
    simp only [algebraicGraph, relationGraph_adj_inl_inr, RootedCopyGerms.value,
      boundedPolynomial_eval_eq_sum, boundedMultiCoefficientEquiv_apply,
      boundedCoefficientEquiv_apply]
  · constructor <;> intro x y <;> simp [algebraicGraph]

/-- A uniform certificate in the fixed algebraic closure excludes sufficiently
large rooted powers in every finite-field algebraic graph. -/
theorem free_rootedPower_of_certificate {V : Type*} [Finite V]
    (F : SimpleGraph V) (R : Set V) (hR : ∃ v, v ∉ R)
    (a b d m t : ℕ)
    (Q : MvPolynomial (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) (ZMod 2))
    (hcertificate : ∀ c : (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) →
        AlgebraicClosure (ZMod 2),
      ∀ r : RootedCopyGerms.RootCoord R (Fin b) → AlgebraicClosure (ZMod 2),
      eval₂ (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) c Q ≠ 0 →
        ¬ Nonempty (Fin m ↪ RootedCopyGerms.copyFiber F R
          (fun z : BoundedMonomial (Fin b ⊕ Fin b) d => z.val) c r))
    (ht : 2 ^ Nat.card V * m ≤ t)
    (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (p : Fin a → restrictTotalDegree (Fin b ⊕ Fin b) K d)
    (hp : eval₂ (algebraMap (ZMod 2) K) (boundedMultiCoefficientEquiv (Fin a) d p) Q ≠ 0) :
    (RootedPower.graph F R (Fin t)).Free (algebraicGraph d p) := by
  classical
  rintro ⟨e⟩
  let r := RootedPower.inducedRootAssignment e
  let rcoord := RootedCopyEquations.rootCoordinates R r
  let c := boundedMultiCoefficientEquiv (Fin a) d p
  let φ := finiteFieldEmbedding K
  have hval : eval₂ (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (φ.toRingHom ∘ c) Q ≠ 0 := by
    change eval₂ (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) (φ ∘ c) Q ≠ 0
    exact eval₂_algHom_ne_zero φ c Q hp
  have hlarge := hcertificate (φ.toRingHom ∘ c) (φ.toRingHom ∘ rcoord) hval
  have hsmall := RootedCopyGerms.no_embedding_of_extension_certificate φ.toRingHom F R
    (fun z : BoundedMonomial (Fin b ⊕ Fin b) d => z.val) c rcoord m hlarge
  have hmap := RootedCopyEquations.no_rootMapEmbedding F (algebraicGraph d p) R r
    (fun z : BoundedMonomial (Fin b ⊕ Fin b) d => z.val) c
    (algebraicGraph_realizes d p) m hsmall
  apply hmap
  exact ⟨(Fin.castLEEmb ht).trans (RootedPower.petalRootMapEmbedding e hR)⟩

/-- The uniform rooted-copy coefficient certificate implies all sufficiently
large rooted powers have the required all-vertex-count extremal lower bound. -/
theorem eventual_lower_of_rooted_certificate {V : Type*} [Finite V]
    (F : SimpleGraph V) (R : Set V) (hR : ∃ v, v ∉ R)
    (hF : ∀ v, ∃ w, F.Adj v w)
    (a b d m : ℕ) (hb : 0 < b) (hab : a ≤ b) (hd : 1 ≤ d)
    (Q : MvPolynomial (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) (ZMod 2))
    (hQ : Q ≠ 0)
    (hcertificate : ∀ c : (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) →
        AlgebraicClosure (ZMod 2),
      ∀ r : RootedCopyGerms.RootCoord R (Fin b) → AlgebraicClosure (ZMod 2),
      eval₂ (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) c Q ≠ 0 →
        ¬ Nonempty (Fin m ↪ RootedCopyGerms.copyFiber F R
          (fun z : BoundedMonomial (Fin b ⊕ Fin b) d => z.val) c r)) :
    ∀ᶠ t : ℕ in Filter.atTop,
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (n : ℝ) ^ ((2 - (a : ℚ) / b : ℚ) : ℝ))
        (fun n : ℕ => (extremalNumber n (RootedPower.graph F R (Fin t)) : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ Nat.card V * m + 1)] with t ht
  have htpos : 0 < t := by omega
  letI : Nonempty (Fin t) := ⟨⟨0, htpos⟩⟩
  apply rat_extremal_lower_of_coefficient_certificate (RootedPower.graph F R (Fin t))
    (power_no_isolated F R hF) a b d hb hab hd Q hQ
  intro K _ _ _ p hp
  exact free_rootedPower_of_certificate F R hR a b d m t Q hcertificate
    (by omega) K p hp

end Erdos571.LowerAssembly31
