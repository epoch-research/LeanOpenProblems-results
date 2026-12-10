import Submission.ShiftedSamples

/-! # Raw visible clouds of shifted frame samples

The index map `e` below is arbitrary: use the identity for a family already on a finite
subtype, or the coercion of a finite subbag for a localized charge. Neither a double
`univ` subtype nor a wall-space chart is needed. There is no target flip inside the
projection: that change of input, if used, is made on the physical side.
-/
namespace Erdos1083.FrameCloud
noncomputable section

open MvPolynomial ShiftedSamples
open scoped Matrix

variable {k K H V ι τ Z : Type*} [Field k] [Field K] [Algebra k K]

/-- Raw projection over the frame field, with arbitrary visible and hidden index types. -/
def proj [Fintype H] (M : Matrix V H K) (a : H → k) (b : V → k) : V → K :=
  (algebraMap k K ∘ b) - M *ᵥ (algebraMap k K ∘ a)

/-- Evaluation on the entire formal ray in the visible space. -/
def onRay (w : V → K) : MvPolynomial V K →ₐ[K] Polynomial K :=
  aeval fun i => Polynomial.C (w i) * Polynomial.X

/-- Product over exactly the chosen tags, retaining each whole ray. -/
def rayProduct (g : Z → V → K) : MvPolynomial V K →ₐ[K] (Z → Polynomial K) :=
  AlgHom.pi fun z => onRay (g z)

theorem rayProduct_zero {g : Z → V → K} {f : MvPolynomial V K}
    (hf : ∀ z, onRay (g z) f = 0) : rayProduct g f = 0 := funext hf

theorem eval_smul_of_onRay {w : V → K} {f : MvPolynomial V K}
    (hf : onRay w f = 0) (r : K) : aeval (r • w) f = 0 := by
  have e : (Polynomial.aeval r).comp (onRay w) = aeval (R := K) (r • w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, onRay, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  simpa only [AlgHom.comp_apply, hf, map_zero] using (DFunLike.congr_fun e f).symm

variable [Fintype H]

/-- Light variables do not see the hidden translation. -/
theorem point_visible (M : Matrix V H K) (c : H → k) (a : H → k) (b : V → k) :
    chartPoint M c (algebraMap k K ∘ a) (algebraMap k K ∘ b) ∘ Sum.inl = proj M a b := by
  funext i
  change chartPoint (fun j h => M j h) c _ _ (.inl i) = _
  simp [chartPoint_visible, proj, Matrix.mulVec, dotProduct]

theorem ray_visible (M : Matrix V H K) (c : H → k) (u : V ⊕ H → k) (l : K) :
    chartPoint M c (fun i => algebraMap k K (u (.inr i)) * l) (fun j => algebraMap k K (u (.inl j)) * l) ∘ Sum.inl =
      l • proj M (u ∘ Sum.inr) (u ∘ Sum.inl) := by
  funext i
  change chartPoint (fun j h => M j h) c _ _ (.inl i) = _
  rw [chartPoint_visible]
  simp only [Pi.smul_apply, smul_eq_mul, proj, Pi.sub_apply, Matrix.mulVec, dotProduct, Function.comp_apply]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring

/-- Full point kernel for arbitrary tag maps, in the ordinary matrix notation. -/
theorem points_hker (ders : ι → Derivation k K K) (M : Matrix V H K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) (e : Z → τ) (z : Z) :
    RingHom.ker (BaseSupport.cloud fun q : Z => proj M (a (e q)) (b (e q))) ≤
      ((pointSamples ders M c a b).ideal (e z)).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro p hp
  apply (mem_point_iff ders M c a b (e z) _).mpr
  rw [aeval_rename, point_visible]
  exact congrFun (show BaseSupport.cloud (fun q : Z => proj M (a (e q)) (b (e q))) p = 0 from hp) z

/-- Full ray kernel for arbitrary tag maps. A tag-dependent scaling of the visible direction
is sufficient; no property of a single `K`-valued representative is used in place of a ray. -/
theorem rays_hker [Infinite K] (ders : ι → Derivation k K K) (M : Matrix V H K) (c : H → k)
    (u : τ → V ⊕ H → k) (e : Z → τ) (g : Z → V → K)
    (hg : ∀ z, ∃ r : K, proj M (u (e z) ∘ Sum.inr) (u (e z) ∘ Sum.inl) = r • g z) (z : Z) :
    RingHom.ker (rayProduct g) ≤ ((raySamples ders M c u).ideal (e z)).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro p hp
  apply (mem_ray_iff ders M c u (e z) _).mpr
  intro l
  rw [aeval_rename, ray_visible]
  obtain ⟨r, hr⟩ := hg z
  rw [hr, smul_smul]
  exact eval_smul_of_onRay (congrFun (show rayProduct g p = 0 from hp) z) _

end
end Erdos1083.FrameCloud
