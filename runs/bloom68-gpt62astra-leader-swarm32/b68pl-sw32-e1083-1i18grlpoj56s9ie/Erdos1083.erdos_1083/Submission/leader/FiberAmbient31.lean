import Submission.FiberJet31

/-! # Generic-fiber conormal witnesses in the ambient coordinates

A vertical vector in the function field gives conjugate vectors at every generic sheet. Pull
fiber selectors back to the ambient space over the sheet field; using first jets there avoids
needing a derivative of the inverse slice chart. The result detects a bounded-degree relation
with nonzero dot product with the original vector over the original function field.
-/

namespace Erdos1083.FiberRank

open MvPolynomial

noncomputable section

variable {K E L V σ ν τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [Field E] [Algebra K E] [AddCommGroup V] [Module K V]

/-- The ordinary evaluated gradient paired with a field-valued velocity. -/
def dotGrad [Fintype σ] (x d : σ → L) (f : MvPolynomial σ K) : L :=
  ∑ i, d i * aeval x (pderiv i f)

private lemma dotGrad_X [Fintype σ] (x d : σ → L) (j : σ) : dotGrad (K := K) x d (X j) = d j := by
  classical
  simp [dotGrad, pderiv_X, Pi.single_apply, apply_ite]

private lemma dotGrad_mul [Fintype σ] (x d : σ → L) (p q : MvPolynomial σ K) :
    dotGrad x d (p*q) = aeval x p * dotGrad x d q + aeval x q * dotGrad x d p := by
  simp only [dotGrad, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Explicit identification of the jet map after coefficient extension. -/
theorem firstDeriv_map_eq [Fintype σ] (x d : σ → L) (f : MvPolynomial σ K) :
    firstDeriv x d (map (algebraMap K L) f) = dotGrad x d f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dotGrad]
  | add f g hf hg => simp [dotGrad, mul_add, Finset.sum_add_distrib] at hf hg ⊢; rw [hf, hg]
  | mul_X f j hf =>
    rw [map_mul, map_X, firstDeriv_mul, hf, firstDeriv_X, dotGrad_mul, dotGrad_X,
      aeval_map_algebraMap L]
    simp

theorem embed_aeval (e : E →ₐ[K] L) (x : σ → E) (f : MvPolynomial σ K) :
    e (aeval x f) = aeval (fun i => e (x i)) f := by
  have h : e.comp (aeval x) = aeval (fun i => e (x i)) := by ext; simp
  exact DFunLike.congr_fun h f

theorem embed_dotGrad [Fintype σ] (e : E →ₐ[K] L) (x d : σ → E) (f : MvPolynomial σ K) :
    e (dotGrad x d f) = dotGrad (fun i => e (x i)) (fun i => e (d i)) f := by
  simp only [dotGrad, map_sum, map_mul, embed_aeval]

/-- Generic-fiber Hermite lower bound directly in the ambient polynomial ring. The base
forms must have the same values at all sheets and must be annihilated by the chosen sheet
velocities. A common degree bound on ordinary value selectors is the only interpolation input. -/
theorem choose_of_ambient_jets [Fintype σ] [Fintype τ] [Fintype ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (x d : ι → σ → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hval : ∀ i j, aeval (x i) (b j) = u j) (hvert : ∀ i j, dotGrad (x i) (d i) (b j) = 0)
    (s t : ℕ) (δ : ι → MvPolynomial σ L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ 2*s+1+t → φ f = 0 →
      ∀ i, aeval (x i) f = 0 ∧ dotGrad (x i) (d i) f = 0) :
    2 * Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (2*s+1+t)).map φ) := by
  classical
  let Q := jetMap x d
  let m := mapAlgHom (σ := σ) (Algebra.ofId K L)
  let J := (Q.restrictScalars K).comp m.toLinearMap
  have hJ (f : MvPolynomial σ K) : J f = (fun i => aeval (x i) f, fun i => dotGrad (x i) (d i) f) := by
    apply Prod.ext
    · funext i
      change aeval (x i) (map (algebraMap K L) f) = _
      rw [aeval_map_algebraMap L]
    · funext i
      change firstDeriv (x i) (d i) (map (algebraMap K L) f) = _
      exact firstDeriv_map_eq _ _ _
  have hJb (j f) : J (b j * f) = u j • J f := by
    rw [hJ, hJ]
    apply Prod.ext <;> funext i
    · change aeval (x i) (b j * f) = u j * aeval (x i) f
      rw [map_mul, hval]
    · change dotGrad (x i) (d i) (b j * f) = u j * dotGrad (x i) (d i) f
      rw [dotGrad_mul, hval, hvert, mul_zero, add_zero]
  have hk (f) (hf : totalDegree f ≤ 2*s+1+t) (hz : φ f = 0) : J f = 0 := by
    rw [hJ]
    apply Prod.ext
    · exact funext fun i => (hker f hf hz i).1
    · exact funext fun i => (hker f hf hz i).2
  obtain ⟨e, he, hi⟩ := exists_monomial_frame Q (2*s+1)
    (jetMap_surjective_bounded x d hd s δ hdeg hself hother)
  let v (i) := monomial (e i) (1 : K)
  have hJv (i) : J (v i) = Q (monomial (e i) (1 : L)) := by
    change Q (map (algebraMap K L) (monomial _ 1)) = _
    rw [map_monomial, map_one]
  have hI : LinearIndependent L (fun i => J (v i)) := by simpa only [hJv] using hi
  have hv (i) : (v i).totalDegree ≤ 2*s+1 := (totalDegree_monomial_le _ _).trans (he i)
  have hh := choose_slice_lower_filtered φ J b hb u hu hJb v (2*s+1) t hv hI hk
  simpa only [Fintype.card_fin, Module.finrank_prod, Module.finrank_pi, two_mul] using hh

/-- The ambient jet argument supplies a bounded-degree relation violating some generic
sheet velocity. No assumption is made on those velocities except verticality and nonvanishing. -/
theorem exists_ambient_jet_witness [Fintype σ] [Fintype τ] [Fintype ι] [Nonempty ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (x d : ι → σ → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hval : ∀ i j, aeval (x i) (b j) = u j) (hvert : ∀ i j, dotGrad (x i) (d i) (b j) = 0)
    (s t : ℕ) (δ : ι → MvPolynomial σ L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i, aeval (x i) f = 0)
    (ht : 5 * Fintype.card τ * (2*s+1+Fintype.card τ) ≤ t)
    (hupper : Module.finrank K ((restrictTotalDegree σ K (2*s+1+t)).map φ) ≤
      Fintype.card ι * (Fintype.card τ + (2*s+1+t)).choose (2*s+1+t)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ 2*s+1+t ∧ φ f = 0 ∧
      ∃ i, dotGrad (x i) (d i) f ≠ 0 := by
  classical
  by_contra! hn
  have hL := choose_of_ambient_jets φ x d hd b hb u hu hval hvert s t δ hdeg hself hother
    (fun f hf h i => ⟨hker f h i, hn f hf h i⟩)
  have hq := four_alternatives_le (Fintype.card τ) (2*s+1) t (Fintype.card ι) (Fintype.card ι) ht
    (by simpa only [two_mul] using hL.trans hupper)
  have := Fintype.card_pos (α := ι)
  omega

/-- Pull back value selectors along any affine-linear map that agrees with the fiber coordinates
at the finitely many marked sheets. This works with arbitrary sheet-field coefficients. -/
theorem pullback_selectors (x : ι → σ → L) (p : ι → ν → L) (y : ν → MvPolynomial σ L)
    (hy : ∀ j, (y j).totalDegree ≤ 1) (hp : ∀ i j, aeval (x i) (y j) = p i j)
    (s : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (p i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (p j) (δ i) = 0) :
    ∃ e : ι → MvPolynomial σ L, (∀ i, (e i).totalDegree ≤ s) ∧
      (∀ i, aeval (x i) (e i) = 1) ∧ (∀ i j, i ≠ j → aeval (x j) (e i) = 0) := by
  have he (i) (f : MvPolynomial ν L) : aeval (x i) (aeval y f) = aeval (p i) f := by
    change aeval (x i) (bind₁ y f) = _
    simp only [aeval_bind₁, hp]
  exact ⟨fun i => aeval y (δ i), fun i => (subst_totalDegree_le y hy _).trans (hdeg i),
    fun i => (he _ _).trans (hself i), fun i j hij => (he _ _).trans (hother i j hij)⟩

/-- End-to-end nonzero vertical-velocity witness. `x` is the generic point of a component
with field `E`, `e` are its embeddings into the common fiber field `L`, the transverse
fiber coordinates `p i` admit ordinary selectors (e.g. from an isolated-root theorem),
and the ordinary Hilbert function obeys its sharp upper bound. The `dotGrad` conclusion
is definitionally the same as `Erdos1083.VerticalFrameCut.jet`.

No separability or independent/surjective chart hypotheses remain implicit here: they enter
through the given family of embeddings, its size in the upper bound, and the fiber selectors. -/
theorem exists_conjugate_jet_relation [Fintype σ] [Fintype τ] [Fintype ι] [Nonempty ι]
    (x d : σ → E) (e : ι → E →ₐ[K] L) (hd : d ≠ 0)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hval : ∀ i j, e i (aeval x (b j)) = u j) (hvert : ∀ j, dotGrad x d (b j) = 0)
    (p : ι → ν → L) (y : ν → MvPolynomial σ L) (hy : ∀ j, (y j).totalDegree ≤ 1)
    (hp : ∀ i j, aeval (fun m => e i (x m)) (y j) = p i j)
    (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (p i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (p j) (δ i) = 0)
    (ht : 5 * Fintype.card τ * (2*s+1+Fintype.card τ) ≤ t)
    (hupper : Module.finrank K ((restrictTotalDegree σ K (2*s+1+t)).map (aeval x).toLinearMap) ≤
      Fintype.card ι * (Fintype.card τ + (2*s+1+t)).choose (2*s+1+t)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ 2*s+1+t ∧ aeval x f = 0 ∧ dotGrad x d f ≠ 0 := by
  classical
  let z (i : ι) := fun m => e i (x m)
  let v (i : ι) := fun m => e i (d m)
  have hv (i : ι) : ∃ j, v i j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    exact ⟨j, fun h => hj ((e i).injective (h.trans (map_zero (e i)).symm))⟩
  have hval' (i j) : aeval (z i) (b j) = u j := (embed_aeval (e i) x _).symm.trans (hval i j)
  have hvert' (i j) : dotGrad (z i) (v i) (b j) = 0 := by
    rw [← embed_dotGrad (e i) x d, hvert, map_zero]
  have hk (f : MvPolynomial σ K) (hf : (aeval x).toLinearMap f = 0) (i : ι) : aeval (z i) f = 0 := by
    change aeval x f = 0 at hf
    rw [← embed_aeval (e i), hf, map_zero]
  obtain ⟨Δ, hΔ, hself', hother'⟩ := pullback_selectors z p y hy hp s δ hdeg hself hother
  obtain ⟨f, hf, hzero, i, hj⟩ := exists_ambient_jet_witness (aeval x).toLinearMap z v hv
    b hb u hu hval' hvert' s t Δ hΔ hself' hother' hk ht hupper
  refine ⟨f, hf, hzero, fun h => hj ?_⟩
  rw [← embed_dotGrad (e i) x d, h, map_zero]

end
end Erdos1083.FiberRank

#print axioms Erdos1083.FiberRank.exists_conjugate_jet_relation
