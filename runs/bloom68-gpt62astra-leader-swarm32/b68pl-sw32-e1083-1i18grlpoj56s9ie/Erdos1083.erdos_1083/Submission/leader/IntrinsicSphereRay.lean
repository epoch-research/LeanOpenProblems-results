import Submission.SphericalAngular
import Submission.IntrinsicPointRank

/-! # Rank of a bag of owned spherical rays

A physical match `q = (source, target)` has source-first Witt coordinates `pairPoint R q`.
The presentation `φ` and its kernel, however, use **target first** (`Sum.inl`), source second
(`Sum.inr`). We rename polynomials, not labels, so the multiplicity cost still comes from
just the source row. No algebra structure of `ℝ` on the coefficient field is needed.

`rank_of_subset` separates the physical hypotheses on a parent set of eligible labels from
ownership: a component need own the rays of only its bag `Z`. The single source cap and both
marginal selector degrees pass to every subbag, including the empty bag.
-/

namespace Erdos1083.IntrinsicSphereRay

open MvPolynomial SphericalCoordinates AngularFieldRank

export IntrinsicPointRank (rev)

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Relabeling variables cannot enlarge the degree-filtered image of a presentation. -/
private theorem image_comp_rename_le {σ τ : Type*} (r : σ → τ)
    (φ : MvPolynomial τ K →ₐ[K] A) (D : ℕ) :
    (restrictTotalDegree σ K D).map (φ.comp (rename r)).toLinearMap ≤
      (restrictTotalDegree τ K D).map φ.toLinearMap := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨rename r f, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_rename_le r f).trans ((mem_restrictTotalDegree _ _ _).mp hf)), rfl⟩

/-- A real sample needed by the angular theorem is the sample with scalar `ρ t` of the
owned `K`-ray. Swapping variables carries its evaluation back to the source-first tuple. -/
private theorem eval_swap_zero {σ τ : Type*} (v : σ ⊕ τ → ℝ) (ρ : ℝ →+* K)
    (φ : MvPolynomial (τ ⊕ σ) K →ₐ[K] A)
    (hk : ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev v)) : MvPolynomial (τ ⊕ σ) K →ₐ[K] K).toRingHom)
    (f : MvPolynomial (σ ⊕ τ) K) (hf : (φ.comp (rename Sum.swap)) f = 0) (t : ℝ) :
    eval (ρ ∘ (t • v)) f = 0 := by
  have h := RingHom.mem_ker.mp (hk (ρ t) (show rename Sum.swap f ∈ RingHom.ker φ.toRingHom from
    RingHom.mem_ker.mpr hf))
  change eval (ρ t • (ρ ∘ rev v)) (rename Sum.swap f) = 0 at h
  rw [eval_rename] at h
  have e : (ρ t • (ρ ∘ rev v)) ∘ Sum.swap = ρ ∘ (t • v) := by
    funext i
    cases i <;> simp [Function.comp_def, rev]
  rwa [e] at h

variable {d : ℕ}

open Classical in
/-- Spherical angular rank for literal target-first `K`-ray kernel inclusions. `B` is a
source endpoint row: its signed radial fibers are bounded by `M` (not by a separate cap
at each endpoint). Marginals are on values, so repetitions in either projection are fine. -/
theorem rank {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q ∈ Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q ∈ Z, q.1 ∈ B) {M : ℕ}
    (hcap : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Fin d ⊕ Fin d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev (pairPoint R q - pairPoint R p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  have H := angular_mark_rank hp hn hg ha Z hZ he hne B hB hcap hs ht ρ
    (φ.comp (rename Sum.swap)) (fun f hf q hq t => eval_swap_zero _ ρ φ (hk q hq) f hf t) k
  exact H.trans (Nat.mul_le_mul_left M (Submodule.finrank_mono (image_comp_rename_le Sum.swap φ _)))

/-- Marginal interpolation pulls back along any index map, even a noninjective endpoint
projection. This is useful when the selectors are supplied on separate physical rows. -/
theorem marginal_comp {ι ι' σ F : Type*} [Field F] {x : ι → σ → F} {D : ℕ}
    (h : Marginal x D) (e : ι' → ι) : Marginal (x ∘ e) D := by
  intro i
  obtain ⟨f, hd, h1, h0⟩ := h (e i)
  exact ⟨f, hd, h1, fun j => h0 (e j)⟩

open Classical in
/-- Hereditary caller interface. Supply congruence, noncollapse and angular marginals once
on the eligible labels `Q`, and a single signed radial multiplicity bound on a source row
`B` containing their first projections. For each component supply only its subbag `Z ⊆ Q`,
its actual presentation, and kernel ownership at scalars in `K` for labels in `Z`. -/
theorem rank_of_subset {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Q : Finset (E (d+1) × E (d+1))} (hQ : Q ⊆ P ×ˢ P)
    (he : ∀ q ∈ Q, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Q, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q ∈ Q, q.1 ∈ B) {M : ℕ}
    (hcap : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Q => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Q => (radial p.2 q.val.2).ofLp) Dv)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ Q)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Fin d ⊕ Fin d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ rev (pairPoint R q - pairPoint R p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  let e (q : Z) : Q := ⟨q.val, hZ q.property⟩
  exact rank hp hn hg ha Z (hZ.trans hQ) (fun q h => he q (hZ h)) (fun q h => hne q (hZ h)) B
    (fun q h => hB q (hZ h)) hcap (marginal_comp hs e) (marginal_comp ht e) ρ φ hk k

end Erdos1083.IntrinsicSphereRay
