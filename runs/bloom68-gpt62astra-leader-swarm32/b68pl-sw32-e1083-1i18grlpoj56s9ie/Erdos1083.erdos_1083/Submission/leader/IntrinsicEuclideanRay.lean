import Submission.IntrinsicSphereRay

/-! # Intrinsic sample rank on Euclidean endpoint rays

A blue label is an ordered pair of actual endpoints of segments of the same positive
length issued from the two red pins. Dividing both differences by the common length
yields unit directions, so on any fiber of the two directions a blue label is determined
by its source site. This keeps just one multiplicity in the intrinsic Hilbert lower bound.
-/

namespace Erdos1083.IntrinsicEuclideanRay

open MvPolynomial SphericalCoordinates AngularFieldRank IntrinsicPointRank
open scoped RealInnerProductSpace

variable {d : ℕ}

noncomputable abbrev dir (p q : E d) : E d := ‖q - p‖⁻¹ • (q - p)

private noncomputable abbrev dirs (p q : E d × E d) := (dir p.1 q.1, dir p.2 q.2)

private theorem norm_eq {p q : E d × E d} (h : dist p.1 q.1 = dist p.2 q.2) :
    ‖q.1 - p.1‖ = ‖q.2 - p.2‖ := by simpa only [← dist_eq_norm, dist_comm] using h

private theorem reconstruct (p q : E d) : ‖q - p‖ • dir p q = q - p := by
  by_cases h : q = p
  · simp [h]
  · simp [dir, smul_smul, sub_ne_zero.mpr h]

private theorem dir_sum_sq {p q : E d} (h : p ≠ q) : ∑ j, (dir p q j)^2 = 1 := by
  have hnorm : ‖dir p q‖ = 1 := by simp [dir, norm_smul, sub_ne_zero.mpr h.symm]
  have hs := real_inner_self_eq_norm_sq (dir p q)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hnorm] at hs
  simpa [dotProduct, sq] using hs

open Classical in
private theorem mass (p : E d × E d) (Z : Finset (E d × E d))
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) (M : ℕ)
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M) :
    Z.card ≤ M * (Z.image (dirs p)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro u _
  apply le_trans (Finset.card_le_card_of_injOn Prod.fst _ _) (hc u.1)
  · intro q hq
    have h := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB _ h.1, congrArg Prod.fst h.2⟩
  · intro q hq z hz h1
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    have hν : dir p.2 q.2 = dir p.2 z.2 := congrArg Prod.snd (hq'.trans hz'.symm)
    have hlength : ‖q.2-p.2‖ = ‖z.2-p.2‖ := by rw [← norm_eq (he q hq), ← norm_eq (he z hz), h1]
    exact Prod.ext h1 <| sub_left_inj.mp <| (reconstruct p.2 q.2).symm.trans (by rw [hlength,hν,reconstruct])

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

open Classical in
/-- Target coordinates in `Sum.inl`, source in `Sum.inr`. The only ownership premise
is that the kernel of the actual intrinsic presentation vanishes on the full ray of the
labels in the charged bag. `B` is a source row, with no assumptions on repeated target
dir values except the corresponding marginal polynomial tests. -/
theorem rank (p : E d × E d) (Z : Finset (E d × E d))
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {M : ℕ}
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ (euclideanCoord q - euclideanCoord p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let W := Z.image (dirs p)
  have hchoice (i : W) : ∃ a : Z, dirs p a = i.1 := by
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp i.property
    exact ⟨⟨a,ha⟩,e⟩
  choose a ha using hchoice
  let ζ (i : W) := euclideanCoord (a i) - euclideanCoord p
  let c (i : W) := ‖(a i).val.1 - p.1‖⁻¹
  let u (i : W) := (dir p.1 (a i).val.1).ofLp
  let v (i : W) := (dir p.2 (a i).val.2).ofLp
  let U : (Coord d → ℝ) →ₗ[ℝ] V d := LinearMap.pi fun i => LinearMap.proj (.inr i)
  let V' : (Coord d → ℝ) →ₗ[ℝ] V d := LinearMap.pi fun j => LinearMap.proj (.inl j)
  have hU (i : W) : U (c i • ζ i) = u i := rfl
  have hV (i : W) : V' (c i • ζ i) = v i := by
    dsimp only [c]
    rw [norm_eq (he _ (a i).2)]
    rfl
  have hi : Function.Injective (fun i => (u i,v i)) := by
    intro i j eq
    apply Subtype.ext
    rw [← ha i, ← ha j]
    exact Prod.ext (WithLp.ofLp_injective _ (congrArg Prod.fst eq)) (WithLp.ofLp_injective _ (congrArg Prod.snd eq))
  have hK (f : MvPolynomial (Coord d) K) (hf : φ f = 0) (i : W) (t : ℝ) : eval (ρ ∘ (t • ζ i)) f = 0 := by
    have h := RingHom.mem_ker.mp <| hk _ (a i).property (ρ t) (RingHom.mem_ker.mpr hf)
    have eq : ρ ∘ (t • ζ i) = ρ t • (ρ ∘ (euclideanCoord (a i) - euclideanCoord p)) := by
      ext j
      simp [Function.comp_def, ζ]
    rw [eq]
    exact h
  have H := recovered_rank (ι := W) (σ := Coord d) (K := ℝ) ζ c u v U V' hU hV
    (fun i => dir_sum_sq (hne _ (a i).property)) hi (IntrinsicSphereRay.marginal_comp hs a)
    (IntrinsicSphereRay.marginal_comp ht a) ρ φ hK k
  refine (Nat.mul_le_mul_right _ (mass p Z he B hB M hc)).trans ?_
  rw [Nat.mul_assoc]
  simpa only [Fintype.card_coe] using Nat.mul_le_mul_left M H

open Classical in
/-- Hereditary version: eligibility, line fibers and marginals are imposed once on
all candidates `Q`. Only evaluations on the rays of the actual `Z ⊆ Q` are needed. -/
theorem rank_of_subset (p : E d × E d) {Q : Finset (E d × E d)}
    (he : ∀ q∈Q, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Q, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Q, q.1 ∈ B) {M : ℕ}
    (hc : ∀ u, (B.filter (fun x => dir p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Q => (dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Q => (dir p.2 q.val.2).ofLp) Dv)
    (Z : Finset (E d × E d)) (hZ : Z ⊆ Q)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ q ∈ Z, ∀ c : K, RingHom.ker φ.toRingHom ≤ RingHom.ker
      (aeval (c • (ρ ∘ (euclideanCoord q - euclideanCoord p))) : MvPolynomial (Coord d) K →ₐ[K] K).toRingHom)
    (k : ℕ) : Z.card * (k+1) ≤ M * Module.finrank K
      ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  let e (q : Z) : Q := ⟨q.val, hZ q.property⟩
  exact rank p Z (fun q h => he q (hZ h)) (fun q h => hne q (hZ h)) B (fun q h => hB q (hZ h)) hc
    (IntrinsicSphereRay.marginal_comp hs e) (IntrinsicSphereRay.marginal_comp ht e) ρ φ hk k

end Erdos1083.IntrinsicEuclideanRay
