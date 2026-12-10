import Submission.CloudInputs
import Submission.SampleRegular

/-! # Literal intrinsic regularity inputs for the signed translated chart

The `regular` tests below are on the original labels, not their projection under a
particular matrix. Points reflect the first target coordinate. Rays use no point
reflection; the intrinsic tuple can be the raw blue-minus-red secant itself.
-/

namespace Erdos1083.PhysicalCloudInputs

open SampleRegular SphericalCoordinates CloudCharge MvPolynomial AngularFieldRank
open scoped Matrix

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ} {ι : Type*}

local notation "μ" => algebraMap k K

/-- Source/target arrays over `k` need agree with physical arrays only on the bag. -/
theorem point {Q : Finset ι} {x : ι → Coord d → K} {s m : ℕ} (h : PointOn.{0} Q x s)
    (a b : ι → Fin d → k) (hx : ∀ i∈Q, μ ∘ Sum.elim (b i) (a i) = x i) (hm : 1 ≤ m) :
    PointReg (K := K) Q a b s m := h.reg μ a b hx hm

/-- Normalized or unnormalized paired rays, one common nonzero scale per tag. -/
theorem ray {Q : Finset ι} {x : ι → Coord d → K} {s D M m : ℕ} (h : RayOn.{0} Q x s D M)
    (u : ι → Coord d → k) (hx : ∀ i∈Q, ∃ r : K, r ≠ 0 ∧ μ ∘ u i = r • x i) (hm : M ≤ m) :
    RayReg (K := K) Q u s D m := h.reg μ u hx hm

theorem euclidean_root_reg {d : ℕ} (P : Finset (E (d+1))) (ρ : ℝ →+* k) {m : ℕ} (hm : 1 ≤ m) :
    PointReg (K := K) (P ×ˢ P) (fun i => ρ ∘ i.1.ofLp) (fun i => flip (ρ ∘ i.2.ofLp))
      (4 * distinctDistances P) m := (euclidean_root P ρ μ).bound m hm

theorem spherical_root_reg {d : ℕ} {P : Finset (E ((d+1)+1))} (hp : UnitCloud P)
    {R : Frame (d+1)} (hg : Good R P) (ρ : ℝ →+* k) {m : ℕ} (hm : 1 ≤ m) :
    PointReg (K := K) (P ×ˢ P) (fun i => ρ ∘ (affine R i).1) (fun i => flip (ρ ∘ (affine R i).2))
      (8 * distinctDistances P) m := (spherical_root hp hg ρ μ).bound m hm

/-- A raw intrinsic direction, after mapping constants. No normalization or sign change. -/
def secant (a b : ι → Fin d → k) (p q : ι) : Coord d → k := Sum.elim (b q - b p) (a q - a p)

/-- Both coordinates of `secant` are unchanged by recovering then projecting, for
any matrix over the frame field (the visible ray multiplier is exactly `1`). -/
theorem secant_visible (M : Matrix (Fin d) (Fin d) K) (a b : ι → Fin d → k) (p q : ι) :
    (μ ∘ secant a b p q ∘ Sum.inl) - M *ᵥ (μ ∘ secant a b p q ∘ Sum.inr) =
      ((μ ∘ b q) - (μ ∘ b p)) - M *ᵥ ((μ ∘ a q) - (μ ∘ a p)) := by
  have e (x y : Fin d → k) : μ ∘ (x-y) = (μ ∘ x) - μ ∘ y := funext fun i => map_sub μ _ _
  change (μ ∘ (b q - b p)) - M *ᵥ (μ ∘ (a q - a p)) = _
  rw [e, e]

open Classical in
theorem euclidean_ray_reg (p : E d × E d) {Z : Finset (E d × E d)}
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => IntrinsicEuclideanRay.dir p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* k) (L : ℕ) : RayReg (K := K) Z (secant (fun i => ρ ∘ i.1.ofLp) (fun i => ρ ∘ i.2.ofLp) p)
      (Du+Dv+2*L) L m := by
  apply ray (euclidean_rays p he hne B hB hc hs ht ((algebraMap k K).comp ρ) L) _ _ le_rfl
  intro q _
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i
  cases i <;> simp [secant, IntrinsicPointRank.euclideanCoord, Function.comp_def]

open Classical in
theorem spherical_ray_reg {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Z : Finset (E (d+1) × E (d+1))} (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* k) (L : ℕ) : RayReg (K := K) Z (secant (fun i => ρ ∘ (affine R i).1) (fun i => ρ ∘ (affine R i).2) p)
      (Du+Dv+2*L) L m := by
  apply ray (spherical_rays hp hn hg ha hZ he hne B hB hc hs ht ((algebraMap k K).comp ρ) L) _ _ le_rfl
  intro q _
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i
  cases i <;> simp [secant, IntrinsicPointRank.wittCoord, Function.comp_def]

/-- Restrict/reindex canonical inputs. In particular one can tag the restricted set by
its subtype with no empty-set choice and no growth of the multiplier. -/
theorem point_retag {Q : Finset ι} {a b : ι → Fin d → k} {s m : ℕ} (h : PointReg (K := K) Q a b s m)
    {ι' : Type*} (f : ι' → ι) (Z : Finset ι') (hinj : Set.InjOn f ↑Z) (hz : ∀ i ∈ Z, f i ∈ Q) :
    PointReg (K := K) Z (a ∘ f) (b ∘ f) s m := by
  classical
  intro U hU A _ _ φ hk
  rw [← Finset.card_image_of_injOn (hinj.mono hU)]
  apply h (U.image f) (Finset.image_subset_iff.mpr fun i hi => hz i (hU hi)) A φ
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hk i hi

theorem ray_retag {Q : Finset ι} {u : ι → Coord d → k} {s D m : ℕ} (h : RayReg (K := K) Q u s D m)
    {ι' : Type*} (f : ι' → ι) (Z : Finset ι') (hinj : Set.InjOn f ↑Z) (hz : ∀ i ∈ Z, f i ∈ Q) :
    RayReg (K := K) Z (u ∘ f) s D m := by
  classical
  intro U hU A _ _ φ hk
  rw [← Finset.card_image_of_injOn (hinj.mono hU)]
  apply h (U.image f) (Finset.image_subset_iff.mpr fun i hi => hz i (hU hi)) A φ
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hk i hi

theorem ray_scale {Q : Finset ι} {u : ι → Coord d → k} {s D m : ℕ} (h : RayReg (K := K) Q u s D m)
    (r : ι → k) (hr : ∀ i∈Q, r i ≠ 0) : RayReg (K := K) Q (fun i => r i • u i) s D m := by
  intro U hU A _ _ φ hk
  apply h U hU A φ
  intro i hi t
  have e : μ ∘ (r i • u i) = (μ (r i)) • (μ ∘ u i) := by
    funext j; simp [Function.comp_def]
  simpa only [e, smul_smul, div_mul_cancel₀ _ ((map_ne_zero μ).mpr (hr i (hU hi)))] using hk i hi (t / μ (r i))

end Erdos1083.PhysicalCloudInputs
