import Submission.IntrinsicEuclideanRay

/-! # Hereditary physical sample tests, independent of the candidate chart

`PointOn` and `RayOn` quantify over subbags and over *all* intrinsic presentations.
Pass their eliminators to any horizontal-prime sampler. Restriction and injective
relabeling do not change the cost; a nonzero per-label common scale does not change
the full ray. In the point tests the target reflection is an affine reparametrization,
not an assertion that the reflected physical cloud agrees with the original one.
-/

namespace Erdos1083.SampleRegular

open MvPolynomial SphericalCoordinates AngularFieldRank

universe v

variable {α β σ τ K : Type*} [Field K]

noncomputable abbrev atIdeal (z : σ → K) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (aeval z : MvPolynomial σ K →ₐ[K] K).toRingHom

noncomputable abbrev hilb {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (s : ℕ) :=
  Module.finrank K ((restrictTotalDegree σ K s).map φ.toLinearMap)

def PointOn (Q : Finset α) (x : α → σ → K) (s : ℕ) : Prop :=
  ∀ U ⊆ Q, ∀ {A : Type v} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
    (∀ i ∈ U, RingHom.ker φ.toRingHom ≤ atIdeal (x i)) → U.card ≤ hilb φ s

def RayOn (Q : Finset α) (x : α → σ → K) (s toll mult : ℕ) : Prop :=
  ∀ U ⊆ Q, ∀ {A : Type v} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
    (∀ i ∈ U, ∀ t : K, RingHom.ker φ.toRingHom ≤ atIdeal (t • x i)) → U.card*toll ≤ mult*hilb φ s

variable {Q : Finset α} {x : α → σ → K} {s L M : ℕ}

/-- Charge a bag in any injectively indexed subfamily of physical labels. Only the
restriction of `f` to `Z` need be injective. Typical map: `Subtype.val : ↥E → _`. -/
theorem PointOn.retag (h : PointOn.{v} Q x s) (f : β → α) (Z : Finset β)
    (hf : Set.InjOn f ↑Z) (hz : ∀ i ∈ Z, f i ∈ Q) : PointOn.{v} Z (x ∘ f) s := by
  classical
  intro U hU A _ _ φ hk
  rw [← Finset.card_image_of_injOn (hf.mono hU)]
  apply h (U.image f) (Finset.image_subset_iff.mpr fun i hi => hz i (hU hi)) φ
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hk i hi

theorem RayOn.retag (h : RayOn.{v} Q x s L M) (f : β → α) (Z : Finset β)
    (hf : Set.InjOn f ↑Z) (hz : ∀ i ∈ Z, f i ∈ Q) : RayOn.{v} Z (x ∘ f) s L M := by
  classical
  intro U hU A _ _ φ hk
  rw [← Finset.card_image_of_injOn (hf.mono hU)]
  apply h (U.image f) (Finset.image_subset_iff.mpr fun i hi => hz i (hU hi)) φ
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hk i hi

theorem PointOn.tags (h : PointOn.{v} Q x s) {U : Finset α} (hU : U ⊆ Q) :
    PointOn.{v} (Finset.univ : Finset U) (fun i => x i.val) s :=
  h.retag _ _ Subtype.val_injective.injOn (fun i _ => hU i.property)

theorem RayOn.tags (h : RayOn.{v} Q x s L M) {U : Finset α} (hU : U ⊆ Q) :
    RayOn.{v} (Finset.univ : Finset U) (fun i => x i.val) s L M :=
  h.retag _ _ Subtype.val_injective.injOn (fun i _ => hU i.property)

/-- The intrinsic support may be normalized by a different nonzero number for each
label. The two halves of one split tuple must use the same number. -/
theorem RayOn.rescale (h : RayOn.{v} Q x s L M) (r : α → K) (hr : ∀ i∈Q, r i ≠ 0) :
    RayOn.{v} Q (fun i => r i • x i) s L M := by
  intro U hU A _ _ φ hk
  apply h U hU φ
  intro i hi t
  simpa only [smul_smul, div_mul_cancel₀ _ (hr i (hU hi))] using hk i hi (t / r i)

private theorem hmono [Finite σ] {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) {s s' : ℕ} (hs : s ≤ s') : hilb φ s ≤ hilb φ s' := by
  apply Submodule.finrank_mono (Submodule.map_mono ?_)
  exact fun _ hg => (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hg).trans hs)

theorem PointOn.mono_degree [Finite σ] (h : PointOn.{v} Q x s) {s' : ℕ} (hs : s ≤ s') :
    PointOn.{v} Q x s' := fun U hU {_} _ _ φ hk => (h U hU φ hk).trans (hmono φ hs)

theorem RayOn.mono [Finite σ] (h : RayOn.{v} Q x s L M) {s' L' M' : ℕ}
    (hs : s ≤ s') (hL : L' ≤ L) (hM : M ≤ M') : RayOn.{v} Q x s' L' M' := by
  intro U hU A _ _ φ hk
  exact ((Nat.mul_le_mul_left _ hL).trans (h U hU φ hk)).trans (Nat.mul_le_mul hM (hmono φ hs))

/-- Change the already complexified point coordinates by any affine reparametrization
having a degree-one polynomial inverse just on the actual labels. -/
theorem PointOn.recover [Finite τ] (h : PointOn.{v} Q x s) (y : α → τ → K)
    (back : σ → MvPolynomial τ K) (deg : ∀ j, (back j).totalDegree ≤ 1)
    (inv : ∀ i∈Q, ∀ j, aeval (y i) (back j) = x i j) : PointOn.{v} Q y s := by
  intro U hU A _ _ φ hk
  have H := h U hU (φ.comp (aeval back)) (fun i hi f hf => ?_)
  · exact H.trans <| Submodule.finrank_mono (fun _ ⟨f,hf,he⟩ =>
      ⟨aeval back f, (mem_restrictTotalDegree _ _ _).mpr ((FiberRank.subst_totalDegree_le back deg f).trans
        ((mem_restrictTotalDegree _ _ _).mp hf)), he⟩)
  · have h0 := (hk i hi) (show aeval back f ∈ RingHom.ker φ.toRingHom from hf)
    have e := comp_aeval back (aeval (R := K) (y i))
    simp only [inv i (hU hi)] at e
    exact RingHom.mem_ker.mpr <| (DFunLike.congr_fun e f).symm.trans (RingHom.mem_ker.mp h0)

/-- Exactly `HouseholderWalls.flip`, but usable on any coefficient field without
importing the incidence machinery. -/
def flip {n : ℕ} (b : Fin (n+1) → K) : Fin (n+1) → K := Fin.cons (-b 0) (Fin.tail b)

/-- Reflect target coordinate zero in an intrinsic target-first point; the source is unchanged. -/
def flipTarget {n : ℕ} (z : Coord (n+1) → K) : Coord (n+1) → K :=
  Sum.elim (flip (z ∘ Sum.inl)) (z ∘ Sum.inr)

theorem PointOn.flip_target {d : ℕ} {y : α → Coord (d+1) → K} (h : PointOn.{v} Q y s) :
    PointOn.{v} Q (fun i => flipTarget (y i)) s := by
  let back : Coord (d+1) → MvPolynomial (Coord (d+1)) K := Sum.elim
    (Fin.cons (-X (.inl (0 : Fin (d+1)))) (fun j => X (.inl j.succ))) (fun i => X (.inr i))
  apply h.recover _ back
  · intro i
    cases i with
    | inr i => simp [back]
    | inl i => cases i using Fin.cases <;> simp [back]
  · intro q _ i
    cases i with
    | inr i => simp [back, flipTarget]
    | inl i => cases i using Fin.cases <;> simp [back, flipTarget, flip, Fin.tail]

@[simp] theorem map_flip {k : Type*} [Field k] (μ : k →+* K) {d : ℕ} (z : Fin (d+1) → k) :
    μ ∘ flip z = flip (μ ∘ z) := by funext i; cases i using Fin.cases <;> simp [flip, Function.comp_def, Fin.tail]

@[simp] theorem map_flipTarget {k : Type*} [Field k] (μ : k →+* K) {d : ℕ} (z : Coord (d+1) → k) :
    μ ∘ flipTarget z = flipTarget (μ ∘ z) := by
  rw [flipTarget, Sum.comp_elim, map_flip]
  rfl

variable {d : ℕ}

/-- Delta selectors on one parent suffice for every subbag. Works directly on
`PointReady`-style packets and on extension coefficients before or after target flips. -/
theorem of_selects {F : Type*} [Field F] [Finite σ] {z : α → σ → F}
    (hz : Selects z Q s) (ρ : F →+* K) : PointOn.{v} Q (fun i => ρ ∘ z i) s := by
  intro U hU A _ _ φ hk
  apply IntrinsicPointRank.card_le_finrank_of_selects (Q := U) (x := z) _ ρ _ hk
  intro i hi
  obtain ⟨f,hd,h1,h0⟩ := hz i (hU hi)
  exact ⟨f,hd,h1,fun j hj hn => h0 j (hU hj) hn⟩

theorem of_deltas {F : Type*} [Field F] [Finite σ] [DecidableEq α] {z : α → σ → F}
    (hz : ∀ i : Q, ∃ f : MvPolynomial σ F, f.totalDegree ≤ s ∧
      ∀ j : Q, eval (z j.val) f = if i.val = j.val then 1 else 0)
    (ρ : F →+* K) : PointOn.{v} Q (fun i => ρ ∘ z i) s := by
  apply of_selects (z := z) _ ρ
  intro i hi
  obtain ⟨f,hd,H⟩ := hz ⟨i,hi⟩
  exact ⟨f,hd,by simpa using H ⟨i,hi⟩, fun j hj hn => by simpa [hn.symm] using H ⟨j,hj⟩⟩

theorem euclidean_points (P : Finset (E d)) (ρ : ℝ →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => ρ ∘ IntrinsicPointRank.euclideanCoord i) (4*distinctDistances P) :=
  fun U hU {_} _ _ φ hk => IntrinsicPointRank.euclidean P U hU ρ φ hk

theorem spherical_points {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P) (ρ : ℝ →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => ρ ∘ IntrinsicPointRank.wittCoord R i) (8*distinctDistances P) :=
  fun U hU {_} _ _ φ hk => IntrinsicPointRank.witt hp hg U hU ρ φ hk

open Classical in
theorem euclidean_rays (p : E d × E d) {Z : Finset (E d × E d)}
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E d)) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => IntrinsicEuclideanRay.dir p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (IntrinsicEuclideanRay.dir p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (k : ℕ) :
    RayOn.{v} Z (fun q => ρ ∘ (IntrinsicPointRank.euclideanCoord q - IntrinsicPointRank.euclideanCoord p))
      (Du+Dv+2*k) k m := by
  intro U hU A _ _ φ hk
  exact (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans
    (IntrinsicEuclideanRay.rank_of_subset p he hne B hB hc hs ht U hU ρ φ hk k)

open Classical in
theorem spherical_rays {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P)
    {Z : Finset (E (d+1) × E (d+1))} (hZ : Z ⊆ P ×ˢ P)
    (he : ∀ q∈Z, dist p.1 q.1 = dist p.2 q.2) (hne : ∀ q ∈ Z, p.1 ≠ q.1)
    (B : Finset (E (d+1))) (hB : ∀ q∈Z, q.1 ∈ B) {m : ℕ}
    (hc : ∀ u, (B.filter (fun x => radial p.1 x = u)).card ≤ m)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.val.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.val.2).ofLp) Dv)
    (ρ : ℝ →+* K) (k : ℕ) :
    RayOn.{v} Z (fun q => ρ ∘ (IntrinsicPointRank.wittCoord R q - IntrinsicPointRank.wittCoord R p))
      (Du+Dv+2*k) k m := by
  intro U hU A _ _ φ hk
  apply (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans
  apply IntrinsicSphereRay.rank_of_subset hp hn hg ha hZ he hne B hB hc hs ht U hU ρ φ _ k
  intro q hq t
  have e : IntrinsicPointRank.rev (pairPoint R q - pairPoint R p) =
      IntrinsicPointRank.wittCoord R q - IntrinsicPointRank.wittCoord R p := by funext i; cases i <;> rfl
  rw [e]
  exact hk q hq t

/-- Widen the multiplier for the ordinary, universal component consumer. The target
ring argument is explicit as in the `PointReg` and `RayReg` interfaces. -/
theorem PointOn.bound (h : PointOn.{v} Q x s) (m : ℕ) (hm : 1 ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, RingHom.ker φ ≤ RingHom.ker (aeval (x i) : MvPolynomial σ K →ₐ[K] K)) →
        U.card ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  exact (h U hU φ hk).trans (Nat.le_mul_of_pos_left _ hm)

theorem RayOn.bound (h : RayOn.{v} Q x s L M) (m : ℕ) (hm : M ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (t • x i) : MvPolynomial σ K →ₐ[K] K)) →
        U.card*L ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  exact (h U hU φ hk).trans (Nat.mul_le_mul_right _ hm)

variable {k : Type*} [Field k]

/-- Use a prechosen source and target constant tuple over `k` (literal `PointReg`
quantifiers). It is enough to identify the tuples on the candidate bag. -/
theorem PointOn.reg {z : α → Coord d → K} (h : PointOn.{v} Q z s) (μ : k →+* K)
    (a b : α → Fin d → k) (match' : ∀ i∈Q, μ ∘ Sum.elim (b i) (a i) = z i)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial (Coord d) K →ₐ[K] A),
      (∀ i∈U, RingHom.ker φ ≤ RingHom.ker (aeval (μ ∘ Sum.elim (b i) (a i)) : MvPolynomial (Coord d) K →ₐ[K] K)) →
        U.card ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  apply h.bound m hm U hU A φ
  intro i hi
  rw [← match' i (hU hi)]
  exact hk i hi

/-- An arbitrary eligible choice of constant directions with the same actual whole
rays as the physical secants. Handles common per-tag normalization/sign *after* any
scalar extension; no `Nonempty Q`, no global parametrization or typeclass tower. -/
theorem RayOn.reg (h : RayOn.{v} Q x s L M) (μ : k →+* K) (u : α → σ → k)
    (match' : ∀ i∈Q, ∃ r : K, r ≠ 0 ∧ μ ∘ u i = r • x i)
    {m : ℕ} (hm : M ≤ m) :
    ∀ U ⊆ Q, ∀ (A : Type v) [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A),
      (∀ i∈U, ∀ t : K, RingHom.ker φ ≤ RingHom.ker (aeval (t • (μ ∘ u i)) : MvPolynomial σ K →ₐ[K] K)) →
        U.card*L ≤ m*hilb φ s := by
  intro U hU A _ _ φ hk
  apply h.bound m hm U hU A φ
  intro i hi t
  obtain ⟨r,hr,he⟩ := match' i (hU hi)
  simpa only [he, smul_smul, div_mul_cancel₀ _ hr] using hk i hi (t/r)

/-- Split constant arrays with the reflected target in `.inl`. Reflect only the
first target coordinate, leaving *all* source coordinates, including source `0`, fixed. -/
private theorem reflected {d : ℕ} {ρ : ℝ →+* k} {μ : k →+* K} (a b : Fin (d+1) → ℝ) :
    μ ∘ Sum.elim (flip (ρ ∘ b)) (ρ ∘ a) =
      flipTarget ((μ.comp ρ) ∘ Sum.elim b a) := by
  funext i
  cases i with
  | inr j => rfl
  | inl j => cases j using Fin.cases <;> simp [flipTarget, flip, Fin.tail, Function.comp_def]

theorem euclidean_root {d : ℕ} (P : Finset (E (d+1))) (ρ : ℝ →+* k) (μ : k →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => μ ∘ Sum.elim (flip (ρ ∘ i.2.ofLp)) (ρ ∘ i.1.ofLp)) (4*distinctDistances P) := by
  have he : (fun i : E (d+1) × E (d+1) => μ ∘ Sum.elim (flip (ρ ∘ i.2.ofLp)) (ρ ∘ i.1.ofLp)) =
      fun i => flipTarget ((μ.comp ρ) ∘ IntrinsicPointRank.euclideanCoord i) := funext fun i => reflected ..
  rw [he]
  exact (euclidean_points P (μ.comp ρ)).flip_target

theorem spherical_root {d : ℕ} {P : Finset (E ((d+1)+1))} (hp : UnitCloud P)
    {R : Frame (d+1)} (hg : Good R P) (ρ : ℝ →+* k) (μ : k →+* K) :
    PointOn.{v} (P ×ˢ P) (fun i => μ ∘ Sum.elim (flip (ρ ∘ (affine R i).2)) (ρ ∘ (affine R i).1))
      (8*distinctDistances P) := by
  have he : (fun i : E ((d+1)+1) × E ((d+1)+1) => μ ∘ Sum.elim (flip (ρ ∘ (affine R i).2))
      (ρ ∘ (affine R i).1)) = fun i => flipTarget ((μ.comp ρ) ∘ IntrinsicPointRank.wittCoord R i) :=
    funext fun i => reflected ..
  rw [he]
  exact (spherical_points hp hg (μ.comp ρ)).flip_target

/-- Deferred order/degree-free re-expression of the `AllValues` tests on an underlying
space as `Marginal` on possibly repeated labels in that finite test cloud. -/
theorem marginal_of_values {F : Type*} [Field F] (g : α → σ → F) (T : Finset α) (f : β → α)
    (hf : ∀ i, f i ∈ T)
    (h : ∀ c : α → F, ∃ p : MvPolynomial σ F, p.totalDegree ≤ s ∧ ∀ a ∈ T, eval (g a) p = c a) :
    Marginal (fun i => g (f i)) s := by
  classical
  intro i
  obtain ⟨p,hD,hp⟩ := h (fun a => if a = f i then (1:F) else 0)
  exact ⟨p, hD, by simpa using hp _ (hf i), fun j hn => by
    have hne : f j ≠ f i := fun he => hn (congrArg g he)
    simpa [hne] using hp _ (hf j)⟩

/-- A physical site may be in a tangent subspace `W`; one full interpolation system
there is enough on *ambient* coordinates. Extend a tangent test by pullback under
the linear orthogonal projection. Index labels in `f` need not be distinct. -/
theorem marginal_tangent {δ : ℕ} {ι : Type*} [Fintype ι] (W : Submodule ℝ (E δ))
    (b : OrthonormalBasis ι ℝ W) (T : Finset W) (f : β → W) (hf : ∀ i, f i ∈ T)
    (h : ∀ c : W → ℝ, ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ s ∧
      ∀ a ∈ T, eval (b.repr a).ofLp p = c a) : Marginal (fun i => ((f i : E δ).ofLp)) s := by
  classical
  let L : (Fin δ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.comp b.repr.toLinearEquiv.toLinearMap).comp
      W.orthogonalProjectionOnto.toLinearMap).comp (WithLp.linearEquiv 2 ℝ (Fin δ → ℝ)).symm.toLinearMap
  let pol (j : ι) := ProjectiveTransport.linearForm ((LinearMap.proj j).comp L)
  have hL (w : W) : L (w : E δ).ofLp = (b.repr w).ofLp := by
    change (b.repr (W.orthogonalProjectionOnto (w:E δ))).ofLp = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  apply marginal_of_values (fun w : W => (w : E δ).ofLp) T f hf
  intro c
  obtain ⟨p,hp,he⟩ := h c
  refine ⟨ProjectiveTransport.subst pol p, (ProjectiveTransport.totalDegree_subst p (e := 1)
    (fun j => ProjectiveTransport.totalDegree_linearForm ((LinearMap.proj j).comp L))).trans (by simpa using hp), ?_⟩
  intro w hw
  rw [ProjectiveTransport.eval_subst]
  have e : (fun j => eval (w : E δ).ofLp (pol j)) = (b.repr w).ofLp := by
    funext j
    simpa [pol] using congrFun (hL w) j
  rw [e, he _ hw]

end Erdos1083.SampleRegular
