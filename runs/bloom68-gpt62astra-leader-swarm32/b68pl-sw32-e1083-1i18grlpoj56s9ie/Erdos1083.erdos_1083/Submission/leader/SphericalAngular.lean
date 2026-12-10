import Submission.SphericalPhysical
import Submission.AngularFieldRank

/-! # Actual spherical angular rays in the affine split chart

For two congruent directed physical segments on a sphere, the affine chart secant,
after one common scalar normalization, recovers the *two ordinary unit tangent
directions* by a linear map at the red label. This gives a direct patch-selector to
ray-rank interface over arbitrary scalar extensions. It also identifies the angular
rays read in a projective physical site patch.
-/

namespace Erdos1083.SphericalCoordinates

open scoped RealInnerProductSpace BigOperators
open WittStereographic MvPolynomial AngularFieldRank

variable {d : ℕ}

/-- Physical unnormalized sphere tangent direction for a unit pin. -/
noncomputable def residual (p q : E (d+1)) : E (d+1) := q - ⟪p,q⟫ • p

/-- Physical unit sphere-secant tangent at a pin. -/
noncomputable def radial (p q : E (d+1)) : E (d+1) := ‖residual p q‖⁻¹ • residual p q

theorem norm_sq_residual {p q : E (d+1)} (hp : ‖p‖=1) (hq : ‖q‖=1) :
    ‖residual p q‖^2 = 1-⟪p,q⟫^2 := by
  rw [residual, norm_sub_sq_real, real_inner_smul_right, real_inner_comm p q]
  simp [norm_smul, hp, hq]; ring

theorem residual_ne_zero {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {p q : E (d+1)} (ha : p∈P) (hb : q∈P) (hne : p≠q) : residual p q ≠ 0 := by
  intro he
  have hs := norm_sq_residual (hp _ ha) (hp _ hb)
  rw [he, norm_zero, zero_pow (by decide)] at hs
  exact dot_sq_ne_one hp hn ha hb hne (by linarith)

theorem norm_radial {p q : E (d+1)} (h : residual p q ≠ 0) : ‖radial p q‖ = 1 := by
  simp [radial, norm_smul, h]

/-- The polynomial-calculus interface uses sums of squares, not the Euclidean-space norm. -/
theorem radial_sum_sq {p q : E (d+1)} (h : residual p q ≠ 0) : ∑ j, (radial p q j)^2 = 1 := by
  have hs := real_inner_self_eq_norm_sq (radial p q)
  rw [EuclideanSpace.inner_eq_star_dotProduct, norm_radial h] at hs
  simpa [dotProduct,sq] using hs

theorem eq_dot_of_chord {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    ⟪p.1,q.1⟫ = ⟪p.2,q.2⟫ := by
  have hx := norm_sub_sq_real p.1 q.1
  have hy := norm_sub_sq_real p.2 q.2
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
  obtain ⟨h3,h4⟩ := Finset.mem_product.mp hb
  rw [dist_eq_norm,dist_eq_norm] at he
  simp only [hp _ h1, hp _ h2, hp _ h3, hp _ h4] at hx hy
  rw [he] at hx
  linarith

theorem norm_residual_eq {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    ‖residual p.1 q.1‖ = ‖residual p.2 q.2‖ := by
  have h := eq_dot_of_chord hp ha hb he
  have hx := norm_sq_residual (hp _ (Finset.mem_product.mp ha).1) (hp _ (Finset.mem_product.mp hb).1)
  have hy := norm_sq_residual (hp _ (Finset.mem_product.mp ha).2) (hp _ (Finset.mem_product.mp hb).2)
  rw [h] at hx
  nlinarith [norm_nonneg (residual p.1 q.1), norm_nonneg (residual p.2 q.2)]

noncomputable def radialPair (p q : E (d+1) × E (d+1)) : E (d+1) × E (d+1) :=
  (radial p.1 q.1, radial p.2 q.2)

theorem label_radialPair {P : Finset (E (d+1))} (hp : UnitCloud P) (R : Frame d)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    label R (radialPair p q) = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) := by
  apply Prod.ext
  · change frameSplit R _ = _
    simp [label, radialPair, radial, residual]
  · change frameSplit R _ = _
    simp [label, radialPair, radial, residual, eq_dot_of_chord hp ha hb he]
    exact congrArg (fun c : ℝ => c⁻¹ • ((frameSplit R) q.2 - ⟪p.2,q.2⟫ • (frameSplit R) p.2))
      (by simpa [residual, eq_dot_of_chord hp ha hb he] using (norm_residual_eq hp ha hb he).symm)

theorem lift_norm_left_ne_zero {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) :
    dot (B d) (lift (B d) (affine R p)).1 (lift (B d) (affine R p)).1 ≠ 0 := by
  have hw := hg.pair _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp ha).2
  rw [affine, lift_chart _ (label_null hp R ha) hw]
  change dot (B d) ((weight (label R p))⁻¹ • (frameSplit R p.1)) ((weight (label R p))⁻¹ • (frameSplit R p.1)) ≠ 0
  have hf (c : ℝ) (z : ℝ × V d) : dot (B d) (c•z) (c•z) = c^2 * dot (B d) z z := by simp [dot]; ring
  rw [hf, dot_frame, real_inner_self_eq_norm_sq, hp _ (Finset.mem_product.mp ha).1]
  simp [hw]

/-- The common recovery linear map to the original physical homogeneous coordinates.
It is defined at any red spherical label on the chosen affine chart. -/
noncomputable def recover {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) :
    (Coord d → ℝ) →ₗ[ℝ] (V (d+1) × V (d+1)) :=
  let e := angularEquiv (B d) (affine R p) (lift_norm_left_ne_zero hp hg ha)
  let l := (frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))
  ((l.prodCongr l).toLinearMap.comp (angularSpace (B d) (lift (B d) (affine R p))).subtype).comp <|
    e.symm.toLinearMap.comp (pack d).symm.toLinearMap

noncomputable def unitScale (R : Frame d) (p q : E (d+1) × E (d+1)) : ℝ :=
  ‖residual p.1 q.1‖⁻¹ * weight (label R q)

theorem recover_secant {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP)
    (he : dist p.1 q.1 = dist p.2 q.2) :
    recover hp hg ha (unitScale R p q • (pairPoint R q - pairPoint R p)) =
      ((radial p.1 q.1).ofLp, (radial p.2 q.2).ofLp) := by
  let z := affine R p
  let u := label R (radialPair p q)
  have wp := hg.pair _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp ha).2
  have wq := hg.pair _ (Finset.mem_product.mp hb).1 _ (Finset.mem_product.mp hb).2
  have hdot : compactPair (B d) (label R p) (label R q) = 0 := by
    simp [compactPair, label, dot_frame, eq_dot_of_chord hp ha hb he]
  have hu : u ∈ angularSpace (B d) (lift (B d) z) := by
    dsimp only [z, affine]; rw [angularSpace_lift_chart _ (label_null hp R ha) wp]
    rw [show u = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) from label_radialPair hp R ha hb he]
    apply Submodule.smul_mem
    have ht := tangent_of_equal_dot (B d) (p := label R p) (q := label R q)
      (by simp [label, dot_frame, hp _ (Finset.mem_product.mp ha).1])
      (by simp [label, dot_frame, hp _ (Finset.mem_product.mp ha).2]) hdot
    simpa [label, dot_frame] using ht
  let e := angularEquiv (B d) z (lift_norm_left_ne_zero hp hg ha)
  have hmm : e ⟨u,hu⟩ = unitScale R p q • (affine R q - z) := by
    change angularMap z u = _
    rw [show u = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) from label_radialPair hp R ha hb he, map_smul]
    dsimp only [z,affine]
    rw [angularMap_secant wp wq, smul_smul, unitScale]
  have hback : e.symm (unitScale R p q • (affine R q - z)) = ⟨u,hu⟩ := e.symm_apply_eq.mpr hmm.symm
  have hpack : (pack d).symm (unitScale R p q • (pairPoint R q - pairPoint R p)) = unitScale R p q • (affine R q-z) := by
    rw [map_smul,map_sub]; rfl
  change (((frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))).prodCongr
    ((frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))))
      ((e.symm ((pack d).symm _)).val) = _
  rw [hpack,hback]
  simp [u,label,radialPair]

/-- When sites are first represented in a fixed projective patch, their direction differences
are read from actual physical tangent vectors by this *linear*, fixed-pin selector. -/
noncomputable def siteSlope (R : Frame d) (p : E (d+1)) : E (d+1) →ₗ[ℝ] V d :=
  (LinearMap.snd ℝ ℝ (V d)).comp (frameSplit R).toLinearMap -
  ((LinearMap.fst ℝ ℝ (V d)).comp (frameSplit R).toLinearMap).smulRight (site R p)

@[simp] theorem siteSlope_self (R : Frame d) (p : E (d+1)) (h : R p 0 ≠ 0) : siteSlope R p p = 0 := by
  change (fun j : Fin d => R p j.succ) - R p 0 • ((R p 0)⁻¹ • (fun j => R p j.succ)) = 0
  simp [smul_smul, h]

theorem siteSlope_radial (R : Frame d) (p q : E (d+1)) (hp : R p 0 ≠ 0) (hq : R q 0 ≠ 0) :
    siteSlope R p (radial p q) = (‖residual p q‖⁻¹ * R q 0) • (site R q - site R p) := by
  rw [radial, map_smul, show siteSlope R p (residual p q) = siteSlope R p q by
    simp [residual, siteSlope_self R p hp], ← smul_smul]
  congr 1
  change (fun j : Fin d => R q j.succ) - R q 0 • site R p = R q 0 • _
  rw [smul_sub]; congr 1
  simp [site,smul_smul,hq]

/-- Exact polar reconstruction from one dot product, one tangent length and its unit direction.
Valid even at the collapsed poles. -/
theorem reconstruct_radial (p q : E (d+1)) : ‖residual p q‖ • radial p q + ⟪p,q⟫ • p = q := by
  by_cases h : residual p q = 0
  · simpa [radial,h] using (sub_eq_zero.mp h).symm
  · simp [radial, smul_smul, residual, show q - ⟪p,q⟫ • p ≠ 0 from h]

/-- A paired normalized direction over a fixed red label supports at most one blue
endpoint *per physical source point*: radial multiplicities are not multiplied between ends. -/
theorem inj_source_of_same_radial {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q z : E (d+1) × E (d+1)} (hpa : p∈P×ˢP) (hq : q∈P×ˢP) (hz : z∈P×ˢP)
    (he : dist p.1 q.1=dist p.2 q.2) (hf : dist p.1 z.1=dist p.2 z.2)
    (hd : radialPair p q = radialPair p z) (hs : q.1=z.1) : q=z := by
  have hν := congrArg Prod.snd hd
  change radial p.2 q.2 = radial p.2 z.2 at hν
  have hθ := (eq_dot_of_chord hp hpa hq he).symm.trans
    ((congrArg (fun t : E (d+1) => ⟪p.1,t⟫) hs).trans (eq_dot_of_chord hp hpa hz hf))
  have hr := (norm_residual_eq hp hpa hq he).symm.trans
    ((congrArg (fun t : E (d+1) => ‖residual p.1 t‖) hs).trans (norm_residual_eq hp hpa hz hf))
  have hi := reconstruct_radial p.2 q.2
  rw [hν,hθ,hr,reconstruct_radial] at hi
  exact Prod.ext hs hi.symm

/-- Uniform cardinal cost of grouping actual blue labels by unit direction pair. -/
theorem card_le_radial_image {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) {Z : Finset (E (d+1) × E (d+1))}
    (hZ : Z ⊆ P×ˢP) (he : ∀ q∈Z, dist p.1 q.1=dist p.2 q.2)
    (A : Finset (E (d+1))) (hA : ∀ q∈Z, q.1∈A) {M : ℕ}
    (hcap : ∀ u, (A.filter (fun x => radial p.1 x = u)).card ≤ M) :
    Z.card ≤ M*(Z.image (radialPair p)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro u _
  apply le_trans (Finset.card_le_card_of_injOn Prod.fst _ _) (hcap u.1)
  · intro q hq
    have h := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hA _ h.1, congrArg Prod.fst h.2⟩
  · intro q hq z hz hh
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_filter.mp hz
    exact inj_source_of_same_radial hp ha (hZ h1.1) (hZ h2.1) (he _ h1.1) (he _ h2.1) (h1.2.trans h2.2.symm) hh

set_option maxHeartbeats 800000 in
open Classical in
/-- Angular terminal rank for actual retained blue points around a fixed red label, with a
physical line-occupancy bound `M`, in arbitrary extension fields. The finite set `Z` need
not be all neighbors: the component need only own the rays of its own labels. -/
theorem angular_mark_rank {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P) {R : Frame d} (hg : Good R P)
    {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ P×ˢP)
    (he : ∀ q∈Z, dist p.1 q.1=dist p.2 q.2) (hne : ∀ q∈Z, p.1≠q.1)
    (B' : Finset (E (d+1))) (hB : ∀ q∈Z, q.1∈B') {M : ℕ}
    (hcap : ∀ u, (B'.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.1.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.1.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial (Coord d) K, φ f=0 → ∀ q∈Z, ∀ t : ℝ,
      eval (ρ ∘ (t • (pairPoint R q - pairPoint R p))) f=0) (k : ℕ) :
    Z.card*(k+1) ≤ M * Module.finrank K ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let W := Z.image (radialPair p)
  have hchoice (i : W) : ∃ a : Z, radialPair p a = i.1 := by
    obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp i.2; exact ⟨⟨z,hz⟩,heq⟩
  choose a H using hchoice
  let u (i : W) := (radial p.1 (a i).1.1).ofLp
  let v (i : W) := (radial p.2 (a i).1.2).ofLp
  have h1 (i : W) : ((recover hp hg ha) (unitScale R p (a i) • (pairPoint R (a i) - pairPoint R p))).1 = u i :=
    congrArg Prod.fst (recover_secant hp hg ha (hZ (a i).2) (he _ (a i).2))
  have h2 (i : W) : ((recover hp hg ha) (unitScale R p (a i) • (pairPoint R (a i) - pairPoint R p))).2 = v i :=
    congrArg Prod.snd (recover_secant hp hg ha (hZ (a i).2) (he _ (a i).2))
  have hi : Function.Injective (fun i => (u i,v i)) := by
    intro i j heq; apply Subtype.ext; rw [← H i, ← H j]
    exact Prod.ext (WithLp.ofLp_injective _ (congrArg Prod.fst heq)) (WithLp.ofLp_injective _ (congrArg Prod.snd heq))
  have hmarg {y : Z → (Fin (d+1) → ℝ)} {D : ℕ} (h : Marginal y D) : Marginal (fun i : W => y (a i)) D := by
    intro i; obtain ⟨f,hD,hv,h0⟩ := h (a i); exact ⟨f,hD,hv,fun l => h0 (a l)⟩
  let zz (i : W) := pairPoint R (a i) - pairPoint R p
  let c (i : W) := unitScale R p (a i)
  let lu := (LinearMap.fst ℝ (V (d+1)) (V (d+1))).comp (recover hp hg ha)
  let lv := (LinearMap.snd ℝ (V (d+1)) (V (d+1))).comp (recover hp hg ha)
  have hU (i : W) : lu (c i • zz i) = u i := h1 i
  have hV (i : W) : lv (c i • zz i) = v i := h2 i
  have hx (i : W) : ∑ j, (u i j)^2 = 1 := by
    apply radial_sum_sq
    exact residual_ne_zero hp hn (Finset.mem_product.mp ha).1 (Finset.mem_product.mp (hZ (a i).2)).1 (hne _ (a i).2)
  have hsu : Marginal u Du := hmarg (y := fun q : Z => (radial p.1 q.1.1).ofLp) hs
  have hsv : Marginal v Dv := hmarg (y := fun q : Z => (radial p.2 q.1.2).ofLp) ht
  have hr := recovered_rank (ι := W) (σ := Coord d) (τ := Fin (d+1)) (ν := Fin (d+1))
    (K := ℝ) (L := K) (A := A) zz c u v lu lv hU hV hx hi hsu hsv ρ φ
    (fun f hf i t => hk f hf _ (a i).2 t) k
  refine (Nat.mul_le_mul_right _ (card_le_radial_image hp ha hZ he B' hB hcap)).trans ?_
  rw [Nat.mul_assoc]
  simpa [W] using Nat.mul_le_mul_left M hr
end Erdos1083.SphericalCoordinates
