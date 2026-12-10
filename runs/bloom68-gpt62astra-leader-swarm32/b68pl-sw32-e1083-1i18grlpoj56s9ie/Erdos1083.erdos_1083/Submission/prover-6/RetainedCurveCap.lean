import Submission.ArcPlane
import Submission.ReducedUnion
import Submission.FiberAmbient31
import Submission.DistanceEstimateImports
import Submission.OrdinaryCutFamily31

/-! # Retained Curve Cap and its supporting estimates -/

section File_NormalizedPlaneModel
/-  # The plane-model interface instantiated with the norm witness of a finite projection. -/
namespace Erdos1083.NormField
theorem FiniteProjection.exists_plane_model {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    {d : ℕ} [NeZero d] (x : Fin d → L) (c : Fin 1 → Fin d → k)
    (hx : base k x = ⊤) (hp : FiniteProjection c x) :
    ∃ b : k, let u := ∑ j : Fin d, algebraMap k L b ^ j.val * x j
      let y := linParam c x
      let F := base k y
      IntermediateField.adjoin F ({u} : Set L) = ⊤ ∧
        Nonempty (PlaneModel.Model (k := k) x (y 0) u (Module.finrank F L)) :=
  PlaneModel.model_of_curve_normalization x (linParam c x) hx hp.basis.1 hp.finite
    hp.exists_norm_polynomial
end Erdos1083.NormField
end File_NormalizedPlaneModel

section File_ModelArcData
/-  # From a plane model to regular physical curve arcs -/
namespace Erdos1083.ModelArcData
open ArcTopology ArcPlane MvPolynomial Module Set
open scoped BigOperators
noncomputable section
abbrev Space := Fin 3 → ℝ
abbrev SpacePoly := MvPolynomial (Fin 3) ℝ
abbrev Rows := Fin 2 → Fin 3 → ℝ
variable {F : Type*} [Field F] [Algebra ℝ F]
def generic (ℓ : Rows) (x : Fin 3 → F) (i : Fin 2) : F :=
  ∑ j, algebraMap ℝ F (ℓ i j) * x j
def project (ℓ : Rows) (q : Space) : Plane := (generic ℓ q 0, generic ℓ q 1)
def lift (f : Poly) (N : Fin 3 → Poly) (z : Plane) : Space :=
  fun j ↦ ev (N j) z / ev (dy f) z
abbrev vec (z : Plane) : Fin 2 → ℝ := ![z.1,z.2]
lemma vec_injective : Function.Injective vec := fun _ _ h ↦
  Prod.ext (congrFun h 0) (congrFun h 1)
lemma vec_project (ℓ : Rows) (q : Space) : vec (project ℓ q) = generic ℓ q := by
  funext i
  fin_cases i <;> rfl
lemma aeval_vec (z : Plane) (p : Poly) : aeval (vec z) p = ev p z := rfl
def row (ℓ : Rows) (i : Fin 2) : SpacePoly := ∑ j, C (ℓ i j) * X j
lemma aeval_row (ℓ : Rows) (x : Fin 3 → F) (i : Fin 2) :
    aeval x (row ℓ i) = generic ℓ x i := by simp [row, generic]
def pull (ℓ : Rows) : Poly →ₐ[ℝ] SpacePoly := aeval (row ℓ)
lemma aeval_pull (ℓ : Rows) (x : Fin 3 → F) (p : Poly) :
    aeval x (pull ℓ p) = aeval (generic ℓ x) p := by
  simp only [pull, comp_aeval_apply, aeval_row]
lemma aeval_pull_real (ℓ : Rows) (q : Space) (p : Poly) :
    aeval q (pull ℓ p) = ev p (project ℓ q) := by
  rw [aeval_pull, ← vec_project, aeval_vec]
lemma row_degree (ℓ : Rows) (i : Fin 2) : (row ℓ i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa using totalDegree_mul (C (ℓ i j) : SpacePoly) (X j)
lemma pull_degree (ℓ : Rows) (p : Poly) : (pull ℓ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pull, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans <|
    (Nat.mul_le_mul_left (m i) (row_degree ℓ i)).trans_eq (Nat.mul_one _)).trans (le_totalDegree hm)
lemma plane_image_le (ℓ : Rows) (x : Fin 3 → F) (D : ℕ) :
    (restrictTotalDegree (Fin 2) ℝ D).map (aeval (generic ℓ x)).toLinearMap ≤
      (restrictTotalDegree (Fin 3) ℝ D).map (aeval x).toLinearMap := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨pull ℓ p, (mem_restrictTotalDegree _ _ _).mpr <|
    (pull_degree ℓ p).trans ((mem_restrictTotalDegree _ _ _).mp hp), aeval_pull ℓ x p⟩
lemma plane_rank_le (ℓ : Rows) (x : Fin 3 → F) (D : ℕ) :
    finrank ℝ ((restrictTotalDegree (Fin 2) ℝ D).map (aeval (generic ℓ x)).toLinearMap) ≤
      finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (aeval x).toLinearMap) :=
  Submodule.finrank_mono (plane_image_le ℓ x D)
abbrev OnCurve (x : Fin 3 → F) (q : Space) : Prop :=
  RingHom.ker (aeval (R := ℝ) x) ≤ RingHom.ker (aeval q)
variable {x : Fin 3 → F} {ℓ : Rows} {f : Poly} {N : Fin 3 → Poly}
lemma plane_ker_le {v : Fin 2 → F}
    (hker : RingHom.ker (aeval v) = Ideal.span {f}) {z : Plane} (hz : z ∈ Z f) :
    RingHom.ker (aeval (R := ℝ) v) ≤ RingHom.ker (aeval (vec z)) := by
  rw [hker]
  exact Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 hz))
lemma project_mem (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    {q : Space} (hq : OnCurve x q) : project ℓ q ∈ Z f := by
  have h : f ∈ RingHom.ker (aeval (generic ℓ x)) := hker ▸ Ideal.subset_span (Set.mem_singleton _)
  change ev f (project ℓ q) = 0
  rw [← aeval_pull_real]
  apply hq (show pull ℓ f ∈ RingHom.ker (aeval x) from ?_)
  exact RingHom.mem_ker.mpr ((aeval_pull _ _ _).trans (RingHom.mem_ker.mp h))
lemma numerator_project
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {q : Space} (hq : OnCurve x q) (i : Fin 3) :
    ev (N i) (project ℓ q) = q i * ev (dy f) (project ℓ q) := by
  have h : pull ℓ (N i) - X i * pull ℓ (dy f) ∈ RingHom.ker (aeval x) :=
    RingHom.mem_ker.mpr (by simp only [map_sub, map_mul, aeval_X, aeval_pull, hN, sub_self])
  have hs := RingHom.mem_ker.mp (hq h)
  simpa only [map_sub, map_mul, aeval_X, aeval_pull_real, sub_eq_zero] using hs
lemma lift_project
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {q : Space} (hq : OnCurve x q) (hD : ev (dy f) (project ℓ q) ≠ 0) :
    lift f N (project ℓ q) = q := by
  funext i
  exact (div_eq_iff hD).2 (numerator_project hN hq i)
lemma lift_onCurve (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {z : Plane} (hz : z ∈ Z f) (hD : ev (dy f) z ≠ 0) : OnCurve x (lift f N z) := by
  intro p hp
  have h := PlaneModel.lift_relation hker hN (vec z) hz hD p 0
    ((RingHom.mem_ker.mp hp).trans (map_zero _).symm)
  exact RingHom.mem_ker.mpr (h.trans (map_zero _))
lemma project_lift (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {z : Plane} (hz : z ∈ Z f) (hD : ev (dy f) z ≠ 0) : project ℓ (lift f N z) = z := by
  apply vec_injective
  rw [vec_project]
  funext i
  have h := PlaneModel.lift_relation hker hN (vec z) hz hD (row ℓ i) (X i)
    ((aeval_row _ _ _).trans (aeval_X _ _).symm)
  exact (aeval_row _ _ _).symm.trans (h.trans (aeval_X _ _))
lemma lift_continuousOn (f : Poly) (N : Fin 3 → Poly) {s : Set Plane}
    (hD : ∀ z ∈ s, ev (dy f) z ≠ 0) : ContinuousOn (lift f N) s := by
  apply continuousOn_pi.mpr
  intro i
  exact (ev_smooth (N i) (n := 1)).continuous.continuousOn.div
    (ev_smooth (dy f) (n := 1)).continuous.continuousOn hD
lemma arc_continuousOn {S : Finset Plane} (C : Family f S) (N : Fin 3 → Poly) (w : C.walls) :
    ContinuousOn (fun t ↦ lift f N (t, C.graph w t)) (Icc w.val.1 (C.point w).1) :=
  (lift_continuousOn f N (s := {z | ev (dy f) z ≠ 0}) (fun _ h ↦ h)).comp
    (continuousOn_id.prodMk (C.cont w)) (C.regular w)
abbrev HilbertBound (x : Fin 3 → F) (e : ℕ) : Prop := ∀ d,
  finrank ℝ ((restrictTotalDegree (Fin 3) ℝ d).map (aeval x).toLinearMap) ≤ e * (d + 1)
variable {e : ℕ}
lemma plane_zero_budget (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (H : HilbertBound x e) (p : Poly) (hp : aeval (generic ℓ x) p ≠ 0) (Y : Finset Plane)
    (hY : ∀ z ∈ Y, z ∈ Z f ∧ ev p z = 0) : Y.card ≤ e * p.totalDegree := by
  classical
  let W := Y.image vec
  have hW (w : Fin 2 → ℝ) (hw : w ∈ W) :
      RingHom.ker (aeval (R := ℝ) (generic ℓ x)) ≤ RingHom.ker (aeval w) ∧ aeval w p = 0 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨plane_ker_le hker (hY z hz).1, (hY z hz).2⟩
  have h := BezoutCut.card_curve_zeros (aeval (generic ℓ x)) W (fun w hw ↦ (hW w hw).1)
    (fun d ↦ (plane_rank_le ℓ x d).trans (H d)) p hp (fun w hw ↦ (hW w hw).2)
  rwa [show W.card = Y.card from Finset.card_image_of_injective _ vec_injective, Nat.mul_comm] at h
lemma nonlinear {v : Fin 2 → F} (hker : RingHom.ker (aeval v) = Ideal.span {f})
    (hdeg : 2 ≤ f.totalDegree) (m k : ℝ) : aeval v (X 1 - (C m * X 0 + C k)) ≠ 0 := by
  intro h
  let p : Poly := X 1 - (C m * X 0 + C k)
  have hdvd : f ∣ p := Ideal.mem_span_singleton.mp (hker ▸ (RingHom.mem_ker.mpr h : p ∈ RingHom.ker (aeval v)))
  have hne : p ≠ 0 := by
    intro h₀
    have hval : ev p (0, k+1) = 1 := by simp [p]
    simp [h₀, ev] at hval
  have hle : p.totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    refine max_le (by simp) ((totalDegree_add _ _).trans (max_le ?_ (by simp)))
    simpa using totalDegree_mul (C m : Poly) (X 0)
  have := totalDegree_le_of_dvd_of_isDomain hdvd hne
  omega
lemma singular_card (hD : aeval (generic ℓ x) (dy f) ≠ 0) (H : HilbertBound x e)
    (W : Finset Space) (hW : ∀ q ∈ W, OnCurve x q)
    (hzero : ∀ q ∈ W, ev (dy f) (project ℓ q) = 0) : W.card ≤ e * f.totalDegree := by
  have hd := (pull_degree ℓ (dy f)).trans (totalDegree_partial_le f 1)
  have hcut := BezoutCut.card_curve_zeros (aeval x) W hW H (pull ℓ (dy f))
    (by rwa [aeval_pull]) (fun q hq ↦ (aeval_pull_real _ _ _).trans (hzero q hq))
  exact hcut.trans ((Nat.mul_le_mul_right e hd).trans_eq (Nat.mul_comm _ _))
def regularSites (ℓ : Rows) (f : Poly) (Q : Finset Space) : Finset Space :=
  Q.filter fun q ↦ ev (dy f) (project ℓ q) ≠ 0
lemma mem_regularSites {Q : Finset Space} {q : Space} :
    q ∈ regularSites ℓ f Q ↔ q ∈ Q ∧ ev (dy f) (project ℓ q) ≠ 0 := Finset.mem_filter
lemma card_le_regularSites_add (hD : aeval (generic ℓ x) (dy f) ≠ 0) (H : HilbertBound x e)
    (Q : Finset Space) (hQ : ∀ q ∈ Q, OnCurve x q) :
    Q.card ≤ (regularSites ℓ f Q).card + e * f.totalDegree := by
  classical
  let B := Q.filter fun q ↦ ev (dy f) (project ℓ q) = 0
  have hB := singular_card hD H B (fun q hq ↦ hQ q (Finset.mem_filter.mp hq).1)
    (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q ↦ ev (dy f) (project ℓ q) = 0)
  change B.card + (regularSites ℓ f Q).card = Q.card at hsplit
  omega
theorem exists_family (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    (hD : aeval (generic ℓ x) (dy f) ≠ 0) (hdeg : 2 ≤ f.totalDegree) (H : HilbertBound x e)
    (Q : Finset Space) (hQ : ∀ q ∈ Q, OnCurve x q) :
    ∃ Qgood ⊆ Q, ∃ C : Family f (Qgood.image (project ℓ)),
      Q.card ≤ Qgood.card + e * f.totalDegree ∧
      C.bad.card ≤ 4 * e * f.totalDegree ∧ C.walls.card ≤ e * (8 * f.totalDegree + 2) ∧
      (∀ q ∈ Qgood, project ℓ q ∈ Z f ∧ ev (dy f) (project ℓ q) ≠ 0 ∧ lift f N (project ℓ q) = q) ∧
      (∀ z ∈ Z f, ev (dy f) z ≠ 0 → project ℓ (lift f N z) = z ∧ OnCurve x (lift f N z)) ∧
      (∀ w : C.walls, ContinuousOn (fun t ↦ lift f N (t, C.graph w t)) (Icc w.val.1 (C.point w).1)) := by
  classical
  let G := regularSites ℓ f Q
  have hs : G ⊆ Q := fun q hq ↦ (mem_regularSites.mp hq).1
  have hG (q : Space) (hq : q ∈ G) : project ℓ q ∈ Z f ∧ ev (dy f) (project ℓ q) ≠ 0 ∧
      lift f N (project ℓ q) = q :=
    ⟨project_mem hker (hQ q (hs hq)), (mem_regularSites.mp hq).2,
      lift_project hN (hQ q (hs hq)) (mem_regularSites.mp hq).2⟩
  have hcard := card_le_regularSites_add hD H Q hQ
  obtain ⟨C, hbad, hwalls⟩ := ArcPlane.exists_family_of_model (fun p ↦ aeval (generic ℓ x) p = 0)
    (fun _ hp _ hz ↦ RingHom.mem_ker.mp (plane_ker_le hker hz (RingHom.mem_ker.mpr hp)))
    (plane_zero_budget hker H) hD (nonlinear hker hdeg) (G.image (project ℓ)) (by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact (hG q hq).1)
  exact ⟨G, hs, C, hcard, hbad, hwalls, hG,
    fun _ hz hd ↦ ⟨project_lift hker hN hz hd, lift_onCurve hker hN hz hd⟩, arc_continuousOn C N⟩
end
end Erdos1083.ModelArcData
end File_ModelArcData

section File_RealNormalizedCurve
/-  # A real prime space curve as input to the physical arc interface -/
namespace Erdos1083.RealNormalizedCurve
open Module MvPolynomial NormField ModelArcData ArcPlane
noncomputable section
abbrev FirstRows := Fin 1 → Fin 3 → ℝ
abbrev QuotientBound (I : Ideal SpacePoly) (e : ℕ) : Prop := ∀ D,
  finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (Ideal.Quotient.mkₐ ℝ I).toLinearMap) ≤ e * (D + 1)
abbrev realSites (I : Ideal SpacePoly) : Set Space := {q | I ≤ RingHom.ker (aeval q)}
variable (I : Ideal SpacePoly) [I.IsPrime]
omit [I.IsPrime] in
theorem ker_fracCoord : RingHom.ker (aeval (R := ℝ) (fracCoord ℝ I)) = I := by
  ext p
  exact fracCoord_eval_eq_zero ℝ I p
theorem onCurve_iff (q : Space) : OnCurve (fracCoord ℝ I) q ↔ q ∈ realSites I := by
  change (RingHom.ker (aeval (fracCoord ℝ I)) ≤ RingHom.ker (aeval q)) ↔ I ≤ RingHom.ker (aeval q)
  rw [ker_fracCoord]
omit [I.IsPrime] in
theorem finrank_fracCoord (D : ℕ) :
    finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (aeval (fracCoord ℝ I)).toLinearMap) =
      finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (Ideal.Quotient.mkₐ ℝ I).toLinearMap) := by
  have h := (BezoutCut.hilb_ker_eq (aeval (fracCoord ℝ I) : SpacePoly →ₐ[ℝ] funcField ℝ I) D).symm
  rw [ker_fracCoord] at h
  exact h
theorem hilbertBound_fracCoord {e : ℕ} (hH : QuotientBound I e) : HilbertBound (fracCoord ℝ I) e :=
  fun D ↦ (finrank_fracCoord I D).le.trans (hH D)
abbrev firstField (c : FirstRows) := base ℝ (linParam c (fracCoord ℝ I))
abbrev projectionDegree (c : FirstRows) : ℕ := finrank (firstField I c) (funcField ℝ I)
theorem exists_finite_projection (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1) :
    ∃ c : FirstRows, FiniteProjection c (fracCoord ℝ I) := by
  obtain ⟨r, _, c, hc⟩ := exists_simultaneous_primes (fun _ : Unit ↦ I) (fun _ _ ↦ rfl)
  have hp := hc ()
  let A := SpacePoly ⧸ I
  let L := funcField ℝ I
  have hdim : r = (Algebra.trdeg ℝ L).toNat := by
    simpa using congrArg Cardinal.toNat hp.basis.lift_cardinalMk_eq_trdeg
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  have hfrac : Algebra.trdeg ℝ A = Algebra.trdeg ℝ L := by
    simpa only [trdeg_eq_zero (R := A) (A := L), add_zero] using trdeg_add_eq ℝ A (A := L)
  have hr : r = 1 := hdim.trans ((congrArg Cardinal.toNat hfrac.symm).trans hd)
  subst hr
  exact ⟨c, hp⟩
private lemma slope_le {a b s : ℕ} (h : ∀ n, a * (n+1) ≤ b * (n+s+1)) : a ≤ b := by
  by_contra! ha
  have := (Nat.mul_le_mul_right (b*s+1) (show b+1 ≤ a from ha)).trans (h (b*s))
  nlinarith
theorem projectionDegree_bounds {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    {e : ℕ} (hH : QuotientBound I e) : 0 < projectionDegree I c ∧ projectionDegree I c ≤ e := by
  have : FiniteDimensional (firstField I c) (funcField ℝ I) := hp.finite
  refine ⟨finrank_pos, ?_⟩
  obtain ⟨s, hs⟩ := FiniteProjection.shifted_lower ℝ I hp
  apply slope_le (s := s)
  intro n
  exact (by simpa only [Nat.choose_one_right] using hs n :
    projectionDegree I c * (n+1) ≤ finrank ℝ ((restrictTotalDegree (Fin 3) ℝ (n+s)).map
      (Ideal.Quotient.mkₐ ℝ I).toLinearMap)).trans (hH (n+s))
theorem affine_coords_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) :
    ∀ i, ∃ a b : ℝ, fracCoord ℝ I i = algebraMap ℝ (funcField ℝ I) a *
      linParam c (fracCoord ℝ I) 0 + algebraMap ℝ (funcField ℝ I) b := by
  let y := linParam c (fracCoord ℝ I)
  let F := firstField I c
  let t : F := ⟨y 0, IntermediateField.subset_adjoin ℝ _ ⟨0, rfl⟩⟩
  have : FiniteDimensional F (funcField ℝ I) := hp.finite
  apply PlaneModel.affine_of_degree_one (k := ℝ) t (fracCoord ℝ I) h1
  intro i
  obtain ⟨q, hq, hd⟩ := hp.exists_norm_polynomial (X i)
  have hparam : (aeval (fun _ : Fin 1 ↦ t) : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] F) = polyHom ℝ y := by
    apply MvPolynomial.algHom_ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [polyHom, t]
  exact ⟨q, by simpa only [totalDegree_X, mul_one] using hd, by
    rw [hparam]; simpa only [aeval_X] using hq⟩
theorem affine_sites_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) : ∃ A B : Space, ∀ q ∈ realSites I, ∀ i,
      q i = A i * linParam c q 0 + B i := by
  choose A B hAB using affine_coords_of_degree_one I hp h1
  let T : SpacePoly := linParam c X 0
  have hT {L : Type} [Field L] [Algebra ℝ L] (y : Fin 3 → L) : aeval y T = linParam c y 0 := by
    simp [T, linParam]
  refine ⟨A, B, ?_⟩
  intro q hq i
  let p : SpacePoly := X i - (C (A i) * T + C (B i))
  have hpi : p ∈ I := (fracCoord_eval_eq_zero ℝ I p).mp (by
    simpa only [p, map_sub, map_add, map_mul, aeval_X, aeval_C, hT (fracCoord ℝ I), sub_eq_zero] using hAB i)
  simpa only [p, map_sub, map_add, map_mul, aeval_X, aeval_C, hT q, sub_eq_zero,
    Algebra.algebraMap_self_apply] using (RingHom.mem_ker.mp (hq hpi) : aeval q p = 0)
theorem collinear_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) : Collinear ℝ (realSites I) := by
  obtain ⟨A, B, H⟩ := affine_sites_of_degree_one I hp h1
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨B, A, ?_⟩
  intro q hq
  refine ⟨linParam c q 0, ?_⟩
  funext i
  change q i = linParam c q 0 * A i + B i
  rw [H q hq i, mul_comm (A i)]
abbrev firstRow (ℓ : Rows) : FirstRows := fun _ ↦ ℓ 0
private abbrev pairedRows (c : FirstRows) (b : ℝ) : Rows := ![c 0, fun j ↦ b ^ j.val]
private lemma firstRow_pairedRows (c : FirstRows) (b : ℝ) : firstRow (pairedRows c b) = c := by
  funext i
  exact congrArg c (Subsingleton.elim 0 i)
private lemma generic_pairedRows {L : Type*} [Field L] [Algebra ℝ L] (c : FirstRows) (b : ℝ) (x : Fin 3 → L) :
    generic (pairedRows c b) x = ![linParam c x 0, ∑ j : Fin 3, algebraMap ℝ L b ^ j.val * x j] := by
  funext i
  fin_cases i <;> simp [generic, pairedRows, linParam, Algebra.smul_def]
structure NormalizedRows (e : ℕ) (ℓ : Rows) : Prop where
  finiteProjection : FiniteProjection (firstRow ℓ) (fracCoord ℝ I)
  degree_pos : 0 < projectionDegree I (firstRow ℓ)
  degree_le : projectionDegree I (firstRow ℓ) ≤ e
  primitive : IntermediateField.adjoin (firstField I (firstRow ℓ))
    ({generic ℓ (fracCoord ℝ I) 1} : Set (funcField ℝ I)) = ⊤
structure NonlinearModel {L : Type*} [Field L] [Algebra ℝ L] (x : Fin 3 → L) (ℓ : Rows)
    (e : ℕ) (f : Poly) (N : Fin 3 → Poly) : Prop where
  two_le_degree : 2 ≤ f.totalDegree
  degree_le : f.totalDegree ≤ 2 * e
  numer_le : ∀ i, (N i).totalDegree ≤ 2 * e
  irreducible : Irreducible f
  kernel : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f}
  zero_eqn : aeval (generic ℓ x) f = 0
  regular : aeval (generic ℓ x) (dy f) ≠ 0
  reconstruct : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f)
theorem complete_projection {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    {e : ℕ} (hH : QuotientBound I e) :
    ∃ ℓ : Rows, firstRow ℓ = c ∧ NormalizedRows I e ℓ ∧ (Collinear ℝ (realSites I) ∨
      ∃ (f : Poly) (N : Fin 3 → Poly), NonlinearModel (fracCoord ℝ I) ℓ e f N) := by
  let x := fracCoord ℝ I
  obtain ⟨hpos, hle⟩ := projectionDegree_bounds I hp hH
  obtain ⟨b, hu, ⟨M⟩⟩ := hp.exists_plane_model x c (fracCoord_gen ℝ I)
  have hf := firstRow_pairedRows c b
  have hv := generic_pairedRows c b x
  refine ⟨pairedRows c b, hf, ⟨hf.symm ▸ hp, hf.symm ▸ hpos, hf.symm ▸ hle, ?_⟩, ?_⟩
  · change IntermediateField.adjoin (firstField I (firstRow (pairedRows c b))) {generic (pairedRows c b) x 1} = ⊤
    rw [hf, hv]
    exact hu
  · by_cases h1 : projectionDegree I c = 1
    · exact Or.inl (collinear_of_degree_one I hp h1)
    · have h2 : 2 ≤ projectionDegree I c := by omega
      have h2e := Nat.mul_le_mul_left 2 hle
      right
      refine ⟨M.eqn, M.numer, h2.trans M.le_degree, M.degree_le.trans h2e,
        fun i ↦ (M.numer_le i).trans h2e, M.irreducible, ?_, ?_, ?_, ?_⟩
      · simpa only [← hv] using M.kernel
      · simpa only [← hv] using M.zero_eqn
      · simpa only [← hv] using M.regular
      · simpa only [← hv] using M.reconstruct
theorem of_prime (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1)
    {e : ℕ} (hH : QuotientBound I e) :
    RingHom.ker (aeval (R := ℝ) (fracCoord ℝ I)) = I ∧ HilbertBound (fracCoord ℝ I) e ∧
    ∃ ℓ : Rows, NormalizedRows I e ℓ ∧ (Collinear ℝ (realSites I) ∨
      ∃ (f : Poly) (N : Fin 3 → Poly), NonlinearModel (fracCoord ℝ I) ℓ e f N) := by
  obtain ⟨c, hp⟩ := exists_finite_projection I hd
  obtain ⟨ℓ, _, hs, hc⟩ := complete_projection I hp hH
  exact ⟨ker_fracCoord I, hilbertBound_fracCoord I hH, ℓ, hs, hc⟩
end
end Erdos1083.RealNormalizedCurve
end File_RealNormalizedCurve

section File_GraphSites
/-  # Finite physical sites on regular plane graphs -/
namespace Erdos1083.GraphSites
open ArcTopology ArcPlane CurvePalette Set
open scoped BigOperators
noncomputable section
variable {f : Poly} {S : Finset Plane}
def siteTimes (C : Family f S) (w : C.walls) : Finset ℝ :=
  (S.image Prod.fst).filter fun t ↦ t ∈ Icc w.val.1 (C.point w).1 ∧
    (t, C.graph w t) ∉ C.bad ∧ (t, C.graph w t) ∈ S
lemma mem_siteTimes {C : Family f S} {w : C.walls} {t : ℝ} :
    t ∈ siteTimes C w ↔ t ∈ Icc w.val.1 (C.point w).1 ∧
      (t, C.graph w t) ∉ C.bad ∧ (t, C.graph w t) ∈ S := by
  constructor
  · exact fun h ↦ (Finset.mem_filter.mp h).2
  · exact fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst h.2.2, h⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def liftedArcs (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) : Arcs C.walls E where
  strips := Finset.univ
  domain := fun w ↦ Icc w.val.1 (C.point w).1
  site := siteTimes C
  point := fun w t ↦ lift (t, C.graph w t)
  ord := fun _ _ ↦ ordConnected_Icc
  inside := fun _ _ _ ht ↦ (mem_siteTimes.mp ht).1
  joint := by
    intro a _ b _ u hu v hv he
    have h := (hr _ (C.trace a u hu) (C.regular a u hu)).symm.trans <|
      (congrArg project he).trans (hr _ (C.trace b v hv) (C.regular b v hv))
    have huv : u = v := congrArg Prod.fst h
    subst v
    exact ⟨C.disjoint a b u hu hv (congrArg Prod.snd h), rfl⟩
lemma sample_mem {Q : Finset E} {project : E →ₗ[ℝ] Plane} {lift : Plane → E}
    (C : Family f (Q.image project)) (hQ : ∀ q ∈ Q, lift (project q) = q)
    {w : C.walls} {t : ℝ} (ht : t ∈ siteTimes C w) : lift (t, C.graph w t) ∈ Q := by
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (mem_siteTimes.mp ht).2.2
  rwa [← he, hQ q hq]
lemma carrier_subset (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) :
    (liftedArcs project lift C hr).carrier ⊆ lift '' {z | z ∈ Z f ∧ ev (dy f) z ≠ 0} := by
  rintro _ ⟨w, _, t, ht, rfl⟩
  exact ⟨(t, C.graph w t), ⟨C.trace w t ht, C.regular w t ht⟩, rfl⟩
private lemma projected_line (project : E →ₗ[ℝ] Plane) {p q r : E}
    (hne : (project p).1 ≠ (project q).1) (hc : Collinear ℝ ({p, q, r} : Set E)) :
    ∃ m k : ℝ, (project p).2 = m * (project p).1 + k ∧
      (project q).2 = m * (project q).1 + k ∧ (project r).2 = m * (project r).1 + k := by
  have hpq : p ≠ q := fun h ↦ hne (congrArg (fun x ↦ (project x).1) h)
  have hh := hc.mem_affineSpan_of_mem_of_ne (p₃ := r) (by simp) (by simp) (by simp) hpq
  obtain ⟨c, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hh
  have h := (project.toAffineMap.apply_lineMap p q c).symm.trans (congrArg project he)
  have hx : c * ((project q).1 - (project p).1) + (project p).1 = (project r).1 := congrArg Prod.fst h
  have hy : c * ((project q).2 - (project p).2) + (project p).2 = (project r).2 := congrArg Prod.snd h
  let m := ((project q).2 - (project p).2) / ((project q).1 - (project p).1)
  have hm : m * ((project q).1 - (project p).1) = (project q).2 - (project p).2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  refine ⟨m, (project p).2 - m * (project p).1, by ring, ?_, ?_⟩
  · linarith only [hm]
  · rw [← hy, ← hm, ← hx]
    ring
private lemma no_line (C : Family f S) (w : C.walls) {a b c m k : ℝ}
    (ha : a ∈ Icc w.val.1 (C.point w).1) (hb : b ∈ Icc w.val.1 (C.point w).1)
    (hc : c ∈ Icc w.val.1 (C.point w).1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : C.graph w a = m * a + k) (eb : C.graph w b = m * b + k)
    (ec : C.graph w c = m * c + k) : False := by
  have N (x y z : ℝ) := C.noncollinear w x y z m k
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact N a b c ha.1 ab bc hc.2 ea eb ec
    · rcases lt_or_gt_of_ne hac with ac | ca
      · exact N a c b ha.1 ac cb hb.2 ea ec eb
      · exact N c a b hc.1 ca ab hb.2 ec ea eb
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact N b a c hb.1 ba ac hc.2 eb ea ec
    · rcases lt_or_gt_of_ne hbc with bc | cb
      · exact N b c a hb.1 bc ca ha.2 eb ec ea
      · exact N c b a hc.1 cb ba ha.2 ec eb ea
lemma lift_not_collinear (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) (w : C.walls) {a b c : ℝ}
    (ha : a ∈ Icc w.val.1 (C.point w).1) (hb : b ∈ Icc w.val.1 (C.point w).1)
    (hc : c ∈ Icc w.val.1 (C.point w).1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({lift (a, C.graph w a), lift (b, C.graph w b), lift (c, C.graph w c)} : Set E) := by
  intro h
  have pa := hr _ (C.trace w a ha) (C.regular w a ha)
  have pb := hr _ (C.trace w b hb) (C.regular w b hb)
  have pc := hr _ (C.trace w c hc) (C.regular w c hc)
  have hne : (project (lift (a, C.graph w a))).1 ≠ (project (lift (b, C.graph w b))).1 := by
    rwa [pa, pb]
  obtain ⟨m, k, ea, eb, ec⟩ := projected_line project hne h
  rw [pa] at ea
  rw [pb] at eb
  rw [pc] at ec
  exact no_line C w ha hb hc hab hac hbc ea eb ec
lemma card_le_bad_add_sites (C : Family f S) :
    S.card ≤ C.bad.card + ∑ w : C.walls, (siteTimes C w).card := by
  classical
  let Tag := ↥C.bad ⊕ (Σ w : C.walls, ↥(siteTimes C w))
  let read : Tag → Plane := Sum.elim Subtype.val fun s ↦ (s.2.val, C.graph s.1 s.2.val)
  have tag (z : S) : ∃ b : Tag, read b = z.val := by
    by_cases hz : z.val ∈ C.bad
    · exact ⟨Sum.inl ⟨z.val, hz⟩, rfl⟩
    · obtain ⟨w, hi, hg⟩ := C.cover z.val z.property hz
      have he : (z.val.1, C.graph w z.val.1) = z.val := Prod.ext rfl hg
      have ht : z.val.1 ∈ siteTimes C w := mem_siteTimes.mpr
        ⟨Ioc_subset_Icc_self hi, by rwa [he], by rw [he]; exact z.property⟩
      exact ⟨Sum.inr ⟨w, ⟨z.val.1, ht⟩⟩, he⟩
  let encode (z : S) : Tag := (tag z).choose
  have decode (z : S) : read (encode z) = z.val := (tag z).choose_spec
  have hinj : Function.Injective encode := fun a b he ↦ Subtype.ext
    ((decode a).symm.trans ((congrArg read he).trans (decode b)))
  simpa only [Tag, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe] using
    Fintype.card_le_of_injective encode hinj
structure Properties (Q : Finset E) (project : E →ₗ[ℝ] Plane) (lift : Plane → E)
    (C : Family f (Q.image project)) (D : Arcs C.walls E) : Prop where
  strips_eq : D.strips = Finset.univ
  domain_eq : ∀ w, D.domain w = Icc w.val.1 (C.point w).1
  point_eq : ∀ w t, D.point w t = lift (t, C.graph w t)
  site_iff : ∀ w t, t ∈ D.site w ↔ t ∈ Icc w.val.1 (C.point w).1 ∧
    (t, C.graph w t) ∉ C.bad ∧ ∃ q ∈ Q, project q = (t, C.graph w t)
  hc : ∀ w ∈ D.strips, ContinuousOn (D.point w) (D.domain w)
  hs : ∀ w ∈ D.strips, ∀ t ∈ D.site w, D.point w t ∈ Q
  hn : ∀ w ∈ D.strips, ∀ t ∈ D.site w, ∀ u ∈ D.site w, ∀ v ∈ D.site w, t ≠ u → t ≠ v → u ≠ v →
    ¬ Collinear ℝ ({D.point w t, D.point w u, D.point w v} : Set E)
  hjoint : ∀ a ∈ D.strips, ∀ b ∈ D.strips, ∀ u ∈ D.domain a, ∀ v ∈ D.domain b,
    D.point a u = D.point b v → a = b ∧ u = v
  carrier_subset : D.carrier ⊆ lift '' {z | z ∈ Z f ∧ ev (dy f) z ≠ 0}
  strips_card : D.strips.card = C.walls.card
  count : Q.card ≤ C.bad.card + ∑ w ∈ D.strips, (D.site w).card
theorem graphSites (Q : Finset E) (project : E →ₗ[ℝ] Plane) (lift : Plane → E)
    (C : Family f (Q.image project)) (hQ : ∀ q ∈ Q, lift (project q) = q)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z)
    (hcont : ∀ w, ContinuousOn (fun t ↦ lift (t, C.graph w t)) (Icc w.val.1 (C.point w).1)) :
    ∃ D : Arcs C.walls E, Properties Q project lift C D := by
  let D := liftedArcs project lift C hr
  have hi : Set.InjOn project (Q : Set E) :=
    (show Set.LeftInvOn lift project (Q : Set E) from fun q hq ↦ hQ q hq).injOn
  refine ⟨D, {
    strips_eq := rfl
    domain_eq := fun _ ↦ rfl
    point_eq := fun _ _ ↦ rfl
    site_iff := ?_
    hc := fun w _ ↦ hcont w
    hs := fun _ _ _ ht ↦ sample_mem C hQ ht
    hn := fun w hw _ ht _ hu _ hv ↦ lift_not_collinear project lift C hr w
      (D.inside w hw ht) (D.inside w hw hu) (D.inside w hw hv)
    hjoint := D.joint
    carrier_subset := carrier_subset project lift C hr
    strips_card := ?_
    count := (Finset.card_image_of_injOn hi).symm.le.trans (card_le_bad_add_sites C) }⟩
  · intro w t
    change t ∈ siteTimes C w ↔ _
    rw [mem_siteTimes, Finset.mem_image]
  · change (Finset.univ : Finset C.walls).card = C.walls.card
    rw [Finset.card_univ, Fintype.card_coe]
end
end Erdos1083.GraphSites
end File_GraphSites

section File_MetricCuts
/-  # Linear physical tests on curve arcs -/
open Finset MvPolynomial Module
open scoped BigOperators
namespace Erdos1083.CurvePalette
variable {ι X A R : Type*} [Fintype ι] [CommRing R] [Algebra ℝ R] [IsDomain R]
theorem linear_cut_alternative (D : Arcs A X) (coord : X → ι → ℝ) (hinj : Set.InjOn coord D.carrier)
    (φ : MvPolynomial ι ℝ →ₐ[ℝ] R) (hon : ∀ x∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval (coord x)))
    {e : ℕ} (hH : ∀ n, finrank ℝ ((restrictTotalDegree ι ℝ n).map φ.toLinearMap) ≤ e*(n+1))
    (f : MvPolynomial ι ℝ) (hf : f.totalDegree ≤ 1) (Q : X→Prop) (hq : ∀ x∈D.carrier, aeval (coord x) f = 0 ↔ Q x) :
    (∀ x ∈ D.carrier, Q x) ∨ (∀ W : Finset X, (∀ x∈W, x∈D.carrier ∧ Q x) → W.card ≤ e) := by
  classical
  by_cases hφ : φ f = 0
  · exact Or.inl (fun x hx => (hq x hx).mp (hon x hx (show f∈RingHom.ker φ from hφ)))
  · right; intro W hW
    let V := W.image coord
    have H (v) (hv:v∈V) : RingHom.ker φ ≤ RingHom.ker (aeval v) ∧ aeval v f = 0 := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨hc,hq'⟩ := hW _ hx
      exact ⟨hon x hc,(hq x hc).mpr hq'⟩
    have ht := BezoutCut.card_curve_zeros φ V (fun v hv => (H v hv).1) hH f hφ (fun v hv => (H v hv).2)
    rw [card_image_of_injOn (hinj.mono (fun x hx => (hW x hx).1))] at ht
    calc _ ≤ f.totalDegree*e := ht
         _ ≤ _ := (Nat.mul_le_mul_right _ hf).trans_eq (one_mul _)
abbrev Euc (n:ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def bisector {n:ℕ} (p q:Euc n) : MvPolynomial (Fin n) ℝ :=
  ∑ i, (C (p i ^ 2 - q i ^ 2) + C (2*(q i - p i)) * MvPolynomial.X i)
lemma degree_bisector {n:ℕ} (p q:Euc n) : (bisector p q).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le; intro i hi
  apply (totalDegree_add _ _).trans; rw [max_le_iff]; constructor
  · rw [totalDegree_C]; omega
  · apply (totalDegree_mul _ _).trans; rw [totalDegree_C,totalDegree_X]
lemma eval_bisector {n:ℕ} (p q x:Euc n) : aeval x.ofLp (bisector p q) = dist p x^2 - dist q x^2 := by
  simp only [bisector, map_sum, map_add,map_mul,aeval_C,aeval_X,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro i hi; change (p i^2-q i^2) + (2*(q i-p i))*x i = (p i-x i)^2-(q i-x i)^2; ring
theorem euclidean_bisectors {n:ℕ} (D : Arcs A (Euc n))
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] R) (hon : ∀ x∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval x.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin n) ℝ k).map φ.toLinearMap) ≤ e*(k+1))
    (p q:Euc n) : (∀ x ∈ D.carrier, dist p x = dist q x) ∨
      (∀ W : Finset (Euc n), (∀ x∈W, x∈D.carrier ∧ dist p x = dist q x) → W.card ≤ e) := by
  apply linear_cut_alternative D (fun x => x.ofLp) (WithLp.ofLp_injective _).injOn φ hon hH (bisector p q) (degree_bisector _ _)
  intro x _; rw [eval_bisector,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg]
end Erdos1083.CurvePalette
end File_MetricCuts

section File_PatchCurve
/-  # Distance-palette bounds on a projective patch of the unit three-sphere -/
open Finset MvPolynomial Module
open scoped BigOperators Pointwise
namespace Erdos1083.CurvePalette
namespace Patch
variable {A R ι : Type*} {n : ℕ}
noncomputable def lift (y:Euc n) : Euc (n+1) := WithLp.toLp 2 (Fin.cons 1 y.ofLp)
@[simp] lemma lift_zero (y:Euc n) : lift y 0 = 1 := by simp [lift]
@[simp] lemma lift_succ (y:Euc n) (i:Fin n) : lift y i.succ = y i := by simp [lift]
lemma lift_ne_zero (y:Euc n) : lift y ≠ 0 := fun h => (one_ne_zero : (1:ℝ)≠0) (by simpa using congrArg (fun x : Euc (n+1) => x 0) h)
lemma continuous_lift : Continuous (@lift n) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact PiLp.continuous_apply _ _ j
noncomputable def normalize (y:Euc n) := ‖lift y‖⁻¹ • lift y
noncomputable def profile (y:Euc n) (p:Euc (n+1)) := inner ℝ (normalize y) p
lemma continuous_profile (p:Euc (n+1)) : Continuous (profile · p) := by
  have hn : Continuous (@normalize n) := (continuous_lift.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (lift_ne_zero y))).smul continuous_lift
  exact hn.inner continuous_const
noncomputable def project (x:Euc (n+1)) : Euc n := WithLp.toLp 2 (fun i => x i.succ / x 0)
@[simp] lemma project_normalize (y:Euc n) : project (normalize y) = y := by
  ext i; simp [project,normalize,PiLp.smul_apply]; field_simp [norm_ne_zero_iff.mpr (lift_ne_zero y)]
theorem normalize_project {p : Euc (n+1)} (hu : ‖p‖=1) (hz : p 0 ≠ 0) :
    normalize (project p) = p ∨ normalize (project p) = -p := by
  have hl : lift (project p) = (p 0)⁻¹ • p := by
    ext i; cases i using Fin.cases with
    | zero => simp [hz]
    | succ j => simp [project, div_eq_inv_mul]
  simp only [normalize,hl, smul_smul, norm_smul, hu,mul_one, Real.norm_eq_abs,abs_inv, inv_inv]
  rcases le_total 0 (p 0) with h|h
  · left; rw [abs_of_nonneg h,mul_inv_cancel₀ hz,one_smul]
  · right; rw [abs_of_nonpos h,neg_mul,mul_inv_cancel₀ hz,neg_smul,one_smul]
lemma lift_linearIndependent (y:ι→Euc n) (hy : AffineIndependent ℝ y) : LinearIndependent ℝ (fun i => lift (y i)) := by
  rw [linearIndependent_iff']; intro S g h
  have hs (k : Fin (n+1)) := congrArg (fun x:Euc (n+1) => x k) h
  refine hy.eq_zero_of_sum_eq_zero ?_ ?_
  · simpa [WithLp.ofLp_sum] using hs 0
  · ext k; simpa [WithLp.ofLp_sum] using hs k.succ
noncomputable def patchForm (p q:Euc (n+1)) : MvPolynomial (Fin n) ℝ :=
  C (p 0-q 0) + ∑ i, C (p i.succ-q i.succ) * X i
lemma patchForm_degree (p q:Euc (n+1)) : (patchForm p q).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans; apply max_le
  · rw [totalDegree_C]; omega
  · apply totalDegree_finsetSum_le; intro i _; apply (totalDegree_mul _ _).trans; rw [totalDegree_C,totalDegree_X]
lemma patchForm_iff (p q:Euc (n+1)) (y:Euc n) : aeval y.ofLp (patchForm p q)=0 ↔ profile y p = profile y q := by
  have hf : aeval y.ofLp (patchForm p q) = inner ℝ (lift y) (p-q) := by
    simp only [patchForm,map_add,map_sum,map_mul,aeval_C,aeval_X,PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ,lift_zero,lift_succ,one_mul]
    congr 1
    apply sum_congr rfl; intro i _; change (p i.succ - q i.succ)*y i = y i*(p i.succ-q i.succ); ring
  rw [hf, inner_sub_right, sub_eq_zero]
  unfold profile normalize; simp [inner_smul_left,norm_ne_zero_iff.mpr (lift_ne_zero y)]
theorem patch_bisectors [CommRing R] [Algebra ℝ R] [IsDomain R] (D : Arcs A (Euc n))
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] R) (hon : ∀ y∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval y.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin n) ℝ k).map φ.toLinearMap) ≤ e*(k+1)) (p q : Euc (n+1)) :
    (∀ y ∈ D.carrier, profile y p = profile y q) ∨
      (∀ W : Finset (Euc n), (∀ y∈W, y∈D.carrier ∧ profile y p = profile y q) → W.card ≤ e) := by
  exact linear_cut_alternative D (fun x => x.ofLp) (WithLp.ofLp_injective _).injOn φ hon hH (patchForm p q) (patchForm_degree _ _) _ (fun y _ => patchForm_iff p q y)
theorem three_unit_anchors (y: Fin 3 → Euc 3) (hy : AffineIndependent ℝ y) (B:Finset (Euc 4))
    (hu : ∀ p∈B, ‖p‖=1) (ht : ∀ p∈B, ∀ q∈B, ∀ i, profile (y i) p = profile (y i) q) : B.card ≤ 2 := by
  let V := Submodule.span ℝ (Set.range (fun i => lift (y i)))
  have hv : finrank ℝ V = 3 := by simpa [V] using finrank_span_eq_card (lift_linearIndependent y hy)
  have hdim := V.finrank_add_finrank_orthogonal
  change finrank ℝ V + finrank ℝ Vᗮ = finrank ℝ (Euc 4) at hdim
  have h4 := finrank_euclideanSpace_fin (𝕜:=ℝ) (n:=4)
  rw [h4,hv] at hdim
  have hsmall : vectorSpan ℝ (B:Set (Euc 4)) ≤ Vᗮ := by
    rw [vectorSpan_def,Submodule.span_le]; rintro _ ⟨p,hp,q,hq,rfl⟩
    change p-q ∈ Vᗮ
    rw [Submodule.mem_orthogonal]; intro z hz
    induction hz using Submodule.span_induction with
    | mem v h => obtain ⟨i,rfl⟩ := h
                 have he := ht p hp q hq i
                 rw [inner_sub_right, sub_eq_zero]
                 simpa [profile,normalize,inner_smul_left,norm_ne_zero_iff.mpr (lift_ne_zero (y i))] using he
    | zero => simp
    | add u v hu hv ih₁ ih₂ => rw [inner_add_left,ih₁,ih₂,add_zero]
    | smul a u hu ih => rw [inner_smul_left,ih,mul_zero]
  have hcol : Collinear ℝ (B:Set (Euc 4)) := collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hsmall).trans (show finrank ℝ Vᗮ ≤ 1 by omega))
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  apply not_collinear_sphere (c:=0) hpq hpr hqr (by simp [hu _ hq,hu _ hp]) (by simp [hu _ hr,hu _ hp])
  exact hcol.subset (Set.insert_subset_iff.mpr ⟨hp,Set.insert_subset_iff.mpr ⟨hq,Set.singleton_subset_iff.mpr hr⟩⟩)
noncomputable def signedPalette (P : Finset (Euc (n+1))) : Finset ℝ := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  exact T ∪ T.image (fun x => -x)
lemma card_signedPalette (P : Finset (Euc (n+1))) : (signedPalette P).card ≤ 2*(distinctDistances P + 1) := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  have hT : T.card ≤ distinctDistances P+1 := card_image_le.trans (card_insert_le _ _)
  apply (card_union_le _ _).trans; change T.card+(T.image (fun x=> -x)).card ≤ _; have hb : (T.image (fun x=> -x)).card ≤ T.card := card_image_le; omega
lemma mem_signedPalette (P : Finset (Euc (n+1))) (p : Euc (n+1)) (hp:p∈P) (q:Euc (n+1)) (hq:q∈P)
    (hz : p 0 ≠ 0) (hp₁ : ‖p‖=1) (hq₁ : ‖q‖=1) : profile (project p) q ∈ signedPalette P := by
  classical
  let T := (insert 0 (distanceSet P)).image (fun r:ℝ => 1-r^2/2)
  have hr : dist p q ∈ insert 0 (distanceSet P) := by
    by_cases h : p=q
    · simp [h]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,h⟩,rfl⟩)
  have hdot : inner ℝ p q ∈ T := mem_image.mpr ⟨_,hr,by rw [dist_eq_norm,norm_sub_sq_real,hp₁,hq₁];ring⟩
  change inner ℝ (normalize (project p)) q ∈ T ∪ T.image (fun r => -r)
  rcases normalize_project hp₁ hz with h|h
  · rw [h]; exact mem_union_left _ hdot
  · rw [h,inner_neg_left]; exact mem_union_right _ (mem_image_of_mem _ hdot)
lemma patch_queries (D: Arcs A (Euc 3)) (P : Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (a:A) (S:Finset ℝ)
    (hn : ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set (Euc 3)))
    (U : Finset (ℕ×ℝ)) (hU : U ∈ ((range (D.site a).card) ×ˢ S).powersetCard 3) :
    (P.filter fun p => ∀ y∈U, profile (D.point a (D.time a y.1)) p = y.2).card ≤ 2 := by
  classical
  let B := P.filter fun p => ∀ q∈U, profile (D.point a (D.time a q.1)) p = q.2
  change B.card ≤ 2
  by_cases hem : B.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have ht {x : ℕ×ℝ} (hx:x∈U) : x.1 < (D.site a).card := mem_range.mp (mem_product.mp ((mem_powersetCard.mp hU).1 hx)).1
    have inj {x y : ℕ×ℝ} (hx:x∈U) (hy:y∈U) (hxy:x≠y) : D.time a x.1 ≠ D.time a y.1 := by
      intro h; apply hxy
      have h' := D.time_inj (ht hx) (ht hy) h
      have h₁ := (mem_filter.mp hp).2 x hx; have h₂ := (mem_filter.mp hp).2 y hy
      exact Prod.ext h' (by rw [← h₁, ← h₂, h'])
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2<U.card by rw [(mem_powersetCard.mp hU).2]; decide)
    let v := fun k : ℕ×ℝ => D.point a (D.time a k.1)
    have hnc := hn _ (D.time_mem (ht hx)) _ (D.time_mem (ht hy)) _ (D.time_mem (ht hz)) (inj hx hy hxy) (inj hx hz hxz) (inj hy hz hyz)
    apply three_unit_anchors ![v x,v y,v z] (affineIndependent_iff_not_collinear_set.mpr hnc) B (fun p hp => hu _ (mem_filter.mp hp).1)
    intro i hi j hj k
    have HB (t : ℕ×ℝ) (hv:t∈U) : profile (v t) i = profile (v t) j :=
      ((mem_filter.mp hi).2 t hv).trans ((mem_filter.mp hj).2 t hv).symm
    fin_cases k
    · exact HB _ hx
    · exact HB _ hy
    · exact HB _ hz
  · simp [not_nonempty_iff_eq_empty.mp hem]
private lemma patch_scale {s n:ℕ} (hlarge : 256^3*12^6 ≤ n) (hs : s^3 ≤ 64*n^2) :
    ∃ h:ℕ, 12≤h ∧ n≤(64*256^3)*h^6 ∧ 48*s*h^2 ≤ n ∧ h^3 ≤ n ∧ h^3 ≤ Nat.sqrt n := by
  let h := Nat.findGreatest (fun t:ℕ => 256^3*t^6 ≤ n) (n+1)
  have ht : 12 ≤ n+1 := by norm_num at hlarge; omega
  have H : 12 ≤ h := Nat.le_findGreatest ht hlarge
  have Hh : 256^3*h^6 ≤ n := Nat.findGreatest_spec (P := fun t:ℕ => 256^3*t^6 ≤ n) ht hlarge
  have hn : h^6 ≤ n := by norm_num at Hh; omega
  have hle : h ≤ n := le_trans (show h≤h^6 by simpa only [pow_one] using pow_le_pow_right' (by omega : 1≤h) (by decide : 1≤6)) hn
  have Hlt : n < 256^3*(h+1)^6 := lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t:ℕ => 256^3*t^6 ≤ n) (Nat.lt_succ_self h) (Nat.succ_le_succ hle))
  have HK : n≤(64*256^3)*h^6 := calc
    n ≤ 256^3*(h+1)^6 := Hlt.le
    _ ≤ 256^3*(2*h)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring
  have Hb : (48*s*h^2)^3 ≤ n^3 := calc
    _ ≤ s^3*(256^3 * h^6)/64 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      calc _ = (48^3*64)*(s^3*h^6) := by ring
           _ ≤ 256^3*(s^3*h^6) := Nat.mul_le_mul_right _ (by decide)
           _ = _ := by ring
    _ ≤ (64*n^2)*n/64 := by gcongr
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]; ring
  exact ⟨h,H,HK,(Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp Hb, (pow_le_pow_right' (by omega : 1≤h) (by decide : 3≤6)).trans hn,
    Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)⟩
theorem chart_arcs [CommRing R] [Algebra ℝ R] [IsDomain R] (D : Arcs A (Euc 3))
    (φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] R) (hon : ∀ y∈D.carrier, RingHom.ker φ ≤ RingHom.ker (aeval y.ofLp))
    {e : ℕ} (hH : ∀ k, finrank ℝ ((restrictTotalDegree (Fin 3) ℝ k).map φ.toLinearMap) ≤ e*(k+1))
    (P:Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (hs₀ : (distinctDistances P)^3 ≤ P.card^2)
    (hc : ∀ a ∈ D.strips, ContinuousOn (D.point a) (D.domain a))
    (hs : ∀ a ∈ D.strips, ∀ t∈D.site a, ∃ p∈P, p 0 ≠ 0 ∧ project p = D.point a t)
    (hn : ∀ a ∈ D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a, t≠u → t≠v → u≠v →
      ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}: Set (Euc 3))) :
    ∑ a ∈ D.strips, (D.site a).card ≤ 64*D.strips.card+10^14*(1+e*Nat.sqrt P.card) := by
  classical
  let : LinearOrder (Euc 4) := linearOrderOfSTO WellOrderingRel
  let S := signedPalette P
  let W a t := profile (D.point a (D.time a t))
  have Hv a (ha:a∈D.strips) t (ht:t<(D.site a).card) i (hi:i∈P) : W a t i ∈ S := by
    obtain ⟨p,hp,hz,hy⟩ := hs a ha _ (D.time_mem ht)
    dsimp only [W]; rw [←hy]; exact mem_signedPalette _ _ hp _ hi hz (hu _ hp) (hu _ hi)
  have He i (_hi:i∈P) j (_hj:j∈P): ∑ a∈D.strips, Kinetic.flips (W a) (D.site a).card j i ≤ 2*e := by
    rcases patch_bisectors D φ hon hH i j with H|H
    · have H' a (ha : a∈D.strips) t (ht : t < (D.site a).card) : W a t i = W a t j :=
        H _ ⟨a,ha,_,D.inside a ha (D.time_mem ht),rfl⟩
      refine le_trans (show ∑ a ∈ D.strips, Kinetic.flips _ _ j i = 0 from ?_).le (Nat.zero_le _)
      apply sum_eq_zero; intro a ha; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro t ht he
      have h₁ := mem_range.mp ht
      exact he (by simp [Kinetic.before,H' a ha t (by omega),H' a ha (t+1) (by omega)])
    · exact D.sum_flips_le profile i j e (fun a ha k _ => (continuous_profile k).comp_continuousOn (hc a ha)) H
  have Hmass : ∑ a ∈ D.strips, (D.site a).card ≤ P.card := by
    apply (D.mass_le (P.image project) ?_).trans card_image_le
    intro a ha t ht; obtain ⟨p,hp,_,hy⟩ := hs a ha t ht; exact mem_image.mpr ⟨p,hp,hy⟩
  by_cases hl : 256^3*12^6 ≤ P.card
  · have Hs : S.card^3 ≤ 64*P.card^2 := by
      have HH : S.card ≤ 2*(distinctDistances P+1) := card_signedPalette P
      by_cases h0 : distinctDistances P = 0
      · rw [h0] at HH; norm_num at HH hl
        calc S.card^3 ≤ 2^3 := Nat.pow_le_pow_left HH _
             _ ≤ _ := by nlinarith
      · calc
          _ ≤ (4*distinctDistances P)^3 := Nat.pow_le_pow_left (by omega) _
          _ = 64*(distinctDistances P)^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hs₀
    obtain ⟨h,hh,HK,Hs',h3,h3'⟩ := patch_scale hl Hs
    apply (Kinetic.palette_arc_count D.strips (fun a => (D.site a).card) P S W hh HK Hs' h3 Hv
      (fun a ha => patch_queries D P hu a S (hn a ha)) He).trans
    grw [h3']; ring_nf; omega
  · norm_num at hl ⊢; omega
end Patch
end Erdos1083.CurvePalette
end File_PatchCurve

section File_RealContraction
/-  # Real loci by contracting a complex coordinate ideal -/
namespace Erdos1083.RealContraction
noncomputable section
open MvPolynomial Module
variable {σ k K : Type} [Field k] [Field K] [Algebra k K]
abbrev contract (k : Type) [Field k] [Algebra k K] (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ k) := I.comap (MvPolynomial.map (algebraMap k K))
instance (I : Ideal (MvPolynomial σ K)) [I.IsPrime] : (contract k I).IsPrime :=
  Ideal.comap_isPrime _ I
noncomputable def embedding (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ k ⧸ contract k I →ₐ[k] MvPolynomial σ K ⧸ I :=
  Ideal.quotientMapₐ I (mapAlgHom (Algebra.ofId k K)) le_rfl
theorem embedding_injective (I : Ideal (MvPolynomial σ K)) :
    Function.Injective (embedding (k := k) I) := Ideal.quotientMap_injective
abbrev slice {k : Type} [Field k] (I : Ideal (MvPolynomial σ k)) (D : ℕ) :=
  (restrictTotalDegree σ k D).map (Ideal.Quotient.mkₐ k I).toLinearMap
theorem hilbert_contract_le [Finite σ] [FiniteDimensional k K] (I : Ideal (MvPolynomial σ K)) (D : ℕ) :
    finrank k (slice (contract k I) D) ≤ finrank k K * finrank K (slice I D) := by
  let A := slice (contract k I) D
  let B := slice I D
  have hi (v : A) : embedding I v.val ∈ B := by
    obtain ⟨p,hp,hq⟩ := v.property
    rw [← hq]
    refine ⟨map (algebraMap k K) p,?_,rfl⟩
    apply (mem_restrictTotalDegree ..).mpr
    rw [totalDegree, support_map_of_injective p (algebraMap k K).injective]
    exact (mem_restrictTotalDegree ..).mp hp
  let F : A →ₗ[k] B := ((embedding I).toLinearMap.comp A.subtype).codRestrict (B.restrictScalars k) hi
  have hinj : Function.Injective F := fun _ _ he ↦ Subtype.ext <| embedding_injective I (congrArg Subtype.val he)
  have : FiniteDimensional k B := Module.Finite.trans K B
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_mul_finrank k K B).symm
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem trdeg_contract [Algebra.IsIntegral k K] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    Algebra.trdeg k (MvPolynomial σ k ⧸ contract k I) = Algebra.trdeg K (MvPolynomial σ K ⧸ I) := by
  let A := MvPolynomial σ k ⧸ contract k I
  let B := MvPolynomial σ K ⧸ I
  let : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  let : Algebra A B := Ideal.quotientAlgebra (R := MvPolynomial σ k) (I := I)
  have : Algebra.IsIntegral (MvPolynomial σ k) (MvPolynomial σ K) :=
    ⟨fun f ↦ MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun _ ↦ Algebra.IsIntegral.isIntegral _⟩
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.quotient (R := MvPolynomial σ k) (I := I)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr Ideal.algebraMap_quotient_injective
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (R := k) (S := A) (A := B) fun c ↦ ((embedding (k := k) I).commutes c).symm
  have : IsDomain A := Ideal.Quotient.isDomain _
  have : IsDomain B := Ideal.Quotient.isDomain _
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap k A).injective
  have : FaithfulSMul K B := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K B).injective
  have h1 := trdeg_add_eq k A (A := B)
  have h2 := trdeg_add_eq k K (A := B)
  rw [trdeg_eq_zero (R := A) (A := B),add_zero] at h1
  rw [trdeg_eq_zero (R := k) (A := K),zero_add] at h2
  exact h1.trans h2.symm
theorem contract_le_ker_of_le_ker (I : Ideal (MvPolynomial σ K)) (x : σ → k)
    (h : I ≤ RingHom.ker (aeval ((algebraMap k K) ∘ x))) :
    contract k I ≤ RingHom.ker (aeval x) := by
  intro p hp
  change aeval x p = 0
  apply (aeval_algebraMap_eq_zero_iff K x p).mp
  rw [← aeval_map_algebraMap K]
  exact h hp
theorem real_curve [Finite σ] (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime] {e : ℕ}
    (hd : (Algebra.trdeg ℂ (MvPolynomial σ ℂ ⧸ I)).toNat = 1)
    (hH : ∀ D, finrank ℂ (slice I D) ≤ e * (D + 1)) :
    (contract ℝ I).IsPrime ∧ (Algebra.trdeg ℝ (MvPolynomial σ ℝ ⧸ contract ℝ I)).toNat = 1 ∧
    (∀ D, finrank ℝ (slice (contract ℝ I) D) ≤ (2*e)*(D+1)) ∧
    ∀ x : σ → ℝ, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ x)) →
      contract ℝ I ≤ RingHom.ker (aeval x) := by
  refine ⟨inferInstance, by rwa [trdeg_contract], ?_, contract_le_ker_of_le_ker I⟩
  intro D
  calc
    _ ≤ _ := hilbert_contract_le (k := ℝ) I D
    _ ≤ finrank ℝ ℂ * (e*(D+1)) := Nat.mul_le_mul_left _ (hH D)
    _ = _ := by rw [Complex.finrank_real_complex, Nat.mul_assoc]
end
end Erdos1083.RealContraction
end File_RealContraction

section File_PhysicalCurveCap
/-  # Uniform physical curve occupancies in Euclidean and spherical dimension three -/
namespace Erdos1083.PhysicalCurveCap
open ModelArcData ArcTopology ArcPlane MvPolynomial Set Module RealNormalizedCurve CurvePalette
noncomputable section
def projection (ℓ : Rows) : Space →ₗ[ℝ] Plane where
  toFun := ModelArcData.project ℓ
  map_add' q q' := by
    ext <;> dsimp [ModelArcData.project,generic] <;> simp [mul_add,Finset.sum_add_distrib]
  map_smul' r q := by
    ext <;> dsimp [ModelArcData.project,generic] <;> simp [Finset.mul_sum,mul_left_comm]
private theorem collinear_ofLp {Q : Finset (Euc 3)} {I : Ideal SpacePoly}
    (hQ : ∀ q ∈ Q, I ≤ RingHom.ker (aeval q.ofLp)) (hL : Collinear ℝ (realSites I)) :
    Collinear ℝ (Q : Set (Euc 3)) := by
  obtain ⟨p,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hL
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨WithLp.toLp 2 p,WithLp.toLp 2 v,?_⟩
  intro q hq
  obtain ⟨r,hr⟩ := h q.ofLp (hQ q hq)
  exact ⟨r,(WithLp.ofLp_injective 2) hr⟩
structure RegularData {A : Type} (I : Ideal SpacePoly) (Q : Finset (Euc 3)) (e : ℕ)
    (D : Arcs A (Euc 3)) : Prop where
  strips : D.strips.card ≤ e * (16*e+2)
  loss : Q.card ≤ ∑ a ∈ D.strips, (D.site a).card + 10*e^2
  continuous : ∀ a∈D.strips, ContinuousOn (D.point a) (D.domain a)
  sample : ∀ a∈D.strips, ∀ t∈D.site a, D.point a t∈Q
  noncollinear : ∀ a∈D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a,
    t≠u → t≠v → u≠v → ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}:Set (Euc 3))
  trace : ∀ y∈D.carrier, I ≤ RingHom.ker (aeval y.ofLp)
theorem curve_decomposition (I : Ideal SpacePoly) [I.IsPrime]
    (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1) {e : ℕ} (hH : QuotientBound I e)
    (Q : Finset (Euc 3)) (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval q.ofLp)) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ ∃ (W : Finset Plane) (D : Arcs W (Euc 3)), RegularData I Q e D := by
  classical
  obtain ⟨hI,hx,ℓ,_,hline | ⟨f,N,M⟩⟩ := of_prime I hd hH
  · exact Or.inl (collinear_ofLp hQ hline)
  right
  let q := Q.image WithLp.ofLp
  have Hq (y) (hy : y∈q) : OnCurve (NormField.fracCoord ℝ I) y := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (onCurve_iff _ _).2 (hQ p hp)
  obtain ⟨G,hG,C,hl,hb,hw,hgood,hreg,hcont⟩ := ModelArcData.exists_family M.kernel M.reconstruct
    M.regular M.two_le_degree hx q Hq
  let Y := G.image (WithLp.toLp 2)
  let π : Euc 3 →ₗ[ℝ] Plane := (projection ℓ).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap
  let L := fun z : Plane ↦ WithLp.toLp 2 (ModelArcData.lift f N z)
  have hy : Y.image π = G.image (ModelArcData.project ℓ) := by rw [Finset.image_image]; rfl
  have hyQ : Y ⊆ Q := by
    rintro _ hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    have hz : r ∈ Q.image WithLp.ofLp := hG hr
    obtain ⟨p,hp0,ep⟩ := Finset.mem_image.mp hz
    rw [← ep,WithLp.toLp_ofLp]
    exact hp0
  have hlift (y) (hy : y∈Y) : L (π y) = y := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg (WithLp.toLp 2) (hgood r hr).2.2
  have hr (z) (hz : z∈Z f) (hnz : ev (dy f) z ≠ 0) : π (L z) = z := (hreg z hz hnz).1
  let C₁ : Family f (Y.image π) := {
    bad := C.bad, walls := C.walls, point := C.point, graph := C.graph,
    cont := C.cont, trace := C.trace, regular := C.regular,
    cover := fun z hz ↦ C.cover z (hy ▸ hz), disjoint := C.disjoint, noncollinear := C.noncollinear }
  have hc₁ (w : C₁.walls) : ContinuousOn (fun t ↦ L (t,C₁.graph w t)) (Icc w.val.1 (C₁.point w).1) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn (hcont w)
  obtain ⟨D,H⟩ := GraphSites.graphSites Y π L C₁ hlift hr hc₁
  refine ⟨C₁.walls,D,?_⟩
  have hcard : q.card = Q.card := Finset.card_image_of_injective _ (WithLp.ofLp_injective 2)
  have hgcard : Y.card = G.card := Finset.card_image_of_injective _ (WithLp.toLp_injective 2)
  have hc_bad : C₁.bad.card ≤ 4*e*f.totalDegree := hb
  have hc_wall : C₁.walls.card ≤ e*(8*f.totalDegree+2) := hw
  refine ⟨H.strips_card.le.trans (hc_wall.trans ?_), ?_, H.hc,fun a ha t ht ↦ hyQ (H.hs a ha t ht),H.hn,?_⟩
  · exact Nat.mul_le_mul_left _ (by linarith [M.degree_le])
  · calc
      Q.card ≤ Y.card + e*f.totalDegree := hcard ▸ (hgcard ▸ hl)
      _ ≤ (∑ a ∈ D.strips, (D.site a).card) + (4*e*f.totalDegree+e*f.totalDegree) := by
        have hh := H.count
        omega
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_left e M.degree_le]
  · intro y hy
    obtain ⟨z,⟨hz,hnz⟩,rfl⟩ := H.carrier_subset hy
    exact (onCurve_iff _ _).mp (hreg z hz hnz).2
theorem positive (I : Ideal SpacePoly) [I.IsPrime]
    (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1) {e : ℕ} (hH : QuotientBound I e) : 0 < e := by
  obtain ⟨_,_,_,hs,_⟩ := of_prime I hd hH
  exact hs.degree_pos.trans_le hs.degree_le
private theorem absorb {e n h : ℕ} (he : 0 < e) (hn : h ≤ n) (hw :
    h ≤ 64*(e*(16*e+2)) + 10^14*(1+e*n.sqrt) + 10*e^2) :
    h ≤ 10^15 * e * (n.sqrt+1) := by
  by_cases ht : e ≤ n.sqrt
  · nlinarith only [hw, Nat.mul_le_mul_left e ht, he]
  · have h := Nat.lt_succ_sqrt n
    have hu : n.sqrt+1 ≤ e := by omega
    have hu' := Nat.mul_le_mul_right (n.sqrt+1) hu
    nlinarith only [hn, h, hu', Nat.zero_le (e*(n.sqrt+1))]
theorem euclidean (P Q : Finset (Euc 3)) (hQP : Q ⊆ P) (hs₀ : distinctDistances P ^ 3 ≤ P.card ^ 2)
    (I : Ideal SpacePoly) [I.IsPrime] (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1)
    {e : ℕ} (hH : QuotientBound I e) (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval q.ofLp)) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ Q.card ≤ 10^15 * e * (P.card.sqrt+1) := by
  classical
  rcases curve_decomposition I hd hH Q hQ with h | ⟨W,D,A⟩
  · exact Or.inl h
  have hon (y) (hy : y∈D.carrier) : OnCurve (NormField.fracCoord ℝ I) y.ofLp :=
    (onCurve_iff I _).2 (A.trace _ hy)
  have hh := D.dist_arcs (by simp [Euc]) P hs₀ A.continuous (fun a ha t ht ↦ hQP (A.sample a ha t ht))
    A.noncollinear (fun i _ j _ ↦ euclidean_bisectors D _ hon (hilbertBound_fracCoord I hH) i j)
  right
  apply absorb (positive I hd hH) (Finset.card_le_card hQP)
  apply A.loss.trans
  gcongr
  calc
    _ ≤ _ := hh
    _ ≤ _ := by gcongr <;> first | exact A.strips | norm_num
theorem gnomonic (P : Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (Q : Finset (Euc 3))
    (hQP : ∀ q∈Q, ∃ p∈P, p 0 ≠ 0 ∧ Patch.project p=q) (hs₀ : distinctDistances P ^ 3 ≤ P.card ^ 2)
    (I : Ideal SpacePoly) [I.IsPrime] (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1)
    {e : ℕ} (hH : QuotientBound I e) (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval q.ofLp)) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ Q.card ≤ 10^15 * e * (P.card.sqrt+1) := by
  classical
  rcases curve_decomposition I hd hH Q hQ with h | ⟨W,D,A⟩
  · exact Or.inl h
  have hon (y) (hy : y∈D.carrier) : OnCurve (NormField.fracCoord ℝ I) y.ofLp :=
    (onCurve_iff I _).2 (A.trace _ hy)
  have hs a (ha : a∈D.strips) t (ht : t∈D.site a) := hQP _ (A.sample a ha t ht)
  have hh := Patch.chart_arcs D _ hon (hilbertBound_fracCoord I hH) P hu hs₀ A.continuous hs A.noncollinear
  have hq : Q ⊆ P.image Patch.project := fun p hp ↦ by
    obtain ⟨x,hx,_,rfl⟩ := hQP _ hp; exact Finset.mem_image_of_mem _ hx
  right
  apply absorb (positive I hd hH) ((Finset.card_le_card hq).trans Finset.card_image_le)
  exact A.loss.trans (Nat.add_le_add_right (hh.trans (by gcongr; exact A.strips)) _)
theorem euclidean_complex (P Q : Finset (Euc 3)) (hQP : Q ⊆ P) (hs₀ : distinctDistances P ^ 3 ≤ P.card ^ 2)
    (I : Ideal (MvPolynomial (Fin 3) ℂ)) [I.IsPrime]
    (hd : (Algebra.trdeg ℂ (MvPolynomial (Fin 3) ℂ ⧸ I)).toNat = 1)
    {e : ℕ} (hH : ∀ d, finrank ℂ (RealContraction.slice I d) ≤ e*(d+1))
    (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ q.ofLp))) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ Q.card ≤ 10^15 * (2*e) * (P.card.sqrt+1) := by
  obtain ⟨_,hd',hH',htr⟩ := RealContraction.real_curve I hd hH
  exact euclidean P Q hQP hs₀ _ hd' hH' (fun q hq ↦ htr _ (hQ q hq))
theorem gnomonic_complex (P : Finset (Euc 4)) (hu : ∀ p∈P, ‖p‖=1) (Q : Finset (Euc 3))
    (hQP : ∀ q∈Q, ∃ p∈P, p 0 ≠ 0 ∧ Patch.project p=q) (hs₀ : distinctDistances P ^ 3 ≤ P.card ^ 2)
    (I : Ideal (MvPolynomial (Fin 3) ℂ)) [I.IsPrime]
    (hd : (Algebra.trdeg ℂ (MvPolynomial (Fin 3) ℂ ⧸ I)).toNat = 1)
    {e : ℕ} (hH : ∀ d, finrank ℂ (RealContraction.slice I d) ≤ e*(d+1))
    (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ q.ofLp))) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ Q.card ≤ 10^15 * (2*e) * (P.card.sqrt+1) := by
  obtain ⟨_,hd',hH',htr⟩ := RealContraction.real_curve I hd hH
  exact gnomonic P hu Q hQP hs₀ _ hd' hH' (fun q hq ↦ htr _ (hQ q hq))
end
end Erdos1083.PhysicalCurveCap
end File_PhysicalCurveCap

section File_RetainedCurveCap
/-  # Degree-linear occupancy on each of the actual retained physical clouds -/
namespace Erdos1083.RetainedCurveCap
open PhysicalRank CurvePalette Finset MvPolynomial Module
abbrev budget (n : ℕ) : ℝ := (2*10^15 : ℝ)*((n.sqrt : ℝ)+1)
private theorem slice_one (I : Ideal (MvPolynomial (Fin 3) ℂ)) [I.IsPrime]
    (hd : Affine.dim ℂ I = 1) (D : ℕ) :
    finrank ℂ (RealContraction.slice I D) ≤ Affine.degree I*(D+1) := by
  change BezoutCut.hilb I D ≤ _
  simpa only [hd, Nat.choose_one_right] using (Affine.hasDegree_of_prime I).upper D
private lemma credit {m q n e : ℕ} (he : 0 < e) (hq : q ≤ n)
    (h : m ≤ n.sqrt ∨ m ≤ 10^15*(2*e)*(q.sqrt+1)) :
    (m : ℝ) ≤ budget n * (e : ℝ) := by
  have h' : m ≤ (2*10^15)*(n.sqrt+1)*e := by
    rcases h with h|h
    · calc m ≤ n.sqrt+1 := h.trans (Nat.le_succ _)
           _ = 1*(n.sqrt+1)*1 := by simp
           _ ≤ _ := by gcongr <;> omega
    · calc m ≤ _ := h
           _ ≤ 10^15*(2*e)*(n.sqrt+1) := by gcongr
           _ = _ := by ring
  unfold budget
  exact_mod_cast h'
open Classical in
private lemma card_collinear {Q Y : Finset (E 3)} (hY : Y ⊆ Q) (m : ℕ)
    (h : ∀ a u : E 3, ‖u‖=1 → (Q.filter (fun x ↦ ∃ t : ℝ, x = a + t • u)).card ≤ m)
    (hc : Collinear ℝ (Y : Set (E 3))) : Y.card ≤ m := by
  obtain ⟨a,v,H⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  have hu : ∃ u : E 3, ‖u‖=1 ∧ ∀ t : ℝ, ∃ s : ℝ, t • v = s • u := by
    by_cases hv : v=0
    · obtain ⟨w,hw⟩ := exists_ne (0 : E 3)
      exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw, fun t ↦ ⟨0, by simp [hv]⟩⟩
    · refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv, fun t ↦ ⟨t*‖v‖, ?_⟩⟩
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
  obtain ⟨u,hu,hs⟩ := hu
  refine (card_le_card ?_).trans (h a u hu)
  intro x hx
  obtain ⟨t,ht⟩ := H x hx
  obtain ⟨s,hs⟩ := hs t
  exact mem_filter.mpr ⟨hY hx, s, by rw [ht,vadd_eq_add,hs,add_comm]⟩
open Classical in
theorem euclidean (Q : Finset (E 3)) {n : ℕ} (hsQ : distinctDistances Q^3 ≤ Q.card^2)
    (hn : Q.card ≤ n) (hline : ∀ a u : E 3, ‖u‖=1 →
      (Q.filter (fun x ↦ ∃ t : ℝ, x=a+t•u)).card ≤ n.sqrt) :
    RealCurveCap ℂ (fun p : E 3 ↦ p.ofLp) Q (budget n) := by
  intro I hI hd
  let Y := sites (fun p : E 3 ↦ algebraMap ℝ ℂ ∘ p.ofLp) Q I
  have hY : Y ⊆ Q := fun _ hp ↦ (mem_sites.mp hp).1
  refine credit (degree_pos (Affine.hasDegree_of_prime I).upper) hn ?_
  exact (PhysicalCurveCap.euclidean_complex Q Y hY hsQ I hd (slice_one I hd)
    (fun _ hp ↦ (mem_sites.mp hp).2)).imp (card_collinear hY _ hline) id
private lemma distCount_image_le {X Y : Type*} [MetricSpace X] [MetricSpace Y] [DecidableEq Y]
    (Q : Finset X) (f : X → Y) (h : Isometry f) :
    distinctDistances (Q.image f) ≤ distinctDistances Q := by
  apply card_le_card
  intro r hr
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hr
  have hs : p ∈ Q.image f ∧ q ∈ Q.image f ∧ p ≠ q := mem_offDiag.mp hpq
  obtain ⟨x,hx,ex⟩ := mem_image.mp hs.1
  obtain ⟨y,hy,ey⟩ := mem_image.mp hs.2.1
  subst p q
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun he ↦ hs.2.2 (congrArg f he)⟩,(h.dist_eq x y).symm⟩
private lemma chart_coords (R : E 4 ≃ₗᵢ[ℝ] E 4) (p : E 4) :
    (Patch.project (R p) : E 3).ofLp = gnomonic R p := by
  funext i
  exact div_eq_inv_mul ..
open Classical in
theorem spherical (Q : Finset (E 4)) (R : E 4 ≃ₗᵢ[ℝ] E 4) {n : ℕ}
    (hunit : ∀ p∈Q, ‖p‖=1) (hR : ∀ p∈Q, (R p) 0 ≠ 0)
    (hinj : Set.InjOn (gnomonic R) (Q : Set (E 4))) (hsQ : distinctDistances Q^3 ≤ Q.card^2)
    (hn : Q.card ≤ n) (hline : ∀ a b : Fin 3 → ℝ,
      (Q.filter (fun x ↦ ∃ t : ℝ, gnomonic R x=b+t•a)).card ≤ n.sqrt) :
    RealCurveCap ℂ (gnomonic R) Q (budget n) := by
  intro I hI hd
  let z (p : E 4) := Patch.project (R p)
  let A := sites (fun p ↦ algebraMap ℝ ℂ ∘ gnomonic R p) Q I
  let Y := A.image z
  let T := Q.image R
  have hT : T.card = Q.card := card_image_of_injective _ R.injective
  have hA : A ⊆ Q := fun _ hp ↦ (mem_sites.mp hp).1
  have hz (x : E 4) : (z x).ofLp = gnomonic R x := chart_coords R x
  have hY : Y.card = A.card := card_image_of_injOn (fun x hx y hy he ↦
    hinj (hA hx) (hA hy) (by rw [←hz,←hz,he]))
  have hs : distinctDistances T ^ 3 ≤ T.card ^ 2 := by
    rw [hT]; exact (Nat.pow_le_pow_left (distCount_image_le Q R R.isometry) 3).trans hsQ
  have hTon : ∀ p∈T, ‖p‖=1 := by
    intro p hp; obtain ⟨v,hv,rfl⟩ := mem_image.mp hp; rw [R.norm_map]; exact hunit v hv
  have hpq : ∀ y∈Y, ∃ p∈T, p 0 ≠ 0 ∧ Patch.project p = y := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨R x, mem_image_of_mem _ (hA hx), hR _ (hA hx), rfl⟩
  have hYI : ∀ y∈Y, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ y.ofLp)) := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hz]; exact (mem_sites.mp hx).2
  refine credit (degree_pos (Affine.hasDegree_of_prime I).upper) hn ?_
  rcases PhysicalCurveCap.gnomonic_complex T hTon Y hpq hs I hd (slice_one I hd) hYI with H|H
  · obtain ⟨b,a,H⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp H
    left; change A.card ≤ _
    refine (card_le_card ?_).trans (hline a.ofLp b.ofLp)
    intro x hx
    obtain ⟨t,ht⟩ := H (z x) (mem_image_of_mem _ hx)
    exact mem_filter.mpr ⟨hA hx,t,by rw [←hz,ht,vadd_eq_add,add_comm]; rfl⟩
  · right; rwa [hY,hT] at H
end Erdos1083.RetainedCurveCap
end File_RetainedCurveCap

