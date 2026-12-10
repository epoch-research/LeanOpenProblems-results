import Submission.PlaneModel
import Submission.ArcPlane
import Submission.CurveZeros

/-! # From a plane model to regular physical curve arcs

The two projection coordinates are actual real linear forms in the three spatial
coordinates. Their polynomial substitution preserves the total-degree filtration. In
particular the Hilbert and finite-zero bounds descend to the plane model. For finite
spatial sites we take the denominator cut *before* projecting, so even entire exceptional
fibers have been charged in the original space.
-/

namespace Erdos1083.ModelArcData

open ArcTopology ArcPlane MvPolynomial Module Set
open scoped BigOperators

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev SpacePoly := MvPolynomial (Fin 3) ℝ
abbrev Rows := Fin 2 → Fin 3 → ℝ

variable {F : Type*} [Field F] [Algebra ℝ F]

/-- Apply both real coefficient rows in the coordinate field. -/
def generic (ℓ : Rows) (x : Fin 3 → F) (i : Fin 2) : F :=
  ∑ j, algebraMap ℝ F (ℓ i j) * x j

/-- Physical projection using the very same two rows. -/
def project (ℓ : Rows) (q : Space) : Plane := (generic ℓ q 0, generic ℓ q 1)

/-- The explicit common-denominator inverse. -/
def lift (f : Poly) (N : Fin 3 → Poly) (z : Plane) : Space :=
  fun j ↦ ev (N j) z / ev (dy f) z

/-- Real coordinate vector used for algebraic evaluation at a plane point. -/
abbrev vec (z : Plane) : Fin 2 → ℝ := ![z.1,z.2]

lemma vec_injective : Function.Injective vec := fun _ _ h ↦
  Prod.ext (congrFun h 0) (congrFun h 1)

lemma vec_project (ℓ : Rows) (q : Space) : vec (project ℓ q) = generic ℓ q := by
  funext i
  fin_cases i <;> rfl

lemma aeval_vec (z : Plane) (p : Poly) : aeval (vec z) p = ev p z := rfl

/-- An individual row as a polynomial in three variables. -/
def row (ℓ : Rows) (i : Fin 2) : SpacePoly := ∑ j, C (ℓ i j) * X j

lemma aeval_row (ℓ : Rows) (x : Fin 3 → F) (i : Fin 2) :
    aeval x (row ℓ i) = generic ℓ x i := by simp [row, generic]

/-- Substitution of both projection polynomials. -/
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

/-- Substitution by the two degree-one rows is filtered. -/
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

/-- The plane filtered image is a subspace of the spatial filtered image, not just an
image in an unrelated quotient. -/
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

/-- Algebraic membership in the physical curve: all generic identities specialize. -/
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

/-- The numerator identities specialize at *every* physical site, including exceptional
ones. Only their use for reconstruction requires nonvanishing. -/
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

/-- All generic spatial equations hold at the lift of *any* regular real plane point. -/
lemma lift_onCurve (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {z : Plane} (hz : z ∈ Z f) (hD : ev (dy f) z ≠ 0) : OnCurve x (lift f N z) := by
  intro p hp
  have h := PlaneModel.lift_relation hker hN (vec z) hz hD p 0
    ((RingHom.mem_ker.mp hp).trans (map_zero _).symm)
  exact RingHom.mem_ker.mpr (h.trans (map_zero _))

/-- Relative specialization of the two row polynomials recovers both plane coordinates. -/
lemma project_lift (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {z : Plane} (hz : z ∈ Z f) (hD : ev (dy f) z ≠ 0) : project ℓ (lift f N z) = z := by
  apply vec_injective
  rw [vec_project]
  funext i
  have h := PlaneModel.lift_relation hker hN (vec z) hz hD (row ℓ i) (X i)
    ((aeval_row _ _ _).trans (aeval_X _ _).symm)
  exact (aeval_row _ _ _).symm.trans (h.trans (aeval_X _ _))

/-- The physical lift is continuous on the entire denominator-open locus, and hence on
any of the closed graph intervals of the plane-model family. -/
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

/-- Any set with physical reconstruction has injective projection (no fiber
multiplicities remain on this open). -/
lemma project_injOn {G : Set Space} (hG : ∀ q ∈ G, lift f N (project ℓ q) = q) :
    Set.InjOn (project ℓ) G := fun a ha b hb hab ↦
  (hG a ha).symm.trans ((congrArg (lift f N) hab).trans (hG b hb))

/-- Along each closed graph interval, the physical lift simultaneously has the correct
projection and satisfies every generic spatial identity. -/
lemma arc_trace (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {S : Finset Plane} (C : Family f S) (w : C.walls) {t : ℝ}
    (ht : t ∈ Icc w.val.1 (C.point w).1) :
    project ℓ (lift f N (t, C.graph w t)) = (t, C.graph w t) ∧
      OnCurve x (lift f N (t, C.graph w t)) :=
  ⟨project_lift hker hN (C.trace w t ht) (C.regular w t ht),
    lift_onCurve hker hN (C.trace w t ht) (C.regular w t ht)⟩

/-- The disjoint union of the lifted graphs is injective on its actual closed intervals. -/
lemma arc_joint (hker : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f})
    (hN : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f))
    {S : Finset Plane} (C : Family f S) (a b : C.walls) {s t : ℝ}
    (hs : s ∈ Icc a.val.1 (C.point a).1) (ht : t ∈ Icc b.val.1 (C.point b).1)
    (he : lift f N (s, C.graph a s) = lift f N (t, C.graph b t)) : a = b ∧ s = t := by
  have h := (arc_trace hker hN C a hs).1.symm.trans <|
    (congrArg (project ℓ) he).trans (arc_trace hker hN C b ht).1
  have hst : s = t := congrArg Prod.fst h
  subst t
  exact ⟨C.disjoint a b s hs ht (congrArg Prod.snd h), rfl⟩

/-- Spatial filtered rank hypothesis. -/
abbrev HilbertBound (x : Fin 3 → F) (e : ℕ) : Prop := ∀ d,
  finrank ℝ ((restrictTotalDegree (Fin 3) ℝ d).map (aeval x).toLinearMap) ≤ e * (d + 1)

variable {e : ℕ}

/-- A generically nonzero polynomial on the plane model has the same linear Bézout
budget, even on sets not known to come from the supplied finite physical sample. -/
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

/-- There is no affine line equation in the principal plane kernel when its generator
has total degree at least two. No separate irreducibility premise is needed. -/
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

/-- The denominator-zero budget is charged to *physical* points of the original curve;
this counts all their fiber multiplicities as distinct spatial sites. -/
lemma singular_card (hD : aeval (generic ℓ x) (dy f) ≠ 0) (H : HilbertBound x e)
    (W : Finset Space) (hW : ∀ q ∈ W, OnCurve x q)
    (hzero : ∀ q ∈ W, ev (dy f) (project ℓ q) = 0) : W.card ≤ e * f.totalDegree := by
  have hd := (pull_degree ℓ (dy f)).trans (totalDegree_partial_le f 1)
  have hcut := BezoutCut.card_curve_zeros (aeval x) W hW H (pull ℓ (dy f))
    (by rwa [aeval_pull]) (fun q hq ↦ (aeval_pull_real _ _ _).trans (hzero q hq))
  exact hcut.trans ((Nat.mul_le_mul_right e hd).trans_eq (Nat.mul_comm _ _))

/-- Sites remaining after discarding the spatial denominator cut. -/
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

/-- Main raw-data interface. For any finite physical sample satisfying the spatial
kernel, discard at most `e * totalDegree f` physical sites. Its remaining projection
supports a bounded regular family, with the indicated witnesses providing both inverse
identities, the physical algebraic trace on the whole regular locus, and continuity of
the inverse on every closed graph interval. -/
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
