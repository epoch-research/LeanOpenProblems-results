import Submission.RealNormalizedCurve
import Submission.GraphSites
import Submission.PatchCurve
import Submission.RealContraction

/-! # Uniform physical curve occupancies in Euclidean and spherical dimension three

An arbitrary real prime curve with Hilbert coefficient `e` admits (unless its whole
real site set lies on a line) an effective convex arc decomposition in physical coordinates.
The kinetic count on these arcs bounds its number of sites of an `s`-distance cloud by order
`e √n` when `s³ ≤ n²`. In the spherical version the curve is in the gnomonic chart and the
palette and sample size are those of the original unit sphere, not of its plane projection.
-/
namespace Erdos1083.PhysicalCurveCap
open ModelArcData ArcTopology ArcPlane MvPolynomial Set Module RealNormalizedCurve CurvePalette
noncomputable section

/-- The original physical three-dimensional presentation of the two projection functionals. -/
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

/-- Inputs of the kinetic incidence count, with an explicit cost for the singular and
boundary sites omitted from the plane arcs. -/
structure RegularData {A : Type} (I : Ideal SpacePoly) (Q : Finset (Euc 3)) (e : ℕ)
    (D : Arcs A (Euc 3)) : Prop where
  strips : D.strips.card ≤ e * (16*e+2)
  loss : Q.card ≤ ∑ a ∈ D.strips, (D.site a).card + 10*e^2
  continuous : ∀ a∈D.strips, ContinuousOn (D.point a) (D.domain a)
  sample : ∀ a∈D.strips, ∀ t∈D.site a, D.point a t∈Q
  noncollinear : ∀ a∈D.strips, ∀ t∈D.site a, ∀ u∈D.site a, ∀ v∈D.site a,
    t≠u → t≠v → u≠v → ¬ Collinear ℝ ({D.point a t,D.point a u,D.point a v}:Set (Euc 3))
  trace : ∀ y∈D.carrier, I ≤ RingHom.ker (aeval y.ofLp)

/-- From the original real prime, not just an assumed graph parameterization. -/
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
  -- Transport the sample index by copying fields; all geometry stays definitionally unchanged.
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

/-- The physical curve degree parameter is positive, including in the line branch. -/
theorem positive (I : Ideal SpacePoly) [I.IsPrime]
    (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1) {e : ℕ} (hH : QuotientBound I e) : 0 < e := by
  obtain ⟨_,_,_,hs,_⟩ := of_prime I hd hH
  exact hs.degree_pos.trans_le hs.degree_le

/-- Reduce the quadratic exceptional-locus cost by the trivial counting bound above
scale `sqrt n`. -/
private theorem absorb {e n h : ℕ} (he : 0 < e) (hn : h ≤ n) (hw :
    h ≤ 64*(e*(16*e+2)) + 10^14*(1+e*n.sqrt) + 10*e^2) :
    h ≤ 10^15 * e * (n.sqrt+1) := by
  by_cases ht : e ≤ n.sqrt
  · nlinarith only [hw, Nat.mul_le_mul_left e ht, he]
  · have h := Nat.lt_succ_sqrt n
    have hu : n.sqrt+1 ≤ e := by omega
    have hu' := Nat.mul_le_mul_right (n.sqrt+1) hu
    nlinarith only [hn, h, hu', Nat.zero_le (e*(n.sqrt+1))]

/-- Euclidean three-space: every prime curve meeting a finite subcloud at noncollinear
sites obeys the degree-linear bound; otherwise the sites lie on one affine line. -/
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

/-- The gnomonic version counts the spatial chart sites, but uses original spherical
pins and their chord-distance palette, with no affine distance hypothesis in the chart. -/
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

/-- Complex curves require no ``defined over ℝ'' hypothesis: contraction only doubles
the Hilbert coefficient. -/
theorem euclidean_complex (P Q : Finset (Euc 3)) (hQP : Q ⊆ P) (hs₀ : distinctDistances P ^ 3 ≤ P.card ^ 2)
    (I : Ideal (MvPolynomial (Fin 3) ℂ)) [I.IsPrime]
    (hd : (Algebra.trdeg ℂ (MvPolynomial (Fin 3) ℂ ⧸ I)).toNat = 1)
    {e : ℕ} (hH : ∀ d, finrank ℂ (RealContraction.slice I d) ≤ e*(d+1))
    (hQ : ∀ q∈Q, I ≤ RingHom.ker (aeval ((algebraMap ℝ ℂ) ∘ q.ofLp))) :
    Collinear ℝ (Q : Set (Euc 3)) ∨ Q.card ≤ 10^15 * (2*e) * (P.card.sqrt+1) := by
  obtain ⟨_,hd',hH',htr⟩ := RealContraction.real_curve I hd hH
  exact euclidean P Q hQP hs₀ _ hd' hH' (fun q hq ↦ htr _ (hQ q hq))

/-- The same complex-real bridge works in the spherical gnomonic chart. -/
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

#print axioms Erdos1083.PhysicalCurveCap.euclidean
#print axioms Erdos1083.PhysicalCurveCap.gnomonic
#print axioms Erdos1083.PhysicalCurveCap.euclidean_complex
#print axioms Erdos1083.PhysicalCurveCap.gnomonic_complex
