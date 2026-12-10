import FormalConjecturesUtil

/-! Distance palettes on affine flats and intersections of affine flats with spheres. -/
namespace Erdos1083.DistanceSlice
open Finset
open scoped Finset EuclideanGeometry RealInnerProductSpace
noncomputable section

private theorem injOn_of_scale {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Finset X) (f : X → Y) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ a ∈ P, ∀ b ∈ P, dist (f a) (f b) = c * dist a b) :
    Set.InjOn f (P : Set X) := by
  intro a ha b hb he
  have H := h a ha b hb
  rw [he, dist_self, zero_eq_mul] at H
  exact dist_eq_zero.mp (H.resolve_left hc)

/-- A map scaling all distances on an individual finite set has the same distinct-distance count,
including when the set has less than two points. -/
theorem map_palette {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : Finset X) (f : X → Y) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ a ∈ P, ∀ b ∈ P, dist (f a) (f b) = c * dist a b) :
    by classical exact
    (P.image f).card = P.card ∧
      distanceSet (P.image f) = (distanceSet P).image (c * ·) ∧
      distinctDistances (P.image f) = distinctDistances P := by
  classical
  have hI := injOn_of_scale P f c hc h
  have he : distanceSet (P.image f) = (distanceSet P).image (c * ·) := by
    ext t
    simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨_,_,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hn⟩,rfl⟩
      exact ⟨dist a b,⟨a,b,⟨ha,hb,mt (congrArg f) hn⟩,rfl⟩,(h _ ha _ hb).symm⟩
    · rintro ⟨_,⟨a,b,⟨ha,hb,hn⟩,rfl⟩,rfl⟩
      exact ⟨f a, f b, ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun he => hn (hI ha hb he)⟩,h _ ha _ hb⟩
  refine ⟨Finset.card_image_of_injOn hI,he,?_⟩
  unfold distinctDistances
  rw [he]
  exact Finset.card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ hc h)

theorem subset_palette {X : Type*} [MetricSpace X] {P Q : Finset X} (h : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P := by
  apply Finset.card_le_card
  refine Finset.image_subset_image ?_
  intro ⟨x,y⟩ hxy
  obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp hxy
  exact Finset.mem_offDiag.mpr ⟨h hx,h hy,hn⟩

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Project onto a finite-dimensional Euclidean subspace in coordinates centered at `a`. -/
def chart (V : Submodule ℝ E) (a x : E) : ℝ^(Module.finrank ℝ V) :=
  (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto (x-a))

theorem chart_dist (V : Submodule ℝ E) {a x y : E} (hx : x-a ∈ V) (hy : y-a ∈ V) :
    dist (chart V a x) (chart V a y) = dist x y := by
  unfold chart
  rw [(stdOrthonormalBasis ℝ V).repr.isometry.dist_eq]
  have hx' : V.orthogonalProjectionOnto (x-a) = ⟨x-a,hx⟩ :=
    V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x-a,hx⟩
  have hy' : V.orthogonalProjectionOnto (y-a) = ⟨y-a,hy⟩ :=
    V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y-a,hy⟩
  rw [hx',hy']
  change dist (x-a) (y-a) = _
  exact dist_sub_right ..

theorem chart_norm (V : Submodule ℝ E) {a x : E} (hx : x-a ∈ V) : ‖chart V a x‖ = dist x a := by
  simpa [chart, dist_zero_right] using chart_dist V hx (show a-a ∈ V by simp)

/-- Realize an affine-flat configuration in the standard Euclidean space of its intrinsic ambient
dimension, with the exact same distance palette. -/
theorem affine_copy (P : Finset E) (a : E) (V : Submodule ℝ E) (h : ∀ x ∈ P,x-a ∈ V) :
    ∃ Q : Finset (ℝ^(Module.finrank ℝ V)), Q.card = P.card ∧ distanceSet Q = distanceSet P := by
  classical
  obtain ⟨hc,ht,_⟩ := map_palette P (chart V a) 1 one_ne_zero
    (fun x hx y hy => by simpa using chart_dist V (h _ hx) (h _ hy))
  exact ⟨_,hc,by simpa using ht⟩

/-- Norm on the translated flat after moving the center of an intersecting sphere to its
orthogonal projection. -/
theorem norm_sq_projectedCenter (V : Submodule ℝ E) (p a x : E) (hx : x-a ∈ V) :
    dist x p ^ 2 = dist x (a+V.starProjection (p-a)) ^ 2 + ‖p-a-V.starProjection (p-a)‖^2 := by
  let v := V.starProjection (p-a)
  have hv : v ∈ V := (V.orthogonalProjectionOnto (p-a)).2
  have hor : p-a-v ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal (p-a)
  have hi := (V.mem_orthogonal _).mp hor (x-a-v) (V.sub_mem hx hv)
  have hs := norm_sub_sq_eq_norm_sq_add_norm_sq_real hi
  have h1 : x-a-v - (p-a-v) = x-p := by abel
  have h2 : x-a-v = x-(a+v) := by abel
  rw [h1,h2] at hs
  simpa only [sq,dist_eq_norm,v] using hs

/-- A nontrivial affine planar section of a sphere is a sphere in the standard smaller space,
up to similarity. This version permits an arbitrary center `p` of the original sphere. -/
theorem sphere_copy (P : Finset E) (p a : E) (r : ℝ) (V : Submodule ℝ E)
    (hflat : ∀ x ∈ P, x-a ∈ V) (hsph : ∀ x ∈ P, dist x p = r) :
    P.card ≤ 1 ∨ ∃ Q : Finset (ℝ^(Module.finrank ℝ V)), Q.card = P.card ∧
      distinctDistances Q = distinctDistances P ∧ ∀ y ∈ Q, ‖y‖ = 1 := by
  classical
  by_cases small : P.card ≤ 1
  · exact Or.inl small
  right
  have hP := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨x₀,hx₀⟩ := hP
  let c := a+V.starProjection (p-a)
  have hV (x : E) (hx : x ∈ P) : x-c ∈ V := by
    change x-(a+V.starProjection _) ∈ V
    rw [← sub_sub]
    exact V.sub_mem (hflat _ hx) (V.orthogonalProjectionOnto _).2
  have hr (x : E) (hx : x ∈ P) : dist x c = dist x₀ c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have h₁ := norm_sq_projectedCenter V p a x (hflat _ hx)
    have h₂ := norm_sq_projectedCenter V p a x₀ (hflat _ hx₀)
    rw [hsph _ hx] at h₁; rw [hsph _ hx₀] at h₂
    dsimp [c]; linarith
  have hpos : 0 < dist x₀ c := by
    by_contra! hzero
    have hz := le_antisymm hzero dist_nonneg
    apply small
    exact Finset.card_le_one.mpr fun x hx y hy => (dist_eq_zero.mp ((hr _ hx).trans hz)).trans
      (dist_eq_zero.mp ((hr _ hy).trans hz)).symm
  let u := (dist x₀ c)⁻¹
  have hu : 0 < u := inv_pos.mpr hpos
  let f (x : E) := u • chart V c x
  have hscale (x : E) (hx : x ∈ P) (y : E) (hy : y ∈ P) : dist (f x) (f y) = u * dist x y := by
    rw [show f x = u • chart V c x from rfl, show f y = u • chart V c y from rfl, dist_smul₀, Real.norm_of_nonneg hu.le, chart_dist V (hV _ hx) (hV _ hy)]
  obtain ⟨hc,_,hd⟩ := map_palette P f u hu.ne' hscale
  refine ⟨_,hc,hd,?_⟩
  intro y hy
  have hmem : ∃ x ∈ P, f x = y := by simpa only [Finset.mem_image] using hy
  obtain ⟨x,hx,rfl⟩ := hmem
  rw [show f x = u • chart V c x from rfl, norm_smul, Real.norm_of_nonneg hu.le, chart_norm V (hV _ hx), hr _ hx]
  exact inv_mul_cancel₀ hpos.ne'

/-- A projection fiber in a sphere lies (after similarity) on a unit sphere of codimension
`finrank V` in the original unit sphere; only its intrinsic dimension enters a lower-dimensional
hypothesis. -/
theorem projected_sphere_copy (P : Finset E) (p : E) (r : ℝ) (V : Submodule ℝ E) (z : V)
    (hproj : ∀ x ∈ P, V.orthogonalProjectionOnto x = z) (hsph : ∀ x ∈ P, dist x p = r) :
    P.card ≤ 1 ∨ ∃ Q : Finset (ℝ^(Module.finrank ℝ E - Module.finrank ℝ V)), Q.card = P.card ∧
      distinctDistances Q = distinctDistances P ∧ ∀ y ∈ Q, ‖y‖ = 1 := by
  have hflat (x : E) (hx : x ∈ P) : x - (z:E) ∈ Vᗮ := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    simp [hproj _ hx, V.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hd := V.finrank_add_finrank_orthogonal
  have he : Module.finrank ℝ E - Module.finrank ℝ V = Module.finrank ℝ Vᗮ := by omega
  rw [he]
  exact sphere_copy P p z r Vᗮ hflat hsph

/-- In a polar shell of the ambient unit sphere, projection in the tangent space gives one
additional independent linear constraint (the fixed inner product with `p`). -/
theorem polar_fiber_copy (P : Finset E) (p : E) (hp : p ≠ 0) (t : ℝ)
    (V : Submodule ℝ E) (hV : V ≤ (ℝ ∙ p)ᗮ) (z : V)
    (ht : ∀ x ∈ P, ⟪p,x⟫ = t)
    (hproj : ∀ x ∈ P, V.orthogonalProjectionOnto (x - t • p) = z)
    (hsph : ∀ x ∈ P, ‖x‖ = 1) :
    P.card ≤ 1 ∨ ∃ Q : Finset (ℝ^(Module.finrank ℝ E - (Module.finrank ℝ V + 1))),
      Q.card = P.card ∧ distinctDistances Q = distinctDistances P ∧ ∀ y ∈ Q, ‖y‖ = 1 := by
  classical
  by_cases hP : P.Nonempty
  · obtain ⟨a,ha⟩ := hP
    let U : Submodule ℝ E := (ℝ ∙ p) ⊔ V
    have hflat (x : E) (hx : x ∈ P) : x - a ∈ Uᗮ := by
      rw [show U = (ℝ ∙ p) ⊔ V from rfl, ← Submodule.inf_orthogonal]
      refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
      · simp [inner_sub_right, ht _ hx, ht _ ha]
      · rw [show x-a = (x-t•p) - (a-t•p) by abel, map_sub, hproj _ hx, hproj _ ha, sub_self]
    have hdimU : Module.finrank ℝ U = Module.finrank ℝ V + 1 := by
      have hvd := (ℝ ∙ p).finrank_sup_add_finrank_inf_eq V
      have hdj := Disjoint.mono_right hV (ℝ ∙ p).orthogonal_disjoint
      rw [hdj.eq_bot, finrank_span_singleton hp] at hvd
      simpa [U,Nat.add_comm 1] using hvd
    have hd := U.finrank_add_finrank_orthogonal
    have he : Module.finrank ℝ E - (Module.finrank ℝ V + 1) = Module.finrank ℝ Uᗮ := by omega
    rw [he]
    exact sphere_copy P 0 a 1 Uᗮ hflat (fun x hx => by simpa using hsph x hx)
  · exact Or.inl (by simp [Finset.not_nonempty_iff_eq_empty.mp hP])

/-- A unit sphere in a real one-dimensional Euclidean space has at most two points; this
is also true (with the empty sphere) in dimension zero. -/
theorem unitSphere_small {j : ℕ} (hj : j ≤ 1) (Q : Finset (ℝ^j)) (hQ : ∀ y ∈ Q, ‖y‖=1) :
    Q.card ≤ 2 := by
  classical
  interval_cases j
  · exact (Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b).trans (by decide)
  · let v : ℝ^1 := WithLp.toLp 2 (fun _ => 1)
    apply (Finset.card_le_card (t := {v, -v}) ?_).trans Finset.card_le_two
    intro y hy
    have hv := hQ y hy
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hv
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with he|he
    · apply Finset.mem_insert.mpr; left; apply PiLp.ext; intro i
      rw [Subsingleton.elim i default]
      exact he
    · apply Finset.mem_insert.mpr; right; apply Finset.mem_singleton.mpr; apply PiLp.ext; intro i
      rw [Subsingleton.elim i default]
      exact he

/-- Any sphere meets a flat of dimension at most one in at most two points. -/
theorem small_sphere_slice (P : Finset E) (p a : E) (r : ℝ) (V : Submodule ℝ E)
    (hdim : Module.finrank ℝ V ≤ 1) (hflat : ∀ x ∈ P,x-a ∈ V)
    (hsph : ∀ x ∈ P, dist x p = r) : P.card ≤ 2 := by
  rcases sphere_copy P p a r V hflat hsph with h|⟨Q,hc,_,hu⟩
  · omega
  · exact hc ▸ unitSphere_small hdim Q hu

/-- The finite palette from a single source, now including the zero label. -/
def palette₀ (P : Finset E) : Finset ℝ := by classical exact insert 0 (distanceSet P)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_palette₀ {P : Finset E} {p x : E} (hp : p ∈ P) (hx : x ∈ P) : dist x p ∈ palette₀ P := by
  classical
  by_cases h : x = p
  · simp [palette₀,h]
  · refine Finset.mem_insert.mpr (Or.inr ?_)
    exact Finset.mem_image.mpr ⟨(x,p),Finset.mem_offDiag.mpr ⟨hx,hp,h⟩,rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem fiber_card_bound (P : Finset E) (p : E) (hp : p ∈ P) (B : ℕ)
    (hf : by classical exact ∀ r ∈ palette₀ P, (P.filter fun x => dist x p = r).card ≤ B) :
    P.card ≤ (distinctDistances P+1)*B := by
  classical
  calc P.card = ∑ r ∈ palette₀ P, (P.filter fun x => dist x p = r).card :=
         Finset.card_eq_sum_card_fiberwise (fun x hx => mem_palette₀ hp hx)
       _ ≤ ∑ _ ∈ palette₀ P, B := Finset.sum_le_sum hf
       _ = (palette₀ P).card * B := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_insert_le ..)

/-- An affine line supports at most `2 (s+1)` points of an `s`-distance set. -/
theorem line_mass (P : Finset E) (a : E) (V : Submodule ℝ E)
    (hdim : Module.finrank ℝ V ≤ 1) (hflat : ∀ x ∈ P,x-a ∈ V) :
    P.card ≤ (distinctDistances P+1)*2 := by
  classical
  by_cases h : P.Nonempty
  · obtain ⟨p,hp⟩ := h
    apply fiber_card_bound P p hp 2
    intro r _
    exact small_sphere_slice _ p a r V hdim (fun x hx => hflat _ (Finset.mem_filter.mp hx).1)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- On the unit circle each distance to a given pin occurs at most twice. -/
theorem unit_circle_mass (Q : Finset (ℝ^2)) (hu : ∀ y ∈ Q, ‖y‖ = 1) :
    Q.card ≤ (distinctDistances Q+1)*2 := by
  classical
  by_cases hQ : Q.Nonempty
  · obtain ⟨p,hp⟩ := hQ
    have hp0 : p ≠ 0 := by intro he; have := hu _ hp; simp [he] at this
    apply fiber_card_bound Q p hp 2
    intro r _
    let F := Q.filter fun x => dist x p = r
    by_cases hf : F.Nonempty
    · obtain ⟨a,ha⟩ := hf
      let V : Submodule ℝ (ℝ^2) := (ℝ ∙ p)ᗮ
      have hdim : Module.finrank ℝ V ≤ 1 := by
        have hd := (ℝ ∙ p).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton hp0, finrank_euclideanSpace_fin] at hd
        dsimp only [V]; omega
      apply small_sphere_slice F 0 a 1 V hdim
      · intro x hx
        obtain ⟨hxQ,hxr⟩ := Finset.mem_filter.mp hx
        obtain ⟨haQ,har⟩ := Finset.mem_filter.mp ha
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_right,sub_eq_zero]
        have he : ‖p-x‖^2 = ‖p-a‖^2 := by
          simp only [←dist_eq_norm,dist_comm p x,dist_comm p a,hxr,har]
        simp only [norm_sub_sq_real,hu _ hxQ,hu _ haQ] at he
        linarith
      · intro x hx
        simpa only [dist_zero_right] using hu x (Finset.mem_filter.mp hx).1
    · change F.card ≤ 2
      simp [Finset.not_nonempty_iff_eq_empty.mp hf]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hQ]

/-- A physical Euclidean circle of arbitrary radius and in any Euclidean ambient space has
at most `2 (s+1)` points of an `s`-distance set. -/
theorem circle_mass (P : Finset E) (p a : E) (r : ℝ) (V : Submodule ℝ E)
    (hdim : Module.finrank ℝ V = 2) (hflat : ∀ x ∈ P,x-a ∈ V)
    (hsph : ∀ x ∈ P, dist x p = r) : P.card ≤ (distinctDistances P+1)*2 := by
  rcases sphere_copy P p a r V hflat hsph with hsmall|h
  · omega
  · rw [hdim] at h
    obtain ⟨Q,hc,hd,hu⟩ := h
    simpa [hc,hd] using unit_circle_mass Q hu

end Euclidean
end
end Erdos1083.DistanceSlice
