import Submission.DistanceEstimateImports
import Submission.SimultaneousNormalization
import Submission.LightCayley
import Submission.QuaternionMotions
import Submission.ShiftedDimension
import Submission.Sphere3CountInput

/-! # Study Point Bound and its supporting estimates -/

section File_DistanceSlice
/-  Distance palettes on affine flats and intersections of affine flats with spheres. -/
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
theorem affine_copy (P : Finset E) (a : E) (V : Submodule ℝ E) (h : ∀ x ∈ P,x-a ∈ V) :
    ∃ Q : Finset (ℝ^(Module.finrank ℝ V)), Q.card = P.card ∧ distanceSet Q = distanceSet P := by
  classical
  obtain ⟨hc,ht,_⟩ := map_palette P (chart V a) 1 one_ne_zero
    (fun x hx y hy => by simpa using chart_dist V (h _ hx) (h _ hy))
  exact ⟨_,hc,by simpa using ht⟩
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
theorem small_sphere_slice (P : Finset E) (p a : E) (r : ℝ) (V : Submodule ℝ E)
    (hdim : Module.finrank ℝ V ≤ 1) (hflat : ∀ x ∈ P,x-a ∈ V)
    (hsph : ∀ x ∈ P, dist x p = r) : P.card ≤ 2 := by
  rcases sphere_copy P p a r V hflat hsph with h|⟨Q,hc,_,hu⟩
  · omega
  · exact hc ▸ unitSphere_small hdim Q hu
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
end Euclidean
end
end Erdos1083.DistanceSlice
end File_DistanceSlice

section File_DimensionCap
/-  Intrinsic cardinality bounds for Euclidean configurations and spherical configurations, along -/
namespace Erdos1083.DimensionCap
open Filter
open scoped EuclideanGeometry RealInnerProductSpace
noncomputable section
def Euclidean (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
  ∀ P : Finset (ℝ^d), (P.card:ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((d : ℝ)/2+ε)
def Spherical (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
  ∀ P : Finset (ℝ^(d+1)), (∀ x ∈ P, ‖x‖ = 1) →
    (P.card:ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((d : ℝ)/2+ε)
private def pad {j : ℕ} (x : ℝ^j) : ℝ^(j+1) := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
private theorem pad_dist {j : ℕ} (x y : ℝ^j) : dist (pad x) (pad y) = dist x y := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc, pad, Fin.snoc_castSucc,
    Fin.snoc_last, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
private theorem pad_norm {j : ℕ} (x : ℝ^j) : ‖pad x‖ = ‖x‖ := by
  have hz : pad (0 : ℝ^j) = 0 := by
    ext i
    exact Fin.lastCases (by simp [pad]) (fun i => by simp [pad]) i
  simpa only [hz, dist_zero_right] using pad_dist x 0
theorem raise_copy {j k : ℕ} (hle : j ≤ k) (P : Finset (ℝ^j)) :
    ∃ Q : Finset (ℝ^k), Q.card = P.card ∧ distinctDistances Q = distinctDistances P ∧
      ((∀ x ∈ P, ‖x‖ = 1) → ∀ y ∈ Q, ‖y‖ = 1) := by
  classical
  induction hle with
  | refl => exact ⟨P,rfl,rfl,id⟩
  | step h IH =>
    obtain ⟨Q,hc,hd,hu⟩ := IH
    obtain ⟨hc',_,hd'⟩ := DistanceSlice.map_palette Q pad 1 one_ne_zero
      (fun x _ y _ => by simpa only [one_mul] using pad_dist x y)
    refine ⟨_,hc'.trans hc,hd'.trans hd,?_⟩
    intro hs y hy
    have hy' : ∃ q ∈ Q, pad q = y := by simpa only [Finset.mem_image] using hy
    obtain ⟨q,hq,rfl⟩ := hy'
    exact (pad_norm _).trans (hu hs _ hq)
section Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem Euclidean.flat_bounds {k : ℕ} (h : Euclidean k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → ∀ (a : E) (V : Submodule ℝ E),
      Module.finrank ℝ V ≤ k → (∀ x ∈ Q, x-a ∈ V) →
      (Q.card : ℝ) ≤ C * ((distinctDistances P : ℝ) + 1)^((k : ℝ)/2+ε) := by
  obtain ⟨C,hC,hu⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub a V hd hflat
  obtain ⟨R,hc,hs⟩ := DistanceSlice.affine_copy Q a V hflat
  obtain ⟨T,hc',hs',_⟩ := raise_copy hd R
  have hb := hu T
  rw [hc',hc,hs',show distinctDistances R = distinctDistances Q from congrArg Finset.card hs] at hb
  refine hb.trans ?_
  have hd' : (distinctDistances Q:ℝ) ≤ distinctDistances P := by exact_mod_cast DistanceSlice.subset_palette hsub
  gcongr
theorem Spherical.flat_bounds {k : ℕ} (h : Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → ∀ (a p : E) (r : ℝ) (V : Submodule ℝ E),
      Module.finrank ℝ V ≤ k+1 → (∀ x ∈ Q, x-a ∈ V) → (∀ x ∈ Q, dist x p = r) →
      (Q.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((k:ℝ)/2+ε) := by
  obtain ⟨C,hC,hu⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub a p r V hd hflat hsph
  rcases DistanceSlice.sphere_copy Q p a r V hflat hsph with hs | ⟨R,hc,hs,hn⟩
  · have hbase : 1 ≤ (distinctDistances P:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (distinctDistances P)]
    have := Real.one_le_rpow hbase (show 0 ≤ (k:ℝ)/2+ε by positivity)
    have hq : (Q.card:ℝ) ≤ 1 := by exact_mod_cast hs
    nlinarith
  · obtain ⟨T,hc',hs',hn'⟩ := raise_copy hd R
    have hb := hu T (hn' hn)
    rw [hc',hc,hs',hs] at hb
    refine hb.trans ?_
    have hd' : (distinctDistances Q:ℝ) ≤ distinctDistances P := by exact_mod_cast DistanceSlice.subset_palette hsub
    gcongr
theorem Spherical.tangent_bounds {k : ℕ} (h : Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Finset E), Q ⊆ P → (∀ x ∈ Q, ‖x‖ = 1) →
      ∀ (p : E) (V : Submodule ℝ E), Module.finrank ℝ V ≤ k →
      (∀ x ∈ Q, x-⟪p,x⟫ • p ∈ V) →
      (Q.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((k:ℝ)/2+ε) := by
  obtain ⟨C,hC,hcap⟩ := Spherical.flat_bounds (E:=E) h hε
  refine ⟨C,hC,?_⟩
  intro P Q hsub hQ p V hdim hdir
  let W := V ⊔ ℝ ∙ p
  apply hcap P Q hsub 0 0 1 W
  · have hd := V.finrank_sup_add_finrank_inf_eq (ℝ ∙ p)
    have hl : Module.finrank ℝ (ℝ ∙ p) ≤ 1 := by
      by_cases hz : p = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hz]; simp
      · simp [finrank_span_singleton hz]
    dsimp [W]; omega
  · intro x hx
    rw [sub_zero]
    exact Submodule.mem_sup.mpr ⟨x-⟪p,x⟫ • p, hdir x hx, ⟪p,x⟫ • p,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel ..⟩
  · intro x hx; simpa only [dist_zero_right] using hQ x hx
end Transport
theorem eventual_lower_of_uniform {X : Type*} [MetricSpace X] {a : ℝ} (ha : 0 < a)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset X,
      (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(a⁻¹+δ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n →
      (n:ℝ)^(a-ε) ≤ (distinctDistances P : ℝ) := by
  intro ε hε
  let b := max (a-ε) (a/2)
  have hb : 0 < b := lt_of_lt_of_le (by linarith : (0:ℝ)<a/2) (le_max_right ..)
  have hba : b<a := max_lt (by linarith) (by linarith)
  let q := (a⁻¹+b⁻¹)/2
  have hinv : a⁻¹ < b⁻¹ := (inv_lt_inv₀ ha hb).mpr hba
  have hq : a⁻¹<q := by dsimp [q]; linarith
  have hq' : q<b⁻¹ := by dsimp [q]; linarith
  have hqpos : 0 < q := (inv_pos.mpr ha).trans hq
  have hbq : b*q < 1 := by calc
    _ < b*b⁻¹ := mul_lt_mul_of_pos_left hq' hb
    _ = 1 := mul_inv_cancel₀ hb.ne'
  obtain ⟨C,hC,hcap⟩ := h (q-a⁻¹) (sub_pos.mpr hq)
  rw [show a⁻¹+(q-a⁻¹)=q by ring] at hcap
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1-b*q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_gt_atTop (C*(2:ℝ)^q), eventually_ge_atTop (1:ℕ)] with n hn hn1 P hP
  have hn1' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n:ℝ) := by linarith
  have htarget : (n:ℝ)^b ≤ distinctDistances P := by
    by_contra! hbad
    have hnb := Real.one_le_rpow hn1' hb.le
    have hs : (distinctDistances P:ℝ)+1 ≤ 2*(n:ℝ)^b := by linarith
    have hu := hcap P
    rw [hP] at hu
    have hupper : (n:ℝ) ≤ C*(2:ℝ)^q*(n:ℝ)^(b*q) := calc
      _ ≤ C*((distinctDistances P:ℝ)+1)^q := hu
      _ ≤ C*(2*(n:ℝ)^b)^q := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hnpos.le]; ring
    have hmul := mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hnpos (b*q))
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one] at hmul
    exact (not_lt_of_ge hupper) hmul
  exact (Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left ..)).trans htarget
theorem Euclidean.eventual_lower {d : ℕ} (hd : 0 < d) (h : Euclidean d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^d), P.card=n →
    (n:ℝ)^((2:ℝ)/(d:ℝ)-ε) ≤ distinctDistances P := by
  apply eventual_lower_of_uniform (by positivity)
  simpa only [Euclidean, inv_div] using h
theorem simultaneous (h2 : Euclidean 2 ∧ Spherical 2) (h3 : Euclidean 3 ∧ Spherical 3)
    (hstep : ∀ d : ℕ, 4 ≤ d → (∀ j : ℕ, 2 ≤ j → j < d → Euclidean j ∧ Spherical j) →
      Euclidean d ∧ Spherical d) : ∀ d : ℕ, 2 ≤ d → Euclidean d ∧ Spherical d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hd2 : d=2
    · simpa only [hd2] using h2
    by_cases hd3 : d=3
    · simpa only [hd3] using h3
    exact hstep d (by omega) (fun j hj2 hjd => ih j hjd hj2)
end
end Erdos1083.DimensionCap
end File_DimensionCap

section File_CanonicalFrameField
/-  # A differential field of generic frame parameters -/
namespace Erdos1083.CanonicalFrameField
variable (k I : Type*) [Field k]
abbrev R := FractionRing (MvPolynomial I k)
abbrev F := AlgebraicClosure (R k I)
noncomputable def u : I → F k I :=
  algebraMap (R k I) (F k I) ∘ algebraMap (MvPolynomial I k) (R k I) ∘ MvPolynomial.X
theorem uBasis : IsTranscendenceBasis k (u k I) := by
  let : Algebra.IsAlgebraic (MvPolynomial I k) (R k I) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  exact ((IsTranscendenceBasis.mvPolynomial I k).algebraMap_comp (A := R k I)).algebraMap_comp
    (A := F k I)
theorem uIndependent : AlgebraicIndependent k (u k I) := (uBasis k I).1
variable [CharZero k]
noncomputable def ds : I → Derivation k (F k I) (F k I) :=
  CoordinateDerivations.coordDer (uBasis k I)
@[simp] theorem ds_apply_u [DecidableEq I] (i j : I) :
    ds k I i (u k I j) = if i = j then 1 else 0 :=
  CoordinateDerivations.coordDer_apply_coord (uBasis k I) i j
theorem joint_kernel [IsAlgClosed k] (x : F k I) (hx : ∀ i, ds k I i x = 0) :
    x ∈ Set.range (algebraMap k (F k I)) :=
  (CoordinateDerivations.constants_iff (uBasis k I) x).mp hx
end Erdos1083.CanonicalFrameField
end File_CanonicalFrameField

section File_PositiveFrameBounds
/-  # Rank and wall bounds in the positive canonical frame -/
noncomputable section
namespace Erdos1083.PositiveFrameBounds
open scoped Matrix
open Hilbert BaseSupport CloudCharge MvPolynomial
abbrev F (d : ℕ) := CanonicalFrameField.F ℂ (CayleyCenter.Edge d)
abbrev frame (m : ℕ) := MixedFrameField.signedCayley (0 : Fin (m+1)) (1 : F (m+1))
  (CanonicalFrameField.u ℂ (CayleyCenter.Edge (m+1)))
abbrev project {m : ℕ} (a b : Fin (m+1) → ℂ) :=
  (algebraMap ℂ (F (m+1)) ∘ b) - frame m *ᵥ (algebraMap ℂ (F (m+1)) ∘ a)
abbrev ray {m : ℕ} (u : Fin (m+1) ⊕ Fin (m+1) → ℂ) := project (u ∘ Sum.inr) (u ∘ Sum.inl)
abbrev onRay {m : ℕ} (v : Fin (m+1) → F (m+1)) :
    MvPolynomial (Fin (m+1)) (F (m+1)) →ₐ[F (m+1)] Polynomial (F (m+1)) :=
  aeval fun i => Polynomial.C (v i) * Polynomial.X
structure Bounds (ι : Type*) (m q fee : ℕ) : Prop where
  point : ∀ (E : Finset ι) (a b : ι → Fin (m+1) → ℂ) {s D : ℕ}, 0 < D → s ≤ q*D →
    E.card ≤ D^(m+1) → PointReg (K := F (m+1)) E a b s 1 → PointClip E a b D 1 →
    E.card ≤ fee * imageHilbert (cloud fun i : E => project (a i) (b i)) D
  rays : ∀ (E : Finset ι) (u : ι → Fin (m+1) ⊕ Fin (m+1) → ℂ) {s c D : ℕ},
    0 < D → s ≤ q*D → RayReg (K := F (m+1)) E u s D c → RayClip E u D c →
    ∀ f : MvPolynomial (Fin (m+1)) (F (m+1)), f ≠ 0 → f.totalDegree ≤ D →
    (∀ i ∈ E, onRay (ray (u i)) f = 0) → E.card ≤ fee*c*D^m
end Erdos1083.PositiveFrameBounds
end
end File_PositiveFrameBounds

section File_HouseholderWalls
/-  # From equal-distance packets to projected angular walls -/
noncomputable section
namespace Erdos1083.HouseholderWalls
open MvPolynomial
open scoped BigOperators Matrix
variable {K : Type*} [Field K] {d : ℕ}
abbrev Site (d : ℕ) (K : Type*) := Fin (d+1) → K
abbrev Orient (d : ℕ) (K : Type*) := Fin d → K
abbrev Var (d : ℕ) := Fin d ⊕ Fin (d+1)
def ordinate (w u : Site d K) (v : Orient d K) : Site d K :=
  Fin.cons (u 0 + ∑ j, u j.succ * v j) (fun j ↦ w j.succ - w 0 * v j)
def sheet (w u : Site d K) (v : Orient d K) : Var d → K :=
  Sum.elim v (ordinate w u v)
def flip (x : Site d K) : Site d K := Fin.cons (-x 0) (Fin.tail x)
theorem ordinate_zero (x y : Site d K) : ordinate (y-x) (y+x) 0 = y-flip x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ordinate,flip,Fin.tail_def]
def normSq (x : Site d K) : K := ∑ i, x i ^ 2
def Touch (w u W U : Site d K) : Prop := ∑ i, (U i-u i)*(W i-w i) = 0
lemma touch_of_normSq_eq (x y x' y' : Site d K)
    (he : normSq (y'-y) = normSq (x'-x)) : Touch (y-x) (y+x) (y'-x') (y'+x') := by
  unfold normSq at he
  unfold Touch
  convert sub_eq_zero.mpr he using 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply,Pi.sub_apply]; ring
def slope (s : Site d K) : Orient d K := fun j ↦ s j.succ / s 0
private lemma coordinate_times (s : Site d K) (hs : s 0 ≠ 0) (j : Fin d) :
    slope s j * s 0 = s j.succ := div_mul_cancel₀ _ hs
lemma sheet_slope_eq (w u W U : Site d K) (h : Touch w u W U) (h₀ : (W-w) 0 ≠ 0) :
    sheet w u (slope (W-w)) = sheet W U (slope (W-w)) := by
  have hs (i : Fin d) : slope (W-w) i * (W 0-w 0) = W i.succ-w i.succ :=
    coordinate_times (W-w) h₀ i
  have hz : (U 0 - u 0 + ∑ i : Fin d, (U i.succ-u i.succ)*slope (W-w) i) *
      (W 0 - w 0) = 0 := by
    unfold Touch at h
    rw [Fin.sum_univ_succ] at h
    rw [add_mul,Finset.sum_mul]
    simpa only [mul_assoc,hs] using h
  have haz := (mul_eq_zero.mp hz).resolve_right h₀
  funext i
  rcases i with j | j
  · rfl
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change u 0 + ∑ i, u i.succ * slope (W-w) i = U 0 + ∑ i, U i.succ * slope (W-w) i
      simp_rw [sub_mul,Finset.sum_sub_distrib] at haz
      linear_combination -haz
    · change w k.succ - w 0 * slope (W-w) k = W k.succ - W 0 * slope (W-w) k
      linear_combination hs k
def graphVar (w u : Site d K) : Var d → MvPolynomial (Fin d) K :=
  Sum.elim X (Fin.cons (C (u 0) + ∑ j, C (u j.succ) * X j)
    (fun j ↦ C (w j.succ) - C (w 0) * X j))
@[simp] lemma eval_graphVar (w u : Site d K) (v : Orient d K) (i : Var d) :
    eval v (graphVar w u i) = sheet w u v i := by
  rcases i with j | j
  · simp [graphVar,sheet]
  · refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [graphVar,sheet,ordinate]
lemma graphVar_degree (w u : Site d K) (i : Var d) : (graphVar w u i).totalDegree ≤ 1 := by
  have hcx (c : K) (j : Fin d) : (C c * X j).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  rcases i with j | j
  · simp [graphVar]
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · dsimp [graphVar]
      exact (totalDegree_add _ _).trans (max_le (by simp)
        (totalDegree_finsetSum_le fun j _ ↦ hcx _ j))
    · dsimp [graphVar]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (hcx _ _))
def restrict (w u : Site d K) := bind₁ (graphVar w u)
lemma eval_restrict (w u : Site d K) (v : Orient d K) (p : MvPolynomial (Var d) K) :
    eval v (restrict w u p) = eval (sheet w u v) p := by
  change eval₂Hom (RingHom.id K) v (bind₁ _ p) = _
  rw [eval₂Hom_bind₁]
  exact congrArg (fun f : Var d → K ↦ eval f p) (funext (fun i ↦ eval_graphVar w u v i))
lemma degree_restrict (w u : Site d K) (p : MvPolynomial (Var d) K) :
    (restrict w u p).totalDegree ≤ p.totalDegree := by
  change (eval₂ C (graphVar w u) p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  calc
    _ ≤ (C (coeff a p) : MvPolynomial (Fin d) K).totalDegree +
        (∏ i ∈ a.support, graphVar w u i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (totalDegree_pow ..).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (a i) (graphVar_degree w u i))
    _ ≤ _ := le_totalDegree ha
def toWall (p : MvPolynomial (Fin d) K) (D : ℕ) : MvPolynomial (Fin (d+1)) K :=
  X 0 * ∑ a ∈ p.support, X 0 ^ (D - ∑ i ∈ a.support, a i) *
    (C (coeff a p) * ∏ i ∈ a.support, X i.succ ^ a i)
lemma homogeneous_toWall (p : MvPolynomial (Fin d) K) {D : ℕ} (hD : p.totalDegree ≤ D) :
    (toWall p D).IsHomogeneous (D+1) := by
  unfold toWall
  rw [Nat.add_comm D 1]
  apply (isHomogeneous_X K (0 : Fin (d+1))).mul
  apply IsHomogeneous.sum
  intro a ha
  have haD : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hD
  convert (isHomogeneous_X_pow (R:=K) (0 : Fin (d+1)) (D - ∑ i ∈ a.support, a i)).mul
    ((IsHomogeneous.prod a.support _ _ (fun i _ ↦ isHomogeneous_X_pow (R:=K) i.succ (a i))).C_mul
      (coeff a p)) using 1
  omega
lemma eval_toWall (p : MvPolynomial (Fin d) K) {D : ℕ} (hD : p.totalDegree ≤ D)
    (t : K) (v : Orient d K) :
    eval (Fin.cons t (t • v)) (toWall p D) = t^(D+1) * eval v p := by
  rw [toWall,map_mul,eval_X,Fin.cons_zero,map_sum,eval_eq v p,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have haD : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hD
  simp only [map_mul,map_pow,eval_X,Fin.cons_zero,eval_C,map_prod,Fin.cons_succ,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [pow_succ]
  calc
    _ = (t^(D - ∑ i ∈ a.support, a i)*t^(∑ i ∈ a.support, a i))*t *
      (coeff a p * ∏ i ∈ a.support, v i ^ a i) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel haD]
lemma eval_toWall_boundary (p : MvPolynomial (Fin d) K) (D : ℕ) {v : Site d K} (hv : v 0=0) :
    eval v (toWall p D) = 0 := by simp [toWall,hv]
lemma toWall_ne_zero [Infinite K] (p : MvPolynomial (Fin d) K) {D : ℕ}
    (hp : p ≠ 0) (hD : p.totalDegree ≤ D) : toWall p D ≠ 0 := by
  intro h
  apply hp; apply MvPolynomial.funext; intro v
  have hv := eval_toWall p hD 1 v
  simpa [h] using hv.symm
def onRay (v : Site d K) : MvPolynomial (Fin (d+1)) K →ₐ[K] Polynomial K :=
  aeval fun i ↦ Polynomial.C (v i) * Polynomial.X
lemma onRay_eq_zero_of_eval [Infinite K] {v : Site d K} (p : MvPolynomial (Fin (d+1)) K)
    (h : ∀ t : K, eval (t • v) p = 0) : onRay v p = 0 := by
  apply Polynomial.funext; intro t
  change Polynomial.eval t (eval₂ Polynomial.C (fun i ↦ Polynomial.C (v i) * Polynomial.X) p) = _
  have ht := h t
  rw [eval_eq] at ht
  rw [eval₂_eq]
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_zero,Polynomial.eval_prod,Polynomial.eval_pow,Pi.smul_apply,smul_eq_mul,
    mul_comm t (v _)] using ht
theorem crossing_wall [Infinite K] (w u : Site d K) (p : MvPolynomial (Var d) K)
    {D : ℕ} (hD : p.totalDegree ≤ D) (hred : restrict w u p ≠ 0) :
    ∃ f : MvPolynomial (Fin (d+1)) K, f ≠ 0 ∧ f.IsHomogeneous (D+1) ∧
      ∀ W U : Site d K, restrict W U p = 0 → Touch w u W U → onRay (W-w) f = 0 := by
  let r := restrict w u p
  have hr : r.totalDegree ≤ D := (degree_restrict w u p).trans hD
  refine ⟨toWall r D,toWall_ne_zero _ hred hr,homogeneous_toWall _ hr,?_⟩
  intro W U hz hWU
  apply onRay_eq_zero_of_eval
  intro t
  let s := W-w
  by_cases h₀ : s 0=0
  · exact eval_toWall_boundary r D (by change t * s 0 = 0; simp [h₀])
  · let v := slope s
    have he : t • (W-w) = Fin.cons (t*s 0) ((t*s 0) • v) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      change t * s j.succ = t*s 0 * v j
      have hw := coordinate_times s h₀ j
      change v j * s 0 = s j.succ at hw
      rw [← hw]; ring
    have hpt := sheet_slope_eq w u W U hWU h₀
    change sheet w u v = sheet W U v at hpt
    have hx : eval v r = 0 := by
      rw [show r = restrict w u p from rfl,eval_restrict,hpt,← eval_restrict,hz,map_zero]
    rw [he, eval_toWall r hr, hx, mul_zero]
variable {ι : Type*}
def InClosure (w u : ι → Site d K) (D : ℕ) (B : Finset ι) (z : ι) : Prop :=
  ∀ p : MvPolynomial (Var d) K, p.totalDegree ≤ D →
    (∀ b ∈ B, restrict (w b) (u b) p = 0) → restrict (w z) (u z) p = 0
theorem wall_of_not_inClosure [Infinite K] {w u : ι → Site d K} {D : ℕ} {B : Finset ι}
    {z : ι} (hz : ¬InClosure w u D B z) :
    ∃ f : MvPolynomial (Fin (d+1)) K, f ≠ 0 ∧ f.IsHomogeneous (D+1) ∧
      ∀ b ∈ B, Touch (w z) (u z) (w b) (u b) → onRay (w b - w z) f = 0 := by
  classical
  rw [InClosure] at hz
  push Not at hz
  obtain ⟨p,hD,hB,hred⟩ := hz
  obtain ⟨f,hf,hh,h⟩ := crossing_wall (w z) (u z) p hD hred
  exact ⟨f,hf,hh,fun b hb ↦ h (w b) (u b) (hB _ hb)⟩
lemma normSq_mulVec (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1)
    (x : Site d K) : normSq (M *ᵥ x) = normSq x := by
  simp only [normSq,sq]
  change (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hM,Matrix.one_mulVec]
lemma touch_of_rotated_eq (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1)
    (x y x' y' : Site d K) (he : normSq (y'-y) = normSq (x'-x)) :
    Touch (y-M *ᵥ x) (y+M *ᵥ x) (y'-M *ᵥ x') (y'+M *ᵥ x') := by
  apply touch_of_normSq_eq
  simpa only [← Matrix.mulVec_sub,normSq_mulVec M hM] using he
def AngularCap (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (x y : ι → Site d K)
    (R : ι → ι → Prop) (D b : ℕ) : Prop :=
  ∀ z ∈ U, ∀ A ⊆ U, (∀ t ∈ A, R z t) → ∀ f : MvPolynomial (Fin (d+1)) K,
    f ≠ 0 → f.totalDegree ≤ D →
    (∀ t ∈ A, onRay ((y t-y z) - M *ᵥ (x t-x z)) f = 0) → A.card ≤ b
theorem large_rows_le [Infinite K] (U : Finset ι)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1) (x y : ι → Site d K)
    (R : ι → ι → Prop) [DecidableRel R] (D b c : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, R z t → normSq (y t-y z) = normSq (x t-x z))
    (hcap : AngularCap U M x y R (D+1) b)
    (B : Finset ι) (hB : B ⊆ U)
    (hc : ∀ Z ⊆ U, (∀ z ∈ Z, InClosure (fun z ↦ y z-M *ᵥ x z)
        (fun z ↦ y z+M *ᵥ x z) D B z) → Z.card ≤ c*B.card) :
    (U.filter (fun z ↦ b < (B.filter (R z)).card)).card ≤ c*B.card := by
  classical
  apply hc _ (Finset.filter_subset _ _)
  intro z hz
  obtain ⟨hzU,hr⟩ := Finset.mem_filter.mp hz
  by_contra hn
  obtain ⟨f,hf,hhom,hwall⟩ := wall_of_not_inClosure hn
  let A := B.filter (R z)
  have hAU : A ⊆ U := (Finset.filter_subset _ _).trans hB
  have ha : A.card ≤ b := by
    apply hcap z hzU A hAU (fun _ hp ↦ (Finset.mem_filter.mp hp).2) f hf hhom.totalDegree_le
    intro t ht
    obtain ⟨htB,htR⟩ := Finset.mem_filter.mp ht
    have ht' := hwall t htB (touch_of_rotated_eq M hM (x z) (y z) (x t) (y t) (he _ hzU _ (hB htB) htR))
    rwa [Matrix.mulVec_sub,show (y t-y z)-(M *ᵥ x t-M *ᵥ x z)=
      (y t-M *ᵥ x t)-(y z-M *ᵥ x z) by abel]
  exact (Nat.not_lt.mpr ha) hr
end Erdos1083.HouseholderWalls
end
end File_HouseholderWalls

section File_EdgeThinning
/-  # Directed incidence bounds from small exceptional closures -/
namespace Erdos1083.EdgeThinning
open Finset
variable {α β : Type*} [DecidableEq β]
def mass (R : α → Finset β) (Y : Finset β) (x : α) : ℕ :=
  ∑ y ∈ Y, if y ∈ R x then 1 else 0
def part {b : ℕ} (R : α → Finset β) (Y : Finset β) (col : β → Fin b) (x : α) (j : Fin b) : ℕ :=
  ∑ y ∈ Y, if y ∈ R x ∧ col y = j then 1 else 0
theorem sum_part {b : ℕ} (R : α → Finset β) (Y : Finset β) (col : β → Fin b) (x : α) :
    ∑ j, part R Y col x j = mass R Y x := by
  simp only [part, mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : y ∈ R x <;> simp [h]
private theorem sq_update {b : ℕ} (v : Fin b → ℕ) (j : Fin b) (h : ℕ) :
    (∑ l, (v l + if j=l then h else 0)^2) = (∑ l, (v l)^2) + 2*(v j*h) + h^2 := by
  simp only [add_sq, Finset.sum_add_distrib]
  congr 1
  · congr 1
    simp [mul_ite, mul_assoc]
  · simp [ite_pow]
theorem exists_coloring (R : α → Finset β) (G : Finset α) (Y : Finset β) (b : ℕ) (hb : 0 < b) :
    ∃ col : β → Fin b, b * (∑ x ∈ G, ∑ j, (part R Y col x j)^2) ≤
      ∑ x ∈ G, ((mass R Y x)^2 + b*(mass R Y x)) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hb⟩, by simp [part, mass]⟩
  | insert y S hy ih =>
    obtain ⟨col, hc⟩ := ih
    let h := fun x => if y ∈ R x then 1 else 0
    let u := part R S col
    let d := mass R S
    let cost (j : Fin b) := ∑ x ∈ G, u x j * h x
    have hC : ∑ j, cost j = ∑ x ∈ G, d x * h x := by
      simp only [cost]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
      intro x hx; rw [← Finset.sum_mul, sum_part]
    obtain ⟨j, hj, hl⟩ := Finset.exists_min_image (univ : Finset (Fin b)) cost ⟨⟨0,hb⟩, mem_univ _⟩
    have hlo := Finset.card_nsmul_le_sum univ cost (cost j) hl
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC] at hlo
    let c := Function.update col y j
    have hpart (x l) : part R (insert y S) c x l = u x l + if j=l then h x else 0 := by
      rw [part, Finset.sum_insert hy, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro w hw
        have hn : w ≠ y := fun e => hy (e ▸ hw)
        simp [c, Function.update_of_ne hn]
      · by_cases hh : y ∈ R x <;> by_cases h' : j=l <;> simp [h, c, hh, h']
    have hmass (x) : mass R (insert y S) x = d x + h x := by
      rw [mass, Finset.sum_insert hy, add_comm]; rfl
    have hpow (x) : (h x)^2 = h x := by by_cases hh : y ∈ R x <;> simp [h, hh]
    refine ⟨c, ?_⟩
    simp_rw [hpart, sq_update, hmass, add_sq, mul_add, hpow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hc ⊢
    change b * ((∑ x ∈ G, ∑ l, u x l ^ 2) + 2 * cost j + (∑ x ∈ G, h x)) ≤ _
    change b * (∑ x ∈ G, ∑ l, u x l ^ 2) ≤ (∑ x ∈ G, d x ^ 2) + b * (∑ x ∈ G, d x) at hc
    have hsum2 : (∑ x ∈ G, 2 * d x * h x) = 2 * ∑ x ∈ G, d x * h x := by
      simp only [mul_assoc, Finset.mul_sum]
    rw [hsum2]
    change b * cost j ≤ ∑ x ∈ G, d x * h x at hlo
    rw [mul_add, mul_add, mul_left_comm b 2]
    have hfinal := Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 2 hlo)) (le_refl (b * ∑ x ∈ G, h x))
    omega
def ClosureBound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c : ℕ) : Prop :=
  ∀ T ⊆ Y, (G.filter (fun x => D < mass R T x)).card ≤ c*T.card
theorem ClosureBound.subset {R : α → Finset β} {G G' : Finset α} {Y : Finset β} {D c : ℕ}
    (h : ClosureBound R G Y D c) (hG : G' ⊆ G) : ClosureBound R G' Y D c :=
  fun T hT => (card_le_card (filter_subset_filter _ hG)).trans (h T hT)
theorem mass_eq_card (R : α → Finset β) (Y : Finset β) (x : α) :
    mass R Y x = (Y.filter (· ∈ R x)).card := (card_filter _ _).symm
theorem bin_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c b : ℕ) (hb : 0 < b)
    (h : ClosureBound R G Y D c)
    (hmin : ∀ x ∈ G, 2*b*(D+1) ≤ mass R Y x)
    (hmax : ∀ x ∈ G, mass R Y x ≤ 4*b*(D+1)) :
    (∑ x ∈ G, mass R Y x) ≤ 20*c*Y.card*(D+1) := by
  classical
  obtain ⟨col, hc⟩ := exists_coloring R G Y b hb
  let s (p : α × Fin b) := part R Y col p.1 p.2
  let A := G ×ˢ (univ : Finset (Fin b))
  let H := A.filter (fun p => D < s p)
  let E := ∑ x ∈ G, mass R Y x
  have hpart (x j) : part R Y col x j = mass R (Y.filter (col · = j)) x := by
    simp only [part, mass, Finset.sum_filter]; apply sum_congr rfl; intro y hy
    by_cases hy' : col y = j <;> simp [hy']
  have hH : H.card ≤ c*Y.card := by
    calc H.card = ∑ j, (G.filter (fun x => D < part R Y col x j)).card := by
                      rw [card_filter, sum_product, Finset.sum_comm]; simp only [s, card_filter]
         _ ≤ ∑ j : Fin b, c*(Y.filter (col · = j)).card := by
                      apply sum_le_sum; intro j _; simp_rw [hpart]; exact h _ (filter_subset _ _)
         _ = c * Y.card := by
                      rw [← Finset.mul_sum, ← card_eq_sum_card_fiberwise (f := col)
                        (s := Y) (t := univ) (fun _ _ => mem_univ _)]
  have hE : (∑ p ∈ A, s p) = E := by rw [sum_product]; simp [s, E, sum_part]
  have hlow : (∑ p ∈ A with ¬D < s p, s p) ≤ G.card*b*D := by
    calc _ ≤ (A.filter (fun p => ¬D < s p)).card • D :=
             sum_le_card_nsmul _ s D (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
         _ ≤ A.card • D := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
         _ = _ := by simp [A]
  have hrows : G.card*(2*b*(D+1)) ≤ E := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using (sum_le_sum hmin)
  have hmass : E ≤ 2*(∑ p ∈ H, s p) := by
    have htot := sum_filter_add_sum_filter_not A (fun p => D < s p) s
    rw [hE] at htot; change (∑ p ∈ H, s p) + _ = E at htot
    calc E = E + E - E := by omega
         _ ≤ 2*(∑ p ∈ H, s p) := by
           have h0 : 2*(G.card*b*D) ≤ G.card*(2*b*(D+1)) := by nlinarith
           omega
  have hsec : (∑ p ∈ H, (s p)^2) ≤ 5*(D+1)*E := by
    apply (sum_le_sum_of_subset (filter_subset _ _)).trans
    apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    calc b*(∑ p ∈ A, (s p)^2) = b*(∑ x ∈ G, ∑ j, (part R Y col x j)^2) := by rw [sum_product]
         _ ≤ _ := hc
         _ ≤ ∑ x ∈ G, (b*(5*(D+1)))*(mass R Y x) := by
            apply sum_le_sum; intro x hx
            have hm := Nat.mul_le_mul_right (mass R Y x) (hmax x hx); nlinarith
         _ = b*(5*(D+1)*E) := by rw [← Finset.mul_sum]; ring
  have hcs : (∑ p ∈ H, s p)^2 ≤ H.card*(∑ p ∈ H, (s p)^2) := sq_sum_le_card_mul_sum_sq
  by_cases he : E=0
  · change E ≤ _; omega
  apply Nat.le_of_mul_le_mul_right (c := E) _ (Nat.pos_of_ne_zero he)
  calc E*E = E^2 := (sq E).symm
       _ ≤ (2*(∑ p ∈ H, s p))^2 := Nat.pow_le_pow_left hmass 2
       _ ≤ 4*((c*Y.card)*(5*(D+1)*E)) := by
         rw [mul_pow]; exact Nat.mul_le_mul_left 4 (hcs.trans (Nat.mul_le_mul hH hsec))
       _ = _ := by ring
private theorem range_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c k : ℕ)
    (h : ClosureBound R G Y D c) (hmax : ∀ x ∈ G, mass R Y x ≤ 2*(2^k)*(D+1)) :
    (∑ x ∈ G, mass R Y x) ≤ 2*G.card*(D+1) + 20*k*c*Y.card*(D+1) := by
  classical
  induction k generalizing G with
  | zero =>
    calc _ ≤ G.card • (2 * 2^0 * (D+1)) := sum_le_card_nsmul _ _ _ hmax
         _ = _ := by simp; ring
  | succ k ih =>
    let P := fun x => mass R Y x ≤ 2*(2^k)*(D+1)
    let L := G.filter P
    let H := G.filter (fun x => ¬P x)
    have hs := sum_filter_add_sum_filter_not G P (mass R Y)
    change (∑ x ∈ L, mass R Y x) + (∑ x ∈ H, mass R Y x) = _ at hs
    have hL : L ⊆ G := filter_subset _ _
    have hH : H ⊆ G := filter_subset _ _
    have h1 := ih L (h.subset hL) (fun x hx => (mem_filter.mp hx).2)
    have h2 := bin_bound R H Y D c (2^k) (by positivity) (h.subset hH)
      (fun x hx => le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hx).2))
      (fun x hx => by have hm := hmax x (hH hx); rw [pow_succ] at hm; nlinarith)
    rw [← hs]; apply (Nat.add_le_add h1 h2).trans
    have hsmall := Nat.mul_le_mul_right (2*(D+1)) (card_le_card hL); nlinarith
theorem edge_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c : ℕ)
    (h : ClosureBound R G Y D c) :
    (∑ x ∈ G, mass R Y x) ≤ 2*G.card*(D+1) + 20*(Nat.log 2 Y.card+1)*c*Y.card*(D+1) := by
  apply range_bound _ _ _ _ _ _ h; intro x _
  have hY := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y.card
  calc mass R Y x = _ := mass_eq_card _ _ _
       _ ≤ Y.card := card_le_card (filter_subset _ _)
       _ ≤ (2^(Nat.log 2 Y.card+1)) := hY.le
       _ ≤ _ := by generalize (2^(Nat.log 2 Y.card+1)) = b; nlinarith
theorem edge_card (R : α → Finset β) (G : Finset α) (Y : Finset β) :
    ((G ×ˢ Y).filter (fun p => p.2 ∈ R p.1)).card = ∑ x ∈ G, mass R Y x := by
  rw [card_filter, sum_product]; rfl
variable {X γ : Type*} [MetricSpace X] [DecidableEq X]
def switchPairs (t : (X × X) × (X × X)) : (X × X) × (X × X) :=
  ((t.1.1,t.2.1), (t.1.2,t.2.2))
omit [MetricSpace X] [DecidableEq X] in
private theorem switch_injective : Function.Injective (switchPairs (X := X)) :=
  fun _ _ h => congrArg switchPairs h
theorem good_segment_bound (P : Finset X) (S : Finset (X×X)) (hS : S ⊆ P.offDiag)
    (R : (X×X) → Finset (X×X)) (E : Finset γ) (C : γ → Finset (X×X)) (D c : ℕ)
    (h : ClosureBound R (P ×ˢ P) (P ×ˢ P) D c)
    (hcover : ∀ a ∈ S, ∀ b ∈ S, dist a.1 a.2 = dist b.1 b.2 →
      (a.2,b.2) ∈ R (a.1,b.1) ∨ ∃ e ∈ E, (a.1,b.1) ∈ C e ∧ (a.2,b.2) ∈ C e) :
    S.card^2 ≤ distinctDistances P * (2*P.card^2*(D+1) +
      20*(Nat.log 2 (P.card^2)+1)*c*P.card^2*(D+1) + ∑ e ∈ E, (C e).card^2) := by
  classical
  let U := P ×ˢ P
  let W := (U ×ˢ U).filter (fun p => p.2 ∈ R p.1)
  let K := E.biUnion (fun e => C e ×ˢ C e)
  let d (p : X × X) := dist p.1 p.2
  let H := (S ×ˢ S).filter (fun p => d p.1 = d p.2)
  have hs (p) (hp : p ∈ S) : d p ∈ distanceSet P := mem_image_of_mem _ (hS hp)
  have hcoll : S.card^2 ≤ distinctDistances P * H.card := by
    have hrows := card_eq_sum_card_fiberwise (s := S) (f := d) hs
    have hmass := card_eq_sum_card_fiberwise (s := H) (f := fun p => d p.1)
      (t := distanceSet P) (fun p hp => hs _ (mem_product.mp (mem_filter.mp hp).1).1)
    have hfib (t) : (H.filter (fun p => d p.1 = t)) = S.filter (d · = t) ×ˢ S.filter (d · = t) := by
      ext ⟨p,q⟩; simp only [H, mem_filter, mem_product]; aesop
    simp_rw [hfib, card_product, ← sq] at hmass
    rw [distinctDistances, hrows, hmass]; exact sq_sum_le_card_mul_sum_sq
  have hh : H.card ≤ W.card + K.card := by
    apply (card_le_card_of_injOn switchPairs ?_ switch_injective.injOn).trans (card_union_le W K)
    rintro ⟨p,q⟩ hpq
    obtain ⟨hmem,hD⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hmem
    obtain ⟨hp1,hp2,_⟩ := mem_offDiag.mp (hS hp)
    obtain ⟨hq1,hq2,_⟩ := mem_offDiag.mp (hS hq)
    rcases hcover p hp q hq hD with h0 | ⟨e, he, h1, h2⟩
    · apply mem_union_left; exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨hp1,hq1⟩,mem_product.mpr ⟨hp2,hq2⟩⟩, h0⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_product.mpr ⟨h1,h2⟩⟩)
  have hW := edge_bound R U U D c h
  rw [← edge_card] at hW
  change W.card ≤ 2*U.card*(D+1) + 20*(Nat.log 2 U.card+1)*c*U.card*(D+1) at hW
  have hU : U.card = P.card^2 := by rw [card_product, sq]
  rw [hU] at hW
  have hK : K.card ≤ ∑ e ∈ E, (C e).card^2 := by simpa only [card_product, ← sq] using
      (card_biUnion_le (s := E) (t := fun e => C e ×ˢ C e))
  exact hcoll.trans (Nat.mul_le_mul_left _ (hh.trans (Nat.add_le_add hW hK)))
end Erdos1083.EdgeThinning
end File_EdgeThinning

section File_ActualAngularEnergy
/-  # Segment energy from angular caps and small packet closures -/
namespace Erdos1083.ActualAngularEnergy
open HouseholderWalls
open scoped BigOperators Finset Matrix
variable {K : Type*} [Field K] [Infinite K] {d : ℕ}
theorem closureBound_of_angularCap {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hM : Mᵀ * M = 1)
    (x y : ι → Site d K) (R : ι → Finset ι) (D b c : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, t ∈ R z → normSq (y t - y z) = normSq (x t - x z))
    (hcap : AngularCap U M x y (fun z t ↦ t ∈ R z) (D + 1) b)
    (hc : ∀ B ⊆ U, ∀ Z ⊆ U,
      (∀ z ∈ Z, InClosure (fun t ↦ y t - M *ᵥ x t) (fun t ↦ y t + M *ᵥ x t) D B z) →
        Z.card ≤ c * B.card) :
    EdgeThinning.ClosureBound R U U b c := by
  intro B hB
  simpa only [EdgeThinning.mass_eq_card] using
    large_rows_le U M hM x y (fun z t ↦ t ∈ R z) D b c he hcap B hB (hc B hB)
end Erdos1083.ActualAngularEnergy
end File_ActualAngularEnergy

section File_FrameBasisBlock
/-  # A full-rank polynomial evaluation block over any field -/
noncomputable section
namespace Erdos1083.WallBasis
open MvPolynomial Module Finset BaseSupport Hilbert
def Interpolates {F : Type*} [Field F] {ι σ : Type*} (x : ι → σ → F) (D : ℕ) : Prop :=
  ∀ f : ι → F, ∃ p : MvPolynomial σ F, p.totalDegree ≤ D ∧ ∀ i, eval (x i) p = f i
variable {K σ α : Type*} [Field K]
abbrev rankOn (z : α → σ → K) (V : Finset α) (D : ℕ) :=
  imageHilbert (cloud fun i : V => z i.val) D
private theorem rankOn_eq (z : α → σ → K) (V : Finset α) (D : ℕ) :
    rankOn z V D = finrank K (Submodule.span K ((fun i => row D (z i)) '' (V : Set α))) := by
  rw [rankOn, cloud_hilbert_eq_row_rank, Set.image_eq_range]
  rfl
theorem exists_basis_block (z : α → σ → K) (V : Finset α) (D : ℕ) :
    ∃ W ⊆ V, W.card = rankOn z V D ∧ Interpolates (fun i : W => z i.val) D := by
  classical
  let r (i : α) := row D (z i)
  obtain ⟨S, hS, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K r) (Set.empty_subset (↑V : Set α))
  let W := (V.finite_toSet.subset hS).toFinset
  have hW : (↑W : Set α) = S := (V.finite_toSet.subset hS).coe_toFinset
  have hWV : W ⊆ V := by apply Finset.coe_subset.mp; rwa [hW]
  have hspan : Submodule.span K (r '' (↑V : Set α)) = Submodule.span K (r '' (W : Set α)) := by
    rw [hW]
    exact Submodule.span_eq_of_le _ hs (Submodule.span_mono (Set.image_mono hS))
  have hli : LinearIndepOn K r (↑W : Set α) := hW.symm ▸ hi
  have hr : finrank K (Submodule.span K (r '' (W : Set α))) = W.card := by
    rw [Set.image_eq_range, finrank_span_eq_card hli]
    change Fintype.card W = W.card
    simp
  refine ⟨W, hWV, ?_, ?_⟩
  · rw [rankOn_eq]
    change W.card = finrank K (Submodule.span K (r '' (V : Set α)))
    rw [hspan, hr]
  · let ev := cloud (fun i : W => z i.val)
    have hdim : imageHilbert ev D = W.card := (rankOn_eq z W D).trans hr
    have htop : filteredImage ev D = ⊤ := Submodule.eq_top_of_finrank_eq
      (hdim.trans (by simp))
    intro f
    have hf : f ∈ filteredImage ev D := htop.symm ▸ Submodule.mem_top
    obtain ⟨p, hp, he⟩ := hf
    exact ⟨p, (mem_restrictTotalDegree ..).mp hp, congrFun he⟩
end Erdos1083.WallBasis
end
end File_FrameBasisBlock

section File_HouseholderEnergy
/-  # Hereditary translated ranks and the final ordered-segment energy -/
noncomputable section
namespace Erdos1083.HouseholderEnergy
open MvPolynomial HouseholderWalls WallBasis
open scoped Finset BigOperators Matrix
variable {K : Type*} [Field K] {d : ℕ} {ι : Type*}
def flipPol : MvPolynomial (Fin (d+1)) K →ₐ[K] MvPolynomial (Fin (d+1)) K :=
  bind₁ (Fin.cons (-X 0) (fun i ↦ X i.succ))
lemma eval_flipPol (x : Site d K) (p : MvPolynomial (Fin (d+1)) K) :
    eval x (flipPol p) = eval (flip x) p := by
  change eval₂Hom (RingHom.id K) x (bind₁ _ p) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun x : Site d K ↦ eval x p)
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change eval x (-X 0) = -x 0
    simp
  · exact eval_X _
lemma degree_flipPol (p : MvPolynomial (Fin (d+1)) K) :
    (flipPol p).totalDegree ≤ p.totalDegree := by
  let g : Fin (d+1) → MvPolynomial (Fin (d+1)) K := Fin.cons (-X 0) (fun i ↦ X i.succ)
  have hg (i) : (g i).totalDegree ≤ 1 := Fin.cases (by simp [g]) (fun j ↦ by simp [g]) i
  change (eval₂ C g p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  calc
    _ ≤ (C (coeff a p) : MvPolynomial (Fin (d+1)) K).totalDegree +
        (∏ i ∈ a.support, g i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (totalDegree_pow ..).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (a i) (hg i))
    _ ≤ _ := le_totalDegree ha
@[simp] theorem flip_ordinate_zero (x y : Site d K) :
    flip (ordinate (y-x) (y+x) 0) = flip y - x := by
  rw [ordinate_zero]; funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [HouseholderWalls.flip]; ring
  · simp [HouseholderWalls.flip,Fin.tail_def]
def coords (w u : Site d K) (i : Fin (d+1)) : MvPolynomial (Fin d) K :=
  graphVar w u (.inr i)
lemma graph_eq (w u : Site d K) : PacketClosure.graph (coords w u) = restrict w u := by
  rw [PacketClosure.graph,restrict,← aeval_eq_bind₁]
  apply congrArg (fun g : Var d → MvPolynomial (Fin d) K ↦ aeval g)
  funext i; cases i <;> rfl
def proj (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (x y : ι → Site d K) (z : ι) : Site d K :=
  flip (y z) - M *ᵥ (x z)
def PointRanks (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (x y : ι → Site d K) (k D : ℕ) : Prop :=
  ∀ V ⊆ U, V.card ≤ k * rankOn (proj M x y) V D
def loss (d k : ℕ) : ℕ := k * (2*(d+1)+1)^d
theorem small_closure (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (x y : ι → Site d K) (k D : ℕ) (hr : PointRanks U M x y k D)
    (B Z : Finset ι) (hZ : Z ⊆ U)
    (hc : ∀ z ∈ Z, InClosure (fun t ↦ y t - M *ᵥ x t) (fun t ↦ y t + M *ᵥ x t) (2*D) B z) :
    Z.card ≤ loss d k * B.card := by
  classical
  let w := fun z ↦ y z - M *ᵥ x z
  let u := fun z ↦ y z + M *ᵥ x z
  let g := fun z ↦ coords (w z) (u z)
  have hlin (b : ι) (_ : b ∈ B) (j) : (g b j).totalDegree ≤ 1 := graphVar_degree _ _ _
  have hs : PacketClosure.SingleFrameSplit g U k D := by
    intro V hV
    obtain ⟨A,hA,hAcard,hi⟩ := exists_basis_block (proj M x y) V D
    choose p dp hp using fun j : A ↦ hi (fun i ↦ if i.val = j.val then 1 else 0)
    refine ⟨A,hA,hAcard.symm ▸ hr V hV,0,fun j ↦ flipPol (p j),fun j ↦ (degree_flipPol _).trans (dp j),?_⟩
    intro i j
    rw [eval_flipPol]
    have eqn : (fun h ↦ eval 0 (g i h)) = ordinate (w i) (u i) 0 :=
      funext fun h ↦ eval_graphVar (w i) (u i) 0 (Sum.inr h)
    rw [eqn]
    change eval (flip (ordinate (y i-M *ᵥ x i) (y i+M *ᵥ x i) 0)) _ = _
    rw [flip_ordinate_zero]
    exact hp j i
  obtain ⟨C,hCU,hC,hsep⟩ := PacketClosure.small_graph_closure hlin hs
  have hZC : Z ⊆ C := by
    intro z hz
    by_contra hn
    obtain ⟨W,dW,hB,hzW⟩ := hsep z (Finset.mem_sdiff.mpr ⟨hZ hz,hn⟩)
    apply hzW
    change PacketClosure.graph (coords _ _) W = 0
    rw [graph_eq]; apply hc _ hz W dW
    intro t htb
    rw [← graph_eq]; exact hB _ htb
  simpa only [Fintype.card_fin,loss] using (Finset.card_le_card hZC).trans hC
variable [Infinite K]
theorem root_bound [DecidableEq ι] (U : Finset ι)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1) (x y : ι → Site d K)
    (R : ι → Finset ι) (D b k : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, t ∈ R z → normSq (y t-y z) = normSq (x t-x z))
    (hcap : AngularCap U M x y (fun z t ↦ t ∈ R z) (2*D+1) b)
    (hr : PointRanks U M x y k D) : EdgeThinning.ClosureBound R U U b (loss d k) :=
  ActualAngularEnergy.closureBound_of_angularCap U M hM x y R (2*D) b (loss d k) he hcap
    (fun B _ Z hZ ↦ small_closure U M x y k D hr B Z hZ)
end Erdos1083.HouseholderEnergy
end
end File_HouseholderEnergy

section File_EdgeCap
/-  # The final distance-cap exponent from low and exceptional edge counts -/
namespace Erdos1083.EdgeCap
open Filter
theorem eventually_absorb_log (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (3:ℝ)+20*(Nat.log 2 (n^2)+1:ℝ) ≤ (n:ℝ)^η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop hη).bound (show 0 < Real.log 2/80 by positivity)
  have hn := (tendsto_rpow_atTop hη).eventually_ge_atTop 46
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually hn] with n hn' hl hp
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hL : (Nat.log 2 (n^2):ℝ) ≤ (2*Real.log n)/Real.log 2 := by
    have h := Real.natLog_le_logb (n^2) 2
    push_cast at h
    simpa [Real.logb, Real.log_pow] using h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
    abs_of_nonneg (Real.rpow_nonneg hn0 η)] at hl
  have h := (le_div_iff₀ hlog2).mp hL
  have hm : 20*(Nat.log 2 (n^2):ℝ) ≤ (n:ℝ)^η/2 := by
    rw [le_div_iff₀ (by norm_num)]; apply le_of_mul_le_mul_right (a := Real.log 2)
    · nlinarith only [h, hl]
    · exact hlog2
  linarith
theorem lower_of_energy {a η n s t D c L A : ℝ} (hn : 1 ≤ n) (hη : 0 < η)
    (hs : 0 ≤ s) (_ht : 0 ≤ t) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hlog : 3+20*L ≤ n^η) (hden : n^2 ≤ t*n^η)
    (hrad : D+1 ≤ n^(2-a+η)) (hcl : c ≤ n^η) (htail : A ≤ n^(4-a+η))
    (hE : t^2 ≤ s*(2*n^2*(D+1) + 20*L*c*n^2*(D+1) + A)) :
    n^(a-5*η) ≤ s := by
  have hn0 : 0 < n := by linarith
  let w := n^η
  let q := n^(2-a)
  have hw : 1 ≤ w := Real.one_le_rpow hn hη.le
  have hq : 0 < q := Real.rpow_pos_of_pos hn0 _
  have h42 : n^(4-a) = n^2*q := by
    rw [show (4:ℝ)-a=2+(2-a) by ring, Real.rpow_add hn0]; norm_num [q]
  have hw2 : w ≤ w^2 := by nlinarith
  have hBw : n^2*q*w ≤ n^2*q*w^2 := mul_le_mul_of_nonneg_left hw2 (by positivity)
  change c ≤ w at hcl
  rw [Real.rpow_add hn0] at hrad htail
  rw [h42] at htail
  change D+1 ≤ q*w at hrad
  change A ≤ n^2*q*w at htail
  have hcap : 2*n^2*(D+1)+20*L*c*n^2*(D+1)+A ≤ n^2*q*w^3 := by
    calc _ ≤ 2*n^2*(q*w)+20*L*c*n^2*(q*w)+n^2*q*w := by gcongr
         _ ≤ 2*n^2*(q*w)+20*L*w*n^2*(q*w)+n^2*q*w := by gcongr
         _ ≤ (3+20*L)*(n^2*q*w^2) := by nlinarith only [hBw]
         _ ≤ w*(n^2*q*w^2) := mul_le_mul_of_nonneg_right hlog (by positivity)
         _ = _ := by ring
  have hn4 : n^4 ≤ s*(n^(4-a)*w^5) := by
    rw [h42]
    calc n^4 = (n^2)^2 := by ring
         _ ≤ (t*w)^2 := by gcongr
         _ = t^2*w^2 := by ring
         _ ≤ (s*(n^2*q*w^3))*w^2 := by gcongr; exact hE.trans (mul_le_mul_of_nonneg_left hcap hs)
         _ = _ := by ring
  apply le_of_mul_le_mul_right (a := n^(4-a)*w^5) _ (by positivity)
  apply le_trans _ hn4
  have h5 : w^5 = n^(5*η) := by rw [mul_comm (5:ℝ), Real.rpow_mul hn0.le]; norm_num [w]
  rw [h5, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
  norm_num [show (a-5*η+(4-a+5*η)) = (4:ℝ) by ring]
open Finset EdgeThinning
variable {X γ : Type*} [MetricSpace X] [DecidableEq X]
structure Cover (P : Finset X) (γ : Type*) where
  S : Finset (X × X)
  hS : S ⊆ P.offDiag
  R : (X × X) → Finset (X × X)
  E : Finset γ
  C : γ → Finset (X × X)
  D : ℕ
  c : ℕ
  closure : ClosureBound R (P ×ˢ P) (P ×ˢ P) D c
  cover : ∀ p ∈ S, ∀ q ∈ S, dist p.1 p.2 = dist q.1 q.2 →
      (p.2,q.2) ∈ R (p.1,q.1) ∨ ∃ e ∈ E, (p.1,q.1) ∈ C e ∧ (p.2,q.2) ∈ C e
structure BoundsOn {Q : Finset X} (w : Cover Q γ) (n : ℕ) (a η : ℝ) : Prop where
  density : (n:ℝ)^2 ≤ (w.S.card:ℝ) * (n:ℝ)^η
  radius : (w.D:ℝ)+1 ≤ (n:ℝ)^(2-a+η)
  smallClosure : (w.c:ℝ) ≤ (n:ℝ)^η
  highTail : ((∑ e ∈ w.E, (w.C e).card^2:ℕ):ℝ) ≤ (n:ℝ)^(4-a+η)
abbrev Bounds {P : Finset X} (w : Cover P γ) (a η : ℝ) := BoundsOn w P.card a η
noncomputable def Cover.enlarge {P Q : Finset X} (w : Cover Q γ) (hQ : Q ⊆ P) : Cover P γ := by
  classical
  let U := Q ×ˢ Q
  let R (x : X × X) := if x ∈ U then w.R x ∩ U else ∅
  have hmass (T : Finset (X × X)) (x) : mass R T x = if x ∈ U then mass w.R (T ∩ U) x else 0 := by
    by_cases hx : x ∈ U
    · simp only [if_pos hx]; rw [mass_eq_card, mass_eq_card]; congr 1; ext p; simp [R,hx]; tauto
    · simp [mass,R,hx]
  refine ⟨w.S, w.hS.trans (Finset.offDiag_mono hQ), R, w.E, w.C, w.D, w.c, ?_, ?_⟩
  · intro T hT
    have hx : ((P ×ˢ P).filter (fun x => w.D < mass R T x)) ⊆ U.filter (fun x => w.D < mass w.R (T∩U) x) := by
      intro x h; obtain ⟨_,hx⟩ := mem_filter.mp h; rw [hmass] at hx
      split_ifs at hx with hU
      · exact mem_filter.mpr ⟨hU,hx⟩
      · omega
    exact (card_le_card hx).trans ((w.closure (T∩U) inter_subset_right).trans
      (Nat.mul_le_mul_left _ (card_le_card inter_subset_left)))
  · intro p hp q hq he
    obtain ⟨hp1,hp2,_⟩ := mem_offDiag.mp (w.hS hp)
    obtain ⟨hq1,hq2,_⟩ := mem_offDiag.mp (w.hS hq)
    apply (w.cover p hp q hq he).imp _ id; intro h
    have h1 : (p.1,q.1) ∈ U := mem_product.mpr ⟨hp1,hq1⟩
    have h2 : (p.2,q.2) ∈ U := mem_product.mpr ⟨hp2,hq2⟩
    simp [R,h1,h,h2]
def Certificates (γ : Type*) (family : Finset X → Prop) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset X, P.card = n → family P → (distinctDistances P:ℝ) < (n:ℝ)^(a-δ) →
      ∃ w : Cover P γ, Bounds w a η
theorem certificates_of_subcloud {family : Finset X → Prop} {a : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset X, P.card=n → family P → (distinctDistances P:ℝ) < (n:ℝ)^(a-δ) →
        ∃ Q ⊆ P, ∃ w : Cover Q γ, BoundsOn w n a η) : Certificates γ family a := by
  intro δ hδ η hη; filter_upwards [h δ hδ η hη] with n hn
  intro P hP hF hs; obtain ⟨Q,hQ,w,hb⟩ := hn P hP hF hs
  subst n; exact ⟨w.enlarge hQ, ⟨hb.density,hb.radius,hb.smallClosure,hb.highTail⟩⟩
theorem eventual_lower_of_cover {family : Finset X → Prop} {a : ℝ}
    (h : Certificates γ family a) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n → family P → (n:ℝ)^(a-δ) ≤ distinctDistances P := by
  let η := δ/5
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [h δ hδ η hη, eventually_absorb_log η hη, eventually_ge_atTop 1] with n hN hL hn
  intro P hP hF
  by_contra! hc
  obtain ⟨w, hw⟩ := hN P hP hF hc
  have hen := good_segment_bound P w.S w.hS w.R w.E w.C w.D w.c w.closure w.cover
  apply hc.not_ge
  rw [← hP] at hc hn hL ⊢
  have E := lower_of_energy (a := a) (η := η) (n := (P.card:ℝ)) (s := (distinctDistances P:ℝ))
    (t := (w.S.card:ℝ)) (D := (w.D:ℝ)) (c := (w.c:ℝ)) (L := (Nat.log 2 (P.card^2):ℝ)+1)
    (A := ((∑ e ∈ w.E, (w.C e).card^2):ℕ)) (by exact_mod_cast hn) hη
    (by positivity) (by positivity) (by positivity) (by positivity) hL hw.density hw.radius hw.smallClosure hw.highTail
    (by exact_mod_cast hen)
  rwa [show 5*η=δ by dsimp [η]; ring] at E
theorem cap_of_cover {d : ℕ} (hd : 0 < d) {family : Finset X → Prop}
    (h : Certificates γ family (2/(d:ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset X, family P →
        (P.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) := by
  let b := (d:ℝ)/2+ε
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := 2/(d:ℝ) - 1/b
  have hδ : 0 < δ := by
    dsimp [δ]; apply sub_pos.mpr
    rw [div_lt_div_iff₀ hb hd']; dsimp [b]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_lower_of_cover h δ hδ)
  refine ⟨max (N:ℝ) 1, le_max_right .., ?_⟩
  intro P hP
  have hpal : 1 ≤ ((distinctDistances P:ℝ)+1)^b := Real.one_le_rpow (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)) hb.le
  by_cases hn : N ≤ P.card
  · have hlow := hN P.card hn P rfl hP
    rw [show (2:ℝ)/d-δ=1/b by dsimp [δ]; ring] at hlow
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) (1/b))
      (hlow.trans (show (distinctDistances P:ℝ) ≤ (distinctDistances P:ℝ)+1 by linarith)) hb.le
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hb.ne', Real.rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
  · have hN' : (P.card:ℝ) ≤ N := by exact_mod_cast Nat.le_of_not_ge hn
    exact (hN'.trans (le_max_left ..)).trans (le_mul_of_one_le_right (le_trans zero_le_one (le_max_right ..)) hpal)
open scoped EuclideanGeometry
open Classical in
theorem euclidean_of_certificates {d : ℕ} (hd : 0 < d)
    (h : Certificates γ (fun _ : Finset (ℝ^d) => True) (2/(d:ℝ))) : DimensionCap.Euclidean d := by
  intro ε hε; simpa only [forall_const] using cap_of_cover hd h ε hε
open Classical in
theorem spherical_of_certificates {d : ℕ} (hd : 0 < d)
    (h : Certificates γ (fun P : Finset (ℝ^(d+1)) => ∀ x ∈ P, ‖x‖=1) (2/(d:ℝ))) : DimensionCap.Spherical d :=
  cap_of_cover hd h
end Erdos1083.EdgeCap
end File_EdgeCap

section File_HouseholderScale
/-  # From point/ray rank estimates to the Euclidean and spherical cap interfaces -/
noncomputable section
namespace Erdos1083.HouseholderScale
open Filter HouseholderWalls HouseholderEnergy
open scoped Finset BigOperators Matrix EuclideanGeometry
def alpha (m : ℕ) : ℝ := 2/((m:ℝ)+1)
def degree (m n : ℕ) (ξ : ℝ) : ℕ := ⌈(n:ℝ)^(alpha m+ξ)⌉₊
lemma alpha_pos (m : ℕ) : 0 < alpha m := by unfold alpha; positivity
lemma alpha_mul_dim (m : ℕ) : alpha m*((m:ℝ)+1) = 2 := by
  rw [alpha,div_mul_cancel₀]; positivity
lemma alpha_mul_domain (m : ℕ) : alpha m * m = 2-alpha m := by
  nlinarith only [alpha_mul_dim m]
lemma alpha_le_two (m : ℕ) : alpha m ≤ 2 := by
  unfold alpha
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α:=ℝ) m]
theorem degree_bounds {m n : ℕ} {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    1 ≤ degree m n ξ ∧ (n:ℝ)^(alpha m+ξ) ≤ degree m n ξ ∧
      ((2 * degree m n ξ + 1 : ℕ):ℝ) ≤ 5*(n:ℝ)^(alpha m+ξ) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (n:ℝ)^(alpha m+ξ) := Real.one_le_rpow hn1 (by linarith [alpha_pos m])
  have hlo : (n:ℝ)^(alpha m+ξ) ≤ degree m n ξ := Nat.le_ceil _
  have hhi : (degree m n ξ:ℝ) < (n:ℝ)^(alpha m+ξ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast hq.trans hlo,hlo,?_⟩
  push_cast
  linarith
theorem size_le_degree {m n : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    n^2 ≤ (degree m n ξ)^(m+1) ∧ n ≤ (degree m n ξ)^m := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 ≤ (n:ℝ) := by positivity
  have hlo := (degree_bounds (m:=m) hn hξ).2.1
  have h0 (i : ℕ) (a : ℝ) (hi : a ≤ alpha m*i) :
      (n:ℝ)^a ≤ (degree m n ξ : ℝ)^i := by
    calc
      _ ≤ (n:ℝ)^((alpha m+ξ)*i) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        nlinarith only [hi,mul_nonneg hξ (Nat.cast_nonneg (α:=ℝ) i)]
      _ = _ := Real.rpow_mul_natCast hnp _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlo _
  have h1 := h0 (m+1) 2 (by push_cast; rw [alpha_mul_dim])
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ham : 1 ≤ alpha m*m := by
    unfold alpha; rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
  have h2 := h0 m 1 ham
  rw [Real.rpow_two] at h1; rw [Real.rpow_one] at h2
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
theorem all_sites_le_angular_power {m n : ℕ} (hm : 3 ≤ m) {ξ : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) :
    n ≤ (degree m n ξ)^(m-1) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 1 ≤ (alpha m+ξ)*(m-1 : ℕ) := by
    have hm1 : 1 ≤ m := by omega
    have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    have hm0 : 0 ≤ (m:ℝ)-1 := by linarith
    rw [Nat.cast_sub hm1,Nat.cast_one,add_mul]
    unfold alpha; rw [div_mul_eq_mul_div]
    have h' : 1 ≤ 2*((m:ℝ)-1)/(m+1) := by
      apply (le_div_iff₀ (by positivity)).mpr; linarith
    linarith [mul_nonneg hξ hm0]
  have hb := Real.rpow_le_rpow_of_exponent_le hn1 hi
  rw [Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at hb
  exact_mod_cast hb.trans (pow_le_pow_left₀ (by positivity) (degree_bounds (m:=m) hn hξ).2.1 _)
section Certificate
variable {X γ K : Type*} [MetricSpace X] [DecidableEq X] [Field K] [Infinite K]
structure Ranked (Q : Finset X) (γ K : Type*) [Field K] (m D : ℕ) where
  S : Finset (X×X)
  hS : S ⊆ Q.offDiag
  R : X×X → Finset (X×X)
  E : Finset γ
  C : γ → Finset (X×X)
  M : Matrix (Fin (m+1)) (Fin (m+1)) K
  hM : Mᵀ*M=1
  x : X×X → Site m K
  y : X×X → Site m K
  k : ℕ
  b : ℕ
  equal : ∀ z ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ R z → normSq (y t-y z) = normSq (x t-x z)
  points : PointRanks (Q ×ˢ Q) M x y k D
  rays : AngularCap (Q ×ˢ Q) M x y (fun z t ↦ t ∈ R z) (2*D+1) b
  cover : ∀ p ∈ S, ∀ q ∈ S, dist p.1 p.2 = dist q.1 q.2 →
    (p.2,q.2) ∈ R (p.1,q.1) ∨ ∃ e ∈ E, (p.1,q.1) ∈ C e ∧ (p.2,q.2) ∈ C e
def Ranked.toCover {Q : Finset X} {m D : ℕ} (v : Ranked Q γ K m D) : EdgeCap.Cover Q γ where
  S := v.S
  hS := v.hS
  R := v.R
  E := v.E
  C := v.C
  D := v.b
  c := loss m v.k
  closure := root_bound (Q ×ˢ Q) v.M v.hM v.x v.y v.R D v.b v.k v.equal v.rays v.points
  cover := v.cover
structure Control {Q : Finset X} {m D : ℕ} (v : Ranked Q γ K m D) (n : ℕ) (ξ c : ℝ) : Prop where
  density : (n:ℝ)^2 ≤ v.S.card * (c * (n:ℝ)^ξ)
  points : (v.k:ℝ) ≤ c*(n:ℝ)^ξ
  rays : (v.b:ℝ) ≤ (c*(n:ℝ)^ξ)*((2*D+1 : ℕ):ℝ)^m
  error : ((∑ e ∈ v.E, (v.C e).card^2 : ℕ):ℝ) ≤ c*(n:ℝ)^(4-alpha m+ξ)
lemma eventually_mul_pow_le (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [ht,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  calc c*(n:ℝ)^a ≤ (n:ℝ)^(b-a)*(n:ℝ)^a := mul_le_mul_of_nonneg_right hn (by positivity)
       _ = _ := by rw [← Real.rpow_add hn0,sub_add_cancel]
private lemma degree_mass {m n : ℕ} {ξ c : ℝ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hc : 0 ≤ c)
    (b : ℕ) (hb : (b:ℝ) ≤ (c*(n:ℝ)^ξ)*((2*degree m n ξ+1 : ℕ):ℝ)^m) :
    (b:ℝ)+1 ≤ (c*5^m+1)*(n:ℝ)^(2-alpha m+((m:ℝ)+1)*ξ) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let e := 2-alpha m+((m:ℝ)+1)*ξ
  have he : ξ + (alpha m+ξ)*m = e := by dsimp [e]; nlinarith only [alpha_mul_domain m]
  have eg : 0 ≤ e := by dsimp [e]; exact add_nonneg (sub_nonneg.mpr (alpha_le_two m)) (by positivity)
  have hs := (degree_bounds (m:=m) hn hξ).2.2
  have hpow : ((2*degree m n ξ+1 : ℕ):ℝ)^m ≤ 5^m*(n:ℝ)^((alpha m+ξ)*m) := by
    rw [Real.rpow_mul_natCast hn0.le,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs m
  calc
    (b:ℝ)+1 ≤ (c*(n:ℝ)^ξ)*(5^m*(n:ℝ)^((alpha m+ξ)*m))+1 := by
      exact add_le_add_left (hb.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) _
    _ = (c*5^m)*(n:ℝ)^e+1 := by
      rw [← he,Real.rpow_add hn0]; ring
    _ ≤ (c*5^m)*(n:ℝ)^e+(n:ℝ)^e := add_le_add_right (Real.one_le_rpow hn1 eg) _
    _ = _ := by change _ = (c*5^m+1)*(n:ℝ)^e; ring
theorem eventually_boundsOn (m : ℕ) {ξ η c : ℝ} (hξ : 0 < ξ)
    (hη : ((m:ℝ)+1)*ξ < η) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset X) (v : Ranked Q γ K m (degree m n ξ)),
      Control v n ξ c → EdgeCap.BoundsOn v.toCover n (alpha m) η := by
  have hξη : ξ < η := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hξ.le]
  have hr : 2-alpha m+((m:ℝ)+1)*ξ < 2-alpha m+η := by linarith
  have ht : 4-alpha m+ξ < 4-alpha m+η := by linarith
  let H := (2*(m+1)+1)^m
  filter_upwards [eventually_ge_atTop 1, eventually_mul_pow_le c hξη,
    eventually_mul_pow_le (c*H) hξη,eventually_mul_pow_le (c*5^m+1) hr,eventually_mul_pow_le c ht]
    with n hn hden hcl hrad htail
  intro Q v hv
  constructor
  · exact hv.density.trans (mul_le_mul_of_nonneg_left hden (by positivity))
  · exact (degree_mass hn hξ.le hc v.b hv.rays).trans hrad
  · change (loss m v.k : ℝ) ≤ (n:ℝ)^η
    change ((v.k * H:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ (c*(n:ℝ)^ξ)*(H:ℝ) := mul_le_mul_of_nonneg_right hv.points (by positivity)
      _ = (c*H)*(n:ℝ)^ξ := by ring
      _ ≤ _ := hcl
  · exact hv.error.trans htail
def RankProfile (γ K : Type*) [Field K] (m : ℕ) (family : Finset X → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n → family P →
      (distinctDistances P:ℝ) < (n:ℝ)^(alpha m-δ) →
        ∃ Q ⊆ P, ∃ v : Ranked Q γ K m (degree m n ξ), Control v n ξ c
theorem certificates_of_profile {m : ℕ} {family : Finset X → Prop}
    (h : RankProfile γ K m family) : EdgeCap.Certificates γ family (alpha m) := by
  apply EdgeCap.certificates_of_subcloud
  intro δ hδ η hη
  let ξ := (η/2)/((m:ℝ)+1)
  have hp : 0 < (m:ℝ)+1 := by positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hη' : ((m:ℝ)+1)*ξ < η := by
    dsimp [ξ]; rw [mul_div_cancel₀ _ hp.ne']; linarith
  obtain ⟨c,hc,hG⟩ := h δ hδ ξ hξ
  filter_upwards [hG,eventually_boundsOn (X:=X) (γ:=γ) (K:=K) m hξ hη' hc] with n hn hnum
  intro P hP hF hpal
  obtain ⟨Q,hQ,v,hv⟩ := hn P hP hF hpal
  exact ⟨Q,hQ,v.toCover,hnum Q v hv⟩
open Classical in
theorem euclidean_of_profile {m : ℕ}
    (h : RankProfile γ K m (fun _ : Finset (ℝ^(m+1)) ↦ True)) :
    DimensionCap.Euclidean (m+1) := by
  apply EdgeCap.euclidean_of_certificates (γ:=γ) (Nat.succ_pos _)
  simpa only [Nat.cast_succ,alpha] using certificates_of_profile h
open Classical in
theorem spherical_of_profile {m : ℕ}
    (h : RankProfile γ K m (fun P : Finset (ℝ^((m+1)+1)) ↦ ∀ x ∈ P, ‖x‖ = 1)) :
    DimensionCap.Spherical (m+1) := by
  apply EdgeCap.spherical_of_certificates (γ:=γ) (Nat.succ_pos _)
  simpa only [Nat.cast_succ,alpha] using certificates_of_profile h
end Certificate
end Erdos1083.HouseholderScale
end
end File_HouseholderScale

section File_HouseholderRows
/-  # The physical input to the projected-distance incidence bound -/
noncomputable section
namespace Erdos1083.HouseholderRows
open MvPolynomial HouseholderWalls HouseholderEnergy HouseholderScale CloudCharge ExceptionalCover
open scoped Finset BigOperators Matrix
abbrev Label (X : Type*) := X × X
abbrev PairVar (m : ℕ) := Fin (m+1) ⊕ Fin (m+1)
variable {X γ ι : Type*} {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
def candidates [Dist X] (Q : Finset X) (S : Finset (Label X)) (p : Label X) : Finset (Label X) := by
  classical exact (Q ×ˢ Q).filter fun q => (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2
@[simp] theorem mem_candidates [Dist X] (Q : Finset X) (S : Finset (Label X)) (p q : Label X) :
    q ∈ candidates Q S p ↔ q ∈ Q ×ˢ Q ∧ (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2 := by
  classical exact Finset.mem_filter
def accepted [Dist X] (Q : Finset X) (S : Finset (Label X)) (act : γ → X → X) (High : γ → Prop)
    (p : Label X) : Finset (Label X) := by classical exact candidates Q S p ∩ unhit Q act High p
@[simp] theorem mem_accepted [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p q : Label X) : q ∈ accepted Q S act High p ↔
    q ∈ unhit Q act High p ∧ (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2 := by
  classical
  simp only [accepted,Finset.mem_inter,mem_candidates,mem_unhit]
  tauto
lemma accepted_unhit [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p : Label X) : accepted Q S act High p ⊆ unhit Q act High p :=
  fun _ hq => ((mem_accepted _ _ _ _ _ _).mp hq).1
lemma accepted_subset [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p : Label X) : accepted Q S act High p ⊆ candidates Q S p := by
  classical exact Finset.inter_subset_left
@[simp] lemma accepted_false [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (p : Label X) : accepted Q S act (fun _ => False) p = candidates Q S p := by
  ext q
  simp
abbrev raw (a b : ι → Site m k) (p z : ι) : PairVar m → k := Sum.elim (b z - b p) (a z - a p)
abbrev up (K : Type) [Field K] [Algebra k K] (a : Site m k) : Site m K := algebraMap k K ∘ a
abbrev visible (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (a b : Site m k) : Site m K :=
  up K b - M *ᵥ (up K a)
abbrev projectedRay (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (u : PairVar m → k) : Site m K :=
  visible M (u ∘ Sum.inr) (u ∘ Sum.inl)
theorem up_flip (b : Site m k) : up K (HouseholderWalls.flip b) = HouseholderWalls.flip (up K b) := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  exact map_neg _ _
theorem up_sub (a b : Site m k) : up K (a-b) = up K a - up K b := by
  funext i; exact map_sub _ _ _
theorem projectedRay_raw (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (a b : ι → Site m k) (p z : ι) :
    projectedRay M (raw a b p z) = (up K (b z)-up K (b p)) - M *ᵥ (up K (a z)-up K (a p)) := by
  change up K (b z-b p) - M *ᵥ (up K (a z-a p)) = _
  rw [up_sub,up_sub]
structure Projector (ι : Type*) (k : Type) [Field k] {K : Type} [Field K] [Algebra k K]
    (m q fee : ℕ) (M : Matrix (Fin (m+1)) (Fin (m+1)) K) : Prop where
  orth : Mᵀ * M = 1
  point : ∀ (E : Finset ι) (a b : ι → Site m k) (D s : ℕ), 0 < D → E.card ≤ D^(m+1) →
    s ≤ q*D → PointReg (K:=K) E a b s 1 → PointClip E a b D 1 →
    E.card ≤ fee * WallBasis.rankOn (fun i => visible M (a i) (b i)) E D
  ray : ∀ (E : Finset ι) (u : ι → PairVar m → k) (D s mult : ℕ), 0 < D → s ≤ q*D →
    RayReg (K:=K) E u s D mult → RayClip E u D mult → ∀ f : MvPolynomial (Fin (m+1)) K,
    f ≠ 0 → f.totalDegree ≤ D → (∀ i ∈ E, onRay (projectedRay M (u i)) f = 0) →
    E.card ≤ (fee*mult)*D^m
structure Tests (K : Type) [Field K] [Algebra k K]
    (U : Finset ι) (R : ι → Finset ι) (a b : ι → Site m k) (D q mult : ℕ) : Prop where
  ptReg : ∃ s ≤ q*D, PointReg (K:=K) U a (HouseholderWalls.flip ∘ b) s 1
  ptClip : PointClip U a (HouseholderWalls.flip ∘ b) D 1
  rayReg : ∀ p ∈ U, ∃ s ≤ q*(2*D+1), RayReg (K:=K) (R p) (raw a b p) s (2*D+1) mult
  rayClip : ∀ p ∈ U, RayClip (R p) (raw a b p) (2*D+1) mult
theorem Tests.bounds {U : Finset ι} {R : ι → Finset ι} {a b : ι → Site m k} {D q mult fee : ℕ}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (h : Tests K U R a b D q mult)
    (law : Projector ι k m q fee M) (hD : 0 < D) (size : U.card ≤ D^(m+1)) :
    PointRanks U M (up K ∘ a) (up K ∘ b) fee D ∧
      AngularCap U M (up K ∘ a) (up K ∘ b) (fun z t => t ∈ R z) (2*D+1) ((fee*mult)*(2*D+1)^m) := by
  constructor
  · intro E hE
    obtain ⟨s,hs,hr⟩ := h.ptReg
    have h1 : PointReg (K:=K) E a (HouseholderWalls.flip ∘ b) s 1 :=
      fun V hV => hr V (hV.trans hE)
    have h2 : PointClip E a (HouseholderWalls.flip ∘ b) D 1 := fun V hV => h.ptClip V (hV.trans hE)
    have H := law.point E a (HouseholderWalls.flip ∘ b) D s hD ((Finset.card_le_card hE).trans size) hs h1 h2
    change E.card ≤ fee * WallBasis.rankOn (fun i => HouseholderWalls.flip (up K (b i)) - M *ᵥ (up K (a i))) E D
    simpa only [Function.comp_apply,visible,up_flip] using H
  · intro p hp E _hE hR f hf hd hz
    have hER : E ⊆ R p := fun t ht => hR t ht
    obtain ⟨s,hs,hr⟩ := h.rayReg p hp
    apply law.ray E (raw a b p) (2*D+1) s mult (by omega) hs
      (fun V hV => hr V (hV.trans hER)) (fun V hV => h.rayClip p hp V (hV.trans hER)) f hf hd
    intro i hi
    simpa only [projectedRay_raw,Function.comp_apply] using hz i hi
def Cover (Q : Finset X) (act : γ → X → X) (High : γ → Prop) (B : ℝ) : Prop :=
  ∃ G : Finset γ, (∑ g ∈ G, ((matchLabels Q act g).card:ℝ)^2) ≤ B ∧
    ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ unhit Q act High p ∨
      ∃ g ∈ G, p ∈ matchLabels Q act g ∧ t ∈ matchLabels Q act g
lemma Cover.of_list {Q : Finset X} {act : γ → X → X} {High : γ → Prop} {B : ℝ}
    (h : ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ (∑ g ∈ G, ((matchLabels Q act g).card:ℝ)^2) ≤ B ∧
      ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ unhit Q act High p ∨
        ∃ g ∈ G, p ∈ matchLabels Q act g ∧ t ∈ matchLabels Q act g) : Cover Q act High B := by
  obtain ⟨G,_,h⟩ := h; exact ⟨G,h⟩
lemma Cover.of_moment (Q : Finset X) (act : γ → X → X) (T B : ℝ)
    (hm : ∀ G : Finset γ, (∑ g ∈ G with T ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤ B) :
    Cover Q act (highAt Q act T) B := .of_list (cover_at Q act T B hm)
lemma Cover.no_high (Q : Finset X) (act : γ → X → X) (B : ℝ) (hB : 0 ≤ B) : Cover Q act (fun _ => False) B := by
  refine ⟨∅,by simpa using hB,?_⟩
  intro p _ t ht
  exact Or.inl (by simpa using ht)
private theorem normSq_up (v : Site m k) : normSq (up K v) = algebraMap k K (normSq v) := by
  simp [up,normSq,map_sum,map_pow]
lemma normSq_up_of_eqDist {a b a' b' : Site m k} (h : EqDist a b a' b') :
    normSq (up K b' - up K b) = normSq (up K a' - up K a) := by
  have he : normSq (b'-b) = normSq (a'-a) := by
    unfold normSq
    simpa only [Pi.sub_apply,sub_sq_comm (b' _) (b _),sub_sq_comm (a' _) (a _)] using h.symm
  rw [← up_sub,← up_sub,normSq_up,normSq_up,he]
section Physical
variable [MetricSpace X]
theorem exists_ranked {m q fee mult D : ℕ} {Q : Finset X} {S : Finset (Label X)}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label X) k m q fee M)
    (hD : 0 < D) (size : Q.card^2 ≤ D^(m+1))
    (act : γ → X → X) (High : γ → Prop) (a b : Label X → Site m k)
    (h : Tests K (Q ×ˢ Q) (accepted Q S act High) a b D q mult)
    (hS : S ⊆ Q.offDiag)
    (eqd : ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 → EqDist (a p) (b p) (a t) (b t))
    {B : ℝ} (ev : Cover Q act High B) :
    ∃ w : Ranked Q γ K m D, w.S = S ∧ w.k = fee ∧ w.b = (fee*mult)*(2*D+1)^m ∧
      ((∑ g ∈ w.E, (w.C g).card^2 : ℕ):ℝ) ≤ B := by
  classical
  obtain ⟨G,hcost,hcover⟩ := ev
  obtain ⟨hpt,hra⟩ := h.bounds law hD (by simpa only [Finset.card_product,← sq] using size)
  let w : Ranked Q γ K m D :=
    { S := S, hS := hS, R := accepted Q S act High, E := G, C := matchLabels Q act,
      M := M, hM := law.orth, x := up K ∘ a, y := up K ∘ b,
      k := fee, b := (fee*mult)*(2*D+1)^m, points := hpt, rays := hra,
      equal := by
        intro p hp t ht hpt
        exact normSq_up_of_eqDist (eqd p hp t ht ((mem_accepted ..).mp hpt).2.2.2),
      cover := by
        intro p hp t ht he
        have hpQ := Finset.mem_offDiag.mp (hS hp)
        have htQ := Finset.mem_offDiag.mp (hS ht)
        have H := hcover (p.1,t.1) (Finset.mem_product.mpr ⟨hpQ.1,htQ.1⟩)
          (p.2,t.2) (Finset.mem_product.mpr ⟨hpQ.2.1,htQ.2.1⟩)
        rcases H with h|h
        · left; exact (mem_accepted ..).mpr ⟨h,hp,ht,he⟩
        · exact Or.inr h }
  exact ⟨w,rfl,rfl,rfl,by dsimp [w]; exact_mod_cast hcost⟩
def allowance (A fee mult : ℕ) : ℝ := 4*(A:ℝ)^2 + (fee:ℝ)*((mult:ℝ)+1) + 1
lemma allowance_nonneg (A fee mult : ℕ) : 0 ≤ allowance A fee mult := by
  unfold allowance; positivity
theorem exists_control {m q fee mult n A : ℕ} {ξ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hξ : 0 ≤ ξ)
    {Q : Finset X} {S : Finset (Label X)} {M : Matrix (Fin (m+1)) (Fin (m+1)) K}
    (law : Projector (Label X) k m q fee M) (act : γ → X → X) (High : γ → Prop)
    (a b : Label X → Site m k) (h : Tests K (Q ×ˢ Q) (accepted Q S act High) a b (degree m n ξ) q mult)
    (hS : S ⊆ Q.offDiag) (dense : Q.card^2 ≤ 4*S.card) (hli : n ≤ A*Q.card) (hle : Q.card ≤ n)
    (eqd : ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 → EqDist (a p) (b p) (a t) (b t))
    (ev : Cover Q act High ((n:ℝ)^(4-alpha m+ξ))) :
    ∃ w : Ranked Q γ K m (degree m n ξ), Control w n ξ (allowance A fee mult) := by
  have size : Q.card^2 ≤ (degree m n ξ)^(m+1) :=
    (Nat.pow_le_pow_left hle 2).trans (size_le_degree hm hn hξ).1
  have hD : 0 < degree m n ξ := (degree_bounds hn hξ).1
  obtain ⟨w,hws,hwk,hwb,hcost⟩ := exists_ranked law hD size act High a b h hS eqd ev
  have hd : n^2 ≤ (4*A^2)*S.card := calc
    _ ≤ (A*Q.card)^2 := Nat.pow_le_pow_left hli _
    _ = A^2 * Q.card^2 := mul_pow ..
    _ ≤ A^2*(4*S.card) := Nat.mul_le_mul_left _ dense
    _ = _ := by ring
  have hd' : (n:ℝ)^2 ≤ (S.card:ℝ)*(4*(A:ℝ)^2) := by
    rw [mul_comm]; exact_mod_cast hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hco : allowance A fee mult ≤ allowance A fee mult*(n:ℝ)^ξ :=
    le_mul_of_one_le_right (allowance_nonneg ..) (Real.one_le_rpow hn1 hξ)
  have hd0 : 4*(A:ℝ)^2 ≤ allowance A fee mult := by
    unfold allowance; linarith only [show 0 ≤ (fee:ℝ)*((mult:ℝ)+1) by positivity, sq_nonneg (A:ℝ)]
  have hf0 : (fee:ℝ) ≤ allowance A fee mult := by
    unfold allowance; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) fee) (Nat.cast_nonneg (α:=ℝ) mult)]
  have hfm : (fee:ℝ)*(mult:ℝ) ≤ allowance A fee mult := by
    unfold allowance; nlinarith [sq_nonneg (A:ℝ)]
  have h1 : (1:ℝ) ≤ allowance A fee mult := by
    unfold allowance; linarith only [show 0 ≤ (fee:ℝ)*((mult:ℝ)+1) by positivity, sq_nonneg (A:ℝ)]
  refine ⟨w,⟨?_,?_,?_,?_⟩⟩
  · rw [hws]
    exact hd'.trans (mul_le_mul_of_nonneg_left (hd0.trans hco) (by positivity))
  · rw [hwk]; exact hf0.trans hco
  · rw [hwb]; push_cast
    exact mul_le_mul_of_nonneg_right (hfm.trans hco) (by positivity)
  · exact hcost.trans (le_mul_of_one_le_left (by positivity) h1)
end Physical
end Erdos1083.HouseholderRows
end
end File_HouseholderRows

section File_HouseholderProjector
/-  # The physical projector in the canonical positive frame -/
namespace Erdos1083.PositiveFrameBounds
theorem Bounds.projector {ι : Type*} {m q fee : ℕ} (h : Bounds ι m q fee) :
    HouseholderRows.Projector ι ℂ m q fee (frame m) where
  orth := (MixedFrameField.signedCayley_spec 0 1 (Or.inl rfl) _
    (CanonicalFrameField.uIndependent ℂ (CayleyCenter.Edge (m+1)))).1
  point E a b _ _ hD mass reg hreg hclip := h.point E a b hD reg mass hreg hclip
  ray E u _ _ _ hD reg hreg hclip := h.rays E u hD reg hreg hclip
end Erdos1083.PositiveFrameBounds
end File_HouseholderProjector

section File_EuclideanThreeMeasurements
/-  # Measurements on a retained directed Euclidean three-dimensional cloud -/
noncomputable section
namespace Erdos1083.EuclideanThreeMeasurements
open AngularFieldRank
open scoped Finset
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Point := X × X
abbrev dir (p t : X) : X := ‖t-p‖⁻¹ • (t-p)
structure Data (S : Finset Point) (J : ℕ) : Prop where
  fiber : ∀ (p : X) (B : Finset X), (∀ x ∈ B, (p,x) ∈ S) → ∀ u : X,
    (B.filter fun x => dir p x = u).card ≤ 100000000
  pair : ∀ (p : Point) (Z : Finset Point),
    (∀ z ∈ Z, (p.1,z.1) ∈ S) → (∀ z ∈ Z, (p.2,z.2) ∈ S) →
    Marginal (fun z : Z => (dir p.1 z.val.1).ofLp) J ∧
    Marginal (fun z : Z => (dir p.2 z.val.2).ofLp) J
end Erdos1083.EuclideanThreeMeasurements
end
end File_EuclideanThreeMeasurements

section File_EuclideanThreeControlLaw
/-  # A lightweight Euclidean three-dimensional row attachment signature -/
namespace Erdos1083.EuclideanThreeMeasurements
open HouseholderScale HouseholderRows
abbrev Motion := X ≃ᵃⁱ[ℝ] X
def ControlLaw (K : Type) [Field K] (fee : ℕ) : Prop :=
  ∀ {n J : ℕ} {ξ : ℝ} {Q : Finset X} {S : Finset Point},
    1 ≤ n → 0 ≤ ξ → Q.card ≤ n → n ≤ 2*Q.card → distinctDistances Q ≤ degree 2 n ξ →
    J ≤ degree 2 n ξ → S ⊆ Q.offDiag → Q.card^2 ≤ 4*S.card → Data S J →
    (∀ G : Finset Motion, (∑ g ∈ G with (n:ℝ)^(2/3+ξ) ≤ (ExceptionalCover.mass Q Q (g : Motion):ℝ),
      (ExceptionalCover.mass Q Q (g : Motion):ℝ)^2) ≤ (n:ℝ)^(10/3+ξ)) →
      ∃ w : Ranked Q Motion K 2 (degree 2 n ξ), Control w n ξ (allowance 2 fee 100000000)
end Erdos1083.EuclideanThreeMeasurements
end File_EuclideanThreeControlLaw

section File_SphericalThreeMeasurements
/-  # Finite three-sphere measurements for passing to the Householder profile -/
noncomputable section
namespace Erdos1083.SphericalThreeMeasurements
open SphericalCoordinates AngularFieldRank HouseholderRows HouseholderScale
section PhysicalRows
attribute [local instance] Classical.propDecidable
def row {X : Type*} (Q : Finset X) (S : Finset (X×X)) (p : X) : Finset X :=
  Q.filter (fun x => (p,x) ∈ S)
def fiber {X A : Type*} (Q : Finset X) (S : Finset (X×X)) (p : X) (f : X → A) (u : A) : ℕ :=
  ((row Q S p).filter (fun x => f x = u)).card
@[simp] theorem mem_row {X : Type*} (Q : Finset X) (S : Finset (X×X)) (p x : X) :
    x∈row Q S p ↔ x∈Q ∧ (p,x)∈S := Finset.mem_filter
end PhysicalRows
theorem degree_two (n : ℕ) (ξ : ℝ) : degree 2 n ξ = ⌈(n:ℝ)^(2/3+ξ)⌉₊ := by
  rw [degree, show alpha 2 = (2/3 : ℝ) by norm_num [alpha]]
def ControlLaw (K : Type) [Field K] (fee : ℕ) : Prop :=
  ∀ {Q : Finset (E 4)} {R : Frame 3} {S : Finset (Label (E 4))} {Drow n : ℕ} {ξ : ℝ},
    UnitCloud Q → NoAntipodes Q → Good R Q → S ⊆ Q.offDiag → Q.card^2 ≤ 4*S.card →
    (∀ p, Marginal (fun x : row Q S p => (radial p x.val).ofLp) Drow) →
    (∀ p u, fiber Q S p (radial p) u ≤ 100000000) →
    1 ≤ n → 0 ≤ ξ → Q.card ≤ n → n ≤ 4*Q.card → (distinctDistances Q:ℝ) ≤ (n:ℝ)^(2/3 : ℝ) →
    Drow ≤ ⌈(n:ℝ)^(2/3+ξ)⌉₊ → HighMotionSupply.moment (fun g : Frame 3 => g) Q n ξ →
    ∃ w : Ranked Q (Frame 3) K 2 (degree 2 n ξ), Control w n ξ (allowance 4 fee 100000000)
end Erdos1083.SphericalThreeMeasurements
end
end File_SphericalThreeMeasurements

section File_StudyPointBound
/-  # A signed point bound at the scale of a local three-dimensional motion packet -/
namespace Erdos1083.StudyPointBound
noncomputable section
open scoped Matrix
local notation "K₃" => CanonicalFrameField.F ℂ (CayleyCenter.Edge 3)
local notation "u₃" => CanonicalFrameField.u ℂ (CayleyCenter.Edge 3)
local notation "μ" => algebraMap ℂ K₃
def Bounds (fee : ℕ) : Prop :=
  ∀ (sgn : K₃), sgn = 1 ∨ sgn = -1 → ∀ {Z : Type} (T : Finset Z)
    (a b : Z → Fin 3 → ℂ) {D : ℕ}, 0 < D → T.card ≤ 1 * D^3 →
    CloudCharge.PointReg (K := K₃) T a b (4 * D) 1 → CloudCharge.PointClip T a b D 1 →
    T.card ≤ fee * max 1 1 * Hilbert.imageHilbert (BaseSupport.cloud fun i : T =>
      (μ ∘ b i) - (MixedFrameField.signedCayley (0 : Fin 3) sgn u₃) *ᵥ (μ ∘ a i)) D
end
end Erdos1083.StudyPointBound
end File_StudyPointBound

