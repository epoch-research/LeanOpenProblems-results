import Submission.CurveZeros

/-! # Distance palette bounds for marked points on a curve

Real Euclidean points or gnomonic projections of unit-spherical points give
quadratic tests for each level of a pinned distance. Their product separates
any specified point of the curve from all the other marked (projective) points.
The curve and its function field may be over an arbitrary extension of ℝ.
-/

namespace Erdos1083.MetricCurveMass
open Finset MvPolynomial Module
open scoped RealInnerProductSpace EuclideanGeometry

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] [IsDomain A] [Fintype σ]

/-- The linear curve Hilbert upper bound in the presentation by `φ`. -/
abbrev HilbBound (φ : MvPolynomial σ k →ₐ[k] A) (e : ℕ) : Prop :=
  ∀ n, finrank k ((restrictTotalDegree σ k n).map φ.toLinearMap) ≤ e * (n+1)

/-- A marked point specializes the generic point. -/
abbrev On (φ : MvPolynomial σ k →ₐ[k] A) (w : σ → k) : Prop :=
  RingHom.ker φ ≤ RingHom.ker (aeval w)

/-- Combine the level tests centered at one marked point into one proper curve cut. -/
private theorem card_of_tests {e d : ℕ} (φ : MvPolynomial σ k →ₐ[k] A)
    (hcurve : HilbBound φ e) {W : Finset (σ → k)} (hon : ∀w ∈ W, On φ w)
    {w₀ : σ → k} (hbase : w₀ ∈ W) {α : Type*} (D : Finset α) (F : α → MvPolynomial σ k)
    (hproper : ∀t ∈ D, aeval w₀ (F t) ≠ 0) (hdeg : ∀t ∈ D, (F t).totalDegree ≤ d)
    (hcover : ∀w ∈ W, w ≠ w₀ → ∃ t∈D, aeval w (F t) = 0) :
    W.card ≤ d*D.card*e+1 := by
  classical
  let G := ∏ t∈D, F t
  have hG : φ G ≠ 0 := by
    intro hg
    have hh : aeval w₀ G = 0 := hon _ hbase (RingHom.mem_ker.mpr hg)
    rw [show aeval w₀ G = _ from map_prod _ F D] at hh
    exact (prod_ne_zero_iff.mpr hproper) hh
  have hh := BezoutCut.card_curve_zeros φ (W.erase w₀) (fun _ hw => hon _ (mem_of_mem_erase hw))
    hcurve G hG (fun w hw => by
      obtain ⟨t,ht,hvan⟩ := hcover w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
      exact (map_prod _ F D).trans (prod_eq_zero ht hvan))
  have hd : G.totalDegree ≤ d*D.card := (totalDegree_finsetProd D F).trans
    ((sum_le_sum hdeg).trans_eq (by simp [mul_comm]))
  exact (card_erase_add_one hbase).symm.trans_le (Nat.add_le_add_right
    (hh.trans (Nat.mul_le_mul_right _ hd)) _)

private lemma dist_mem {E : Type*} [MetricSpace E] {x y : E} {P : Finset E}
    (hx : x∈P) (hy : y∈P) (hne : x≠y) : dist x y∈distanceSet P :=
  mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩

private lemma ne_zero_of_dist_mem {E : Type*} [MetricSpace E] {P : Finset E} {t : ℝ}
    (ht : t∈distanceSet P) : t ≠ 0 := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ht
  exact dist_ne_zero.mpr (mem_offDiag.mp hx).2.2

section Euclidean
variable {d : ℕ}

/-- Ordinary squared level polynomial. -/
private noncomputable def euTest (p : ℝ^d) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, (X i-C (p i))^2 - C (t^2)

private lemma eval_euTest (p x : ℝ^d) (t : ℝ) :
    eval (x : Fin d → ℝ) (euTest p t) = dist p x ^ 2 - t^2 := by
  rw [dist_comm, EuclideanSpace.dist_sq_eq]
  simp [euTest, Real.dist_eq, sq_abs]

private lemma degree_euTest (p : ℝ^d) (t : ℝ) : (euTest p t).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
  apply totalDegree_finsetSum_le
  intro i _
  have h : (X i-C (p i)).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow _ _).trans (by omega)

/-- Euclidean coordinates on arbitrary field extension. -/
def coordK (k : Type*) [Field k] [Algebra ℝ k] (p : ℝ^d) : Fin d → k :=
  algebraMap ℝ k ∘ (p : Fin d → ℝ)

/-- Euclidean distance palette bound on all projected marks on a complex/field-`k` curve. -/
theorem euclidean_mass [Algebra ℝ k] (φ : MvPolynomial (Fin d) k →ₐ[k] A)
    {e : ℕ} (hcurve : HilbBound φ e) (P : Finset (ℝ^d)) (W : Finset (Fin d → k))
    (hW : ∀w∈W, ∃ x∈P, w=coordK k x) (hon : ∀w∈W, On φ w) :
    W.card ≤ 2*distinctDistances P*e+1 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · simp
  obtain ⟨p,hp,rfl⟩ := hW _ hw
  let c := algebraMap ℝ k
  exact card_of_tests φ hcurve hon hw (distanceSet P) (fun t => MvPolynomial.map c (euTest p t))
    (fun t ht => by
      change eval (c ∘ (p : Fin d → ℝ)) (MvPolynomial.map c _) ≠ 0
      rw [← map_eval,eval_euTest,dist_self]
      simpa [c] using pow_ne_zero 2 (ne_zero_of_dist_mem ht))
    (fun t _ => (Finset.sup_mono (support_map_subset c _)).trans (degree_euTest p t))
    (fun w hwm hne => by
      obtain ⟨x,hx,rfl⟩ := hW _ hwm
      refine ⟨dist p x,dist_mem hp hx (fun h => hne (by rw [h])),?_⟩
      change eval (c ∘ (x : Fin d → ℝ)) (MvPolynomial.map c _) = 0
      rw [← map_eval,eval_euTest,sub_self,map_zero])
end Euclidean
section Gnomonic
variable {d : ℕ}

/-- Real gnomonic coordinates, on either sign of the zeroth coordinate. -/
noncomputable def site (x : ℝ^(d+1)) : Fin d → ℝ := fun i => x i.succ / x 0

/-- Gnomonic coordinates at arbitrary extension-field coefficients. -/
noncomputable def siteK (k : Type*) [Field k] [Algebra ℝ k] (x : ℝ^(d+1)) : Fin d → k :=
  algebraMap ℝ k ∘ site x

@[simp] lemma site_neg (x : ℝ^(d+1)) : site (-x) = site x := by
  funext i; simp [site]

private noncomputable def lin (p : ℝ^(d+1)) : MvPolynomial (Fin d) ℝ :=
  C (p 0) + ∑ i, C (p i.succ) * X i

private noncomputable def den (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  1 + ∑ i, X i ^ 2

/-- Chord-length `t` between unit vectors has inner product `cosine t`. -/
noncomputable def cosine (t : ℝ) := 1 - t^2/2

/-- Sphere distance quadrics on gnomonic space, removing a uniformly nonzero
site-dependent scalar `(x 0)^2`. -/
private noncomputable def sphereTest (p : ℝ^(d+1)) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  lin p ^ 2 - C ((cosine t)^2) * den d

private lemma scaled_lin (p x : ℝ^(d+1)) (h : x 0 ≠ 0) :
    x 0 * eval (site x) (lin p) = inner ℝ p x := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [lin,map_add,map_sum,map_mul,eval_C,eval_X,site,Real.inner_apply,mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro i _; field_simp

private lemma scaled_den (x : ℝ^(d+1)) (h : x 0 ≠ 0) :
    (x 0)^2 * eval (site x) (den d) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp only [den,map_add,map_one,map_sum,map_pow,eval_X,site,mul_add,Finset.mul_sum,mul_one]
  congr 1
  apply Finset.sum_congr rfl; intro i _; field_simp

private lemma sphereTest_scaled (p x : ℝ^(d+1)) (h : x 0 ≠ 0) (t : ℝ) :
    (x 0)^2 * eval (site x) (sphereTest p t) = (inner ℝ p x)^2 - (cosine t)^2*‖x‖^2 := by
  simp only [sphereTest,map_sub,map_mul,map_pow,eval_C]
  calc _ = (x 0 * eval (site x) (lin p))^2 - (cosine t)^2*((x 0)^2*eval (site x) (den d)) := by ring
       _ = _ := by rw [scaled_lin _ _ h,scaled_den _ h]

private lemma degree_sphereTest (p : ℝ^(d+1)) (t : ℝ) : (sphereTest p t).totalDegree ≤ 2 := by
  have hd : (den d).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le (fun i _ => ?_)))
    exact (totalDegree_pow _ _).trans (by simp)
  have hl : (lin p).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le (fun i _ => ?_)))
    exact (totalDegree_mul _ _).trans (by simp)
  apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hd)

private lemma cosine_eq {p x : ℝ^(d+1)} (hp : ‖p‖=1) (hx : ‖x‖=1) :
    cosine (dist p x) = inner ℝ p x := by
  rw [cosine,dist_eq_norm,norm_sub_sq_real,hp,hx]; ring

private lemma eq_or_neg_of_inner_sq {p x : ℝ^(d+1)} (hp : ‖p‖=1) (hx : ‖x‖=1)
    (he : (inner ℝ p x)^2 = 1) : x=p ∨ x= -p := by
  rcases sq_eq_one_iff.mp he with hh|hh
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real p x, norm_sub_rev p x]
  · right
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    rw [add_comm x p]; nlinarith [norm_add_sq_real p x]

/-- Spherical curve mass in any gnomonic chart, with the palette taken from the
*original* metric. A mark is a projected point and the isometry `R` may vary
between applications. No positive-hemisphere or antipode-free hypothesis:
we discard chord levels with squared cosine `= 1` (the two projectively identical
points), not all such physical sites. -/
theorem gnomonic_mass [Algebra ℝ k] {E : Type*} [MetricSpace E] (R : E → ℝ^(d+1)) (hR : Isometry R)
    (φ : MvPolynomial (Fin d) k →ₐ[k] A) {e : ℕ} (hcurve : HilbBound φ e)
    (P : Finset E) (hunit : ∀p∈P, ‖R p‖ = 1) (W : Finset (Fin d → k))
    (hW : ∀w∈W, ∃ p∈P, (R p) 0 ≠ 0 ∧ w = siteK k (R p)) (hon : ∀w∈W, On φ w) :
    W.card ≤ 2*distinctDistances P*e+1 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl|⟨w₀,hw₀⟩
  · simp
  obtain ⟨p,hp,hp₀,rfl⟩ := hW _ hw₀
  let D := (distanceSet P).filter fun t => (cosine t)^2 ≠ 1
  let c := algebraMap ℝ k
  let F := fun t => MvPolynomial.map c (sphereTest (R p) t)
  have hu := hunit _ hp
  have hd : D.card ≤ distinctDistances P := card_filter_le ..
  apply (card_of_tests φ hcurve hon hw₀ D F (d:=2) ?_ ?_ ?_).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) _
  · intro t ht
    change eval (c ∘ site (R p)) (MvPolynomial.map c _) ≠ 0
    rw [← map_eval,map_ne_zero_iff _ c.injective]
    intro he
    have hh := sphereTest_scaled (R p) (R p) hp₀ t
    rw [he, mul_zero,real_inner_self_eq_norm_sq,hu] at hh
    exact (mem_filter.mp ht).2 (by linarith)
  · intro t _; exact (Finset.sup_mono (support_map_subset c _)).trans (degree_sphereTest ..)
  · intro w hwm hne; obtain ⟨x,hx,hx₀,rfl⟩ := hW _ hwm
    have hu' := hunit _ hx
    have hh : cosine (dist p x) = inner ℝ (R p) (R x) := by rw [← hR.dist_eq]; exact cosine_eq hu hu'
    have hne' : p ≠ x := fun he => hne (by rw [he])
    refine ⟨dist p x,mem_filter.mpr ⟨dist_mem hp hx hne',fun hq => ?_⟩,?_⟩
    · rw [hh] at hq
      rcases eq_or_neg_of_inner_sq hu hu' hq with hr | hr
      · exact hne (by rw [hr])
      · exact hne (by simp [siteK,hr])
    · change eval (c ∘ site (R x)) (MvPolynomial.map c _) = 0
      rw [← map_eval,map_eq_zero_iff _ c.injective]
      have he := sphereTest_scaled (R p) (R x) hx₀ (dist p x)
      rw [hh,hu'] at he
      simpa [hx₀] using he

/-- A physical site and its negative have the same image; the open chart is
injective on a set of unit sites containing no antipodal pair. -/
theorem site_injOn [Algebra ℝ k] (P : Finset (ℝ^(d+1)))
    (hu : ∀x∈P, ‖x‖=1) (hc : ∀x∈P, x 0 ≠ 0) (hn : ∀x∈P, -x∉P) :
    Set.InjOn (siteK k (d:=d)) (↑P : Set (ℝ^(d+1))) := by
  intro x hx y hy he
  let r := x 0 / y 0
  have hh : x = r • y := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change x 0 = (x 0 / y 0) * y 0
      field_simp [hc y hy]
    · change x j.succ = (x 0/y 0)*y j.succ
      have h0 : site x j=site y j := (algebraMap ℝ k).injective (congrFun he j)
      change x j.succ/x 0 = y j.succ/y 0 at h0
      have h1 := (div_eq_div_iff (hc x hx) (hc y hy)).mp h0
      field_simp [hc y hy]; linear_combination h1
  have hr : |r| = 1 := by
    have hq := congrArg norm hh; rwa [hu x hx,norm_smul,hu y hy,Real.norm_eq_abs,mul_one,eq_comm] at hq
  rcases abs_choice r with hr'|hr'
  · have hr1 : r=1 := hr'.symm.trans hr; simpa [hr1] using hh
  · have hr1 : r= -1 := by linarith
    have heq : x= -y := by simpa [hr1] using hh
    exact ((hn y hy) (heq ▸ hx)).elim

end Gnomonic
section Ideals
variable [Algebra ℝ k] {d : ℕ}

omit [Fintype σ] [Algebra ℝ k] in
private lemma on_quotient (I : Ideal (MvPolynomial σ k)) (y : σ → k)
    (hy : y ∈ zeroLocus k I) : On (Ideal.Quotient.mkₐ k I) y := by
  intro f hf
  exact mem_zeroLocus_iff.mp hy f (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hf))

/-- Form for actual ambient points lying on the curve ideal: at most `2se+1`
Euclidean points for a curve of Hilbert degree `e` in a cloud with `s` distances. -/
theorem euclidean_curve_bag (P Q : Finset (ℝ^d)) (hQ : Q ⊆ P)
    (I : Ideal (MvPolynomial (Fin d) k)) [I.IsPrime] {e : ℕ}
    (hil : ∀ n, BezoutCut.hilb I n ≤ e*(n+1)) (hon : ∀x∈Q, coordK k x ∈ zeroLocus k I) :
    Q.card ≤ 2*distinctDistances P*e+1 := by
  classical
  have hinj : Function.Injective (coordK k (d:=d)) := by
    intro x y h; apply PiLp.ext; intro i; exact (algebraMap ℝ k).injective (congrFun h i)
  rw [← card_image_of_injOn (s:=Q) hinj.injOn]
  refine euclidean_mass (Ideal.Quotient.mkₐ k I) hil P _ ?_ ?_
  · intro w hw; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ⟨x,hQ hx,rfl⟩
  · intro w hw; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact on_quotient I _ (hon _ hx)

/-- Gnomonic analogue for actual sphere sites in arbitrary ambient dimension,
including both signs in a rotated chart, provided the queried bag has no antipodes
after the chosen isometry. No absolute-irreducibility or real-form hypothesis. -/
theorem gnomonic_curve_bag {E : Type*} [MetricSpace E] (R : E → ℝ^(d+1)) (hR : Isometry R)
    (P Q : Finset E) (hQ : Q ⊆ P) (hu : ∀p∈P, ‖R p‖ = 1)
    (hc : ∀p∈Q, (R p) 0 ≠ 0) (hanti : ∀p∈Q,∀q∈Q, R q ≠ -R p)
    (I : Ideal (MvPolynomial (Fin d) k)) [I.IsPrime] {e : ℕ}
    (hil : ∀ n, BezoutCut.hilb I n ≤ e*(n+1)) (hon : ∀p∈Q, siteK k (R p) ∈ zeroLocus k I) :
    Q.card ≤ 2*distinctDistances P*e+1 := by
  classical
  have hinj : Set.InjOn (siteK k ∘ R) (↑Q : Set E) := by
    intro x hx y hy hh
    apply hR.injective
    apply site_injOn (k:=k) (Q.image R) _ _ _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hh
    · intro v hv; obtain ⟨q,hq,rfl⟩ := mem_image.mp hv; exact hu _ (hQ hq)
    · intro v hv; obtain ⟨q,hq,rfl⟩ := mem_image.mp hv; exact hc _ hq
    · intro v hv hnv; obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      obtain ⟨p,hp,he⟩ := mem_image.mp hnv; exact hanti _ hq _ hp he
  rw [← card_image_of_injOn hinj]
  refine gnomonic_mass R hR (Ideal.Quotient.mkₐ k I) hil P hu _ ?_ ?_
  · intro w hw; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ⟨x,hQ hx,hc _ hx,rfl⟩
  · intro w hw; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact on_quotient I _ (hon _ hx)
end Ideals
end Erdos1083.MetricCurveMass
