import Submission.HNSix.MatchChart

/-! # Projection comparison in a weak two-hue disk

Only the equal-projection form is needed. At a prospective pair on one
fiber, the upper intersection of the two unit circles is in the target
disk. In this disk the circumference about the first site carries the
second support (a singleton first support would be interior). Transport
on that circumference now excludes the second site itself. This avoids
any assumption about interior points on a given projection fiber.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section

@[simp] lemma dot_add (n p q : ℂ) : dot n (p+q) = dot n p + dot n q := by simp [dot]; ring
@[simp] lemma dot_sub (n p q : ℂ) : dot n (p-q) = dot n p - dot n q := by simp [dot]; ring
@[simp] lemma dot_smul (n : ℂ) (s : ℝ) (v : ℂ) : dot n (s • v) = s * dot n v := by simp [dot]; ring
@[simp] lemma dot_neg_left (n p : ℂ) : dot (-n) p = -dot n p := by simp [dot]; ring
@[simp] lemma dot_perp (n : ℂ) : dot n (n*I) = 0 := by simp [dot]; ring
lemma dot_comm (u v : ℂ) : dot u v = dot v u := by simp [dot]; ring
@[fun_prop] lemma continuous_dot (n : ℂ) : Continuous (dot n) := by unfold dot; fun_prop

/-- In one neighborhood of the center, cross-hue points on the same
    projection fiber coincide. This is a statement about closed supports. -/
def Compare (A B : Set ℂ) (x n : ℂ) : Prop := ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
    ∀ p ∈ U, ∀ q ∈ U, p ∈ A → q ∈ B → dot n p = dot n q → p = q

lemma Compare.symm {A B : Set ℂ} {x n} (h : Compare A B x n) : Compare B A x n := by
  obtain ⟨U,ho,hx,h⟩ := h
  exact ⟨U,ho,hx,fun p hp q hq h₁ h₂ he => (h q hq p hp h₂ h₁ he.symm).symm⟩
lemma compare_neg (A B : Set ℂ) (x n) : Compare A B x (-n) ↔ Compare A B x n := by
  simp only [Compare,dot_neg_left,neg_inj]

private lemma norm_mix {n w : ℂ} (hn : ‖n‖ = 1) (hw : dot n w = 0) (r : ℝ)
    (hh : r^2 + ‖w‖^2 / 4 = 1) : ‖(1 / 2 : ℝ) • w + r • n‖ = 1 := by
  have h : ‖(1 / 2 : ℝ) • w + r • n‖ ^ 2 = 1 := by
    rw [← dot_self]; simp only [dot_add,dot_smul]
    rw [dot_comm _ w, dot_comm _ n]; simp only [dot_add,dot_smul]
    rw [dot_comm w n,hw,dot_self,dot_self,hn]; linarith
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • w + r • n)]

/-- Local weak-pair comparison for the actual disk around `x+n`. -/
theorem compare_of_only {F : Hue → Set ℂ} (hF : IsFiveCover F) {a b : Hue} {x n : ℂ}
    (hn : ‖n‖ = 1) (hy : x+n ∈ only F {a,b}) : Compare (F a) (F b) x n := by
  let height := fun w : ℂ => Real.sqrt (1-‖w‖^2/4)
  let radius := fun w : ℂ => (1/2 : ℝ) • w + height w • n
  let target := fun pq : ℂ × ℂ => pq.1 + radius (pq.2-pq.1)
  have hT : Continuous target := by dsimp [target,radius,height]; fun_prop
  have hT0 : target (x,x) = x+n := by simp [target,radius,height]
  have hW : Continuous (fun pq : ℂ × ℂ => ‖pq.2-pq.1‖) := by fun_prop
  have good := ((hT.tendsto (x,x)).eventually ((open_only hF {a,b}).mem_nhds (hT0 ▸ hy))).and
    (hW.continuousAt.eventually_lt (g := fun _ => (2:ℝ)) continuousAt_const (x₀ := (x,x)) (by simp))
  obtain ⟨U,V,ho,hx,hv,hx',h⟩ := mem_nhds_prod_iff'.mp good
  refine ⟨U ∩ V,ho.inter hv,⟨hx,hx'⟩,?_⟩
  intro p hp q hq hpa hqb he
  by_contra hpq
  have hh := h (a := (p,q)) ⟨hp.1,hq.2⟩
  let w := q-p
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hw' : dot n w = 0 := by simpa [w] using (sub_eq_zero.mpr he.symm)
  have hw₂ : ‖w‖ < 2 := hh.2
  have hrad : 0 < 1-‖w‖^2/4 := by nlinarith [sq_lt_sq' (by linarith [norm_nonneg w] : -(2:ℝ) < ‖w‖) hw₂]
  have hr : 0 < height w := Real.sqrt_pos.mpr hrad
  have hr' : (height w)^2 + ‖w‖^2/4 = 1 := by dsimp [height]; rw [Real.sq_sqrt hrad.le]; ring
  let u := radius w
  let v := (1/2:ℝ) • w + (-(height w)) • n
  have hu : ‖u‖ = 1 := norm_mix hn hw' _ hr'
  have hvv : ‖v‖ = 1 := norm_mix hn hw' _ (by simpa using hr')
  have hsum : p+u+v = q := by apply Complex.ext <;> simp [u,v,radius,w] <;> ring
  have hdet : det u v ≠ 0 := by
    have hdet' : det n w ≠ 0 := by
      intro heq
      have he' := dot_det_sq n w
      rw [hw',heq,hn] at he'; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]
    have heq : det u v = height w * det n w := by simp [u,v,radius,det]; ring
    rw [heq]; exact mul_ne_zero hr.ne' hdet'
  obtain ⟨s,hs⟩ := exists_dir hu
  have hmem : p+dir s ∈ only F {a,b} := hs ▸ hh.1
  have harc : s ∈ arc F p b := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((continuous_const.add continuous_dir).tendsto s).eventually ((open_only hF {a,b}).mem_nhds hmem)] with t ht
    apply pair_other hF hpa ht
    simp [dist_eq_norm]
  have hno := transverse hF harc hvv (hs ▸ hdet)
  rw [hs,hsum] at hno; exact hno hqb

end
end HNSix.MatchGeom
