import Submission.Lens
import Submission.Hankel
import Submission.Chords

/-! # Continuity away from zero for discrete radial positive definite functions on ℂ

We test the difference of two concentric rings of vectors, with the same
angular spacing. Each off-diagonal squared distance is a nonconstant
polynomial in the cosine of that angle. Averaging on an infinitesimal
window makes these terms continuous in the two radii. The term tested
against the central vector is independent of the angle.
-/

namespace Erdos508.Average.Radial
open Chords Polynomial Set Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section

variable {c : ℂ → ℝ}

def chordMean (c : ℂ → ℝ) (M : Mean ℝ) (i j : ℤ) (r q : ℝ) :=
  M (fun t => c (site j q t - site i r t))

def cross (c : ℂ → ℝ) (M : Mean ℝ) (r : ℝ) (i j : ℤ) (q : ℝ) :=
  chordMean c M i j q q - chordMean c M i j q r -
    (chordMean c M i j r q - chordMean c M i j r r)

lemma chord_cont (h : Radial c) {i j : ℤ} (ne : i ≠ j) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Ioo (-1) 1) (m : Lens t) (hp : 0 < eval t (chord i j r r)) :
    ContinuousAt (fun x : ℝ × ℝ => chordMean c m.toMean i j x.1 x.2) (r,r) := by
  let L := eval t (chord i j r r)
  obtain ⟨f,g,bf,bg,cg,hf,e⟩ := h.local_profile hp
  let Q (x : ℝ × ℝ) := eval t (chord i j x.1 x.2)
  have cq : Continuous Q := by
    unfold Q chord
    simp only [eval_sub,eval_C,eval_mul]
    fun_prop
  refine ((cg.comp cq).continuousAt (x := (r,r))).congr ?_
  have n : Set.Ioo (L-L/4) (L+L/4) ∈ 𝓝 L := Ioo_mem_nhds
    (sub_lt_self _ (by unfold L;positivity)) (lt_add_of_pos_right _ (by unfold L;positivity))
  filter_upwards [(cq.tendsto (r,r)) n,
    (eventually_gt_nhds hr).prod_nhds (eventually_gt_nhds hr)] with x hx hx'
  let p := chord i j x.1 x.2
  have d := Chords.degree ne hx'.1 hx'.2
  change g (eval t p) = m.toMean (fun u => c (site j x.2 u - site i x.1 u))
  rw [← m.eval_cont (f := fun u => g (eval u p)) ((cg.comp p.continuous).continuousAt (x := t))]
  rw [← m.transfer (bf.comp (fun u => eval u p)) (bg.comp (fun u => eval u p)) (fun M hm => e M hm p d)]
  apply m.localize
  change eval t p ∈ Set.Ioo (L-L/4) (L+L/4) at hx
  filter_upwards [(p.continuous.tendsto t) (Ioo_mem_nhds hx.1 hx.2),Ioo_mem_nhds ht.1 ht.2] with u hu hu'
  rw [h.at_sq (site j x.2 u - site i x.1 u),square _ _ _ _ hu']
  apply hf
  obtain ⟨a,b⟩ : eval u p ∈ Set.Ioo (L-L/4) (L+L/4) := hu
  apply abs_lt.mpr
  change -(L/4) < eval u p - L ∧ eval u p - L < L/4
  constructor <;> linarith

lemma cross_cont (h : Radial c) {i j : ℤ} (ne : i ≠ j) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Ioo (-1) 1) (m : Lens t) (hp : 0 < eval t (chord i j r r)) :
    ContinuousAt (cross c m.toMean r i j) r := by
  have u := h.chord_cont ne hr ht m hp
  have a : ContinuousAt (fun q : ℝ => q) r := continuousAt_id
  have b : ContinuousAt (fun _ : ℝ => r) r := continuousAt_const
  exact ((u.comp (f := fun q => (q,q)) (a.prodMk a)).sub (u.comp (f := fun q => (q,r)) (a.prodMk b))).sub
    ((u.comp (f := fun q => (r,q)) (b.prodMk a)).sub continuousAt_const)

lemma cross_le (h : Radial c) (M : Mean ℝ) (i j : ℤ) (r q : ℝ) : cross c M r i j q ≤ 4 := by
  have f (r q) : |chordMean c M i j r q| ≤ 1 := M.bound (fun _ => h.abs_le _)
  unfold cross
  linarith [_root_.abs_le.mp (f q q),_root_.abs_le.mp (f q r),
    _root_.abs_le.mp (f r q),_root_.abs_le.mp (f r r)]

lemma energy (h : Radial c) (n : ℕ) (M : Mean ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (n * (c q - c r))^2 ≤ ∑ i : Fin n, ∑ j : Fin n, cross c M r i.val j.val q := by
  obtain ⟨H,ng,ip,cp,V,hV⟩ := h.gram
  have norm (x) : ‖V x‖ = 1 := by
    have a := hV x x
    rw [sub_self,h.one,real_inner_self_eq_norm_sq] at a
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (a.trans (one_pow 2).symm)
  let U (i : Fin n) (t p : ℝ) := V (site i.val p t)
  let Y (i : Fin n) (t : ℝ) := U i t q - U i t r
  have hY (i t) : ‖Y i t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    unfold U
    rw [norm,norm]; norm_num
  let D := c q - c r
  let w := (n * D) • V 0
  have y (i : Fin n) (t p : ℝ) (hp : 0 < p) : ⟪U i t p,V 0⟫ = c p := by
    unfold U
    rw [real_inner_comm,hV,sub_zero]
    apply h.by_norm
    rw [norm_site _ hp.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have e (i : Fin n) : M (fun t => ⟪Y i t,w⟫) = n*D*D := by
    apply Eq.trans _ (M.const _)
    apply M.cong
    intro t
    unfold Y w
    rw [real_inner_smul_right,inner_sub_left,y i t q hq,y i t r hr]
  have b (i j : Fin n) (p s : ℝ) : Bnd (fun t => c (site j.val s t - site i.val p t)) := h.bnd _
  have xy (i j) : M (fun t => ⟪Y i t,Y j t⟫) = cross c M r i.val j.val q := by
    simp_rw [Y,U,inner_sub_left,inner_sub_right,hV]
    rw [M.sub ((b i j q q).sub (b i j q r)) ((b i j r q).sub (b i j r r)),
      M.sub (b i j q q) (b i j q r), M.sub (b i j r q) (b i j r r)]
    rfl
  have eq : ‖w‖ ^ 2 = (n*D)^2 := by
    unfold w
    rw [norm_smul,norm,mul_one,Real.norm_eq_abs,sq_abs]
  have a := M.energy_lower Y w hY
  simp_rw [e,xy,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  change (n*D)^2 ≤ _
  linarith

lemma real_cont (h : Radial c) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun q : ℝ => c q) r := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (5/ε^2)
  have np := lt_trans (by positivity : 0 < (5:ℝ)/ε^2) hn
  obtain ⟨t,ht,ht'⟩ := good_angle n hr
  obtain ⟨m⟩ := has_lens t
  let F (i j : Fin n) := cross c m.toMean r i.val j.val
  have near : ∀ᶠ q in 𝓝 r, ∀ i j : Fin n, F i j q ≤ (if i = j then 4 else 0) + 1/n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i = j
    · apply Eventually.of_forall
      intro q
      rw [if_pos ne]
      exact (h.cross_le _ _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
    · have cont : ContinuousAt (F i j) r := h.cross_cont (by omega) hr ht m (ht' i j ne)
      have z : F i j r = 0 := by simp [F,cross]
      have e : F i j r < (if i = j then 4 else 0) + 1/n := by rw [z,if_neg ne]; positivity
      exact (cont.eventually (gt_mem_nhds e)).mono (fun _ hq => le_of_lt hq)
  filter_upwards [near,eventually_gt_nhds hr] with q hq qp
  have b : (n*(c q-c r))^2 ≤ (n:ℝ)*5 := by
    apply (h.energy n m.toMean hr qp).trans
    apply (sum_le_sum fun i _ => sum_le_sum fun j _ => hq i j).trans
    simp [sum_add_distrib]
    field_simp
    linarith
  rw [Real.dist_eq]
  have a : (c q-c r)^2 < ε^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (n:ℝ))
    rw [mul_pow] at b
    apply b.trans_lt
    rw [sq (n:ℝ),mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn) np
  simpa only [abs_of_pos he] using sq_lt_sq.mp a

/-- A normalized real radial positive definite function on the *discrete*
additive group of the plane is continuous at every nonzero point. -/
theorem continuous_off_zero (h : Radial c) {z : ℂ} (hz : z ≠ 0) : ContinuousAt c z := by
  have e : c = (fun q : ℝ => c q) ∘ (fun w : ℂ => ‖w‖) := by
    funext w
    apply h.by_norm
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [e]
  exact (h.real_cont (norm_pos_iff.mpr hz)).comp continuousAt_id.norm

end
end Erdos508.Average.Radial

namespace Erdos508.Average.IsoMean

/-- Under invariant averaging, monochromatic agreement tends to zero as the
distance tends to a forbidden unit, for an arbitrary finite coloring. -/
theorem small_agreement (A : IsoMean) {α : Type} [Fintype α] [DecidableEq α]
    (f : ℂ → α) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, |dist x y - 1| < δ → A.M (matchesAt f x y) < ε := by
  have h := (A.radial f).real_cont (r := 1) zero_lt_one
  have e : A.corr f ((1:ℝ) : ℂ) < ε := by rw [A.corr_unit f hf (by simp)]; exact he
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (h.eventually (gt_mem_nhds e))
  refine ⟨δ,hd,?_⟩
  intro x y b
  rw [← A.corr_move, (A.radial f).by_norm (y := (dist x y : ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_eq_norm,norm_sub_rev])]
  exact hδ (by rw [Real.dist_eq];exact b)

end Erdos508.Average.IsoMean
