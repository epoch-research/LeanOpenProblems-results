import Mathlib
/-! # A finite two-label partition of unity cannot approximate a disk by short cells -/
namespace HN.GraphDisk1
open Set Metric MeasureTheory Filter Real
open scoped Topology
open Complex (I)

/-- A uniformly small perturbation of the identity on the rim of a disk must hit its center.
A logarithm of any supposed zero-free continuous displacement would have bounded imaginary part
on the whole disk. Along the rim its imaginary part minus the polar parameter thus takes the
value π somewhere, where the image is on the opposite radial half-line. -/
theorem center_mem_range {a : ℂ} {r : ℝ} (hr : 0<r)
    (F : closedBall a r → ℂ) (hc : Continuous F)
    (hclose : ∀x : closedBall a r, dist (x:ℂ) a = r → dist (F x) x.val < r) :
    a ∈ range F := by
  classical
  by_contra hn
  let D := closedBall a r
  let q : D := ⟨a,mem_closedBall_self hr.le⟩
  let : ContractibleSpace D := (convex_closedBall a r).contractibleSpace ⟨a,q.property⟩
  let : LocallyPathConnectedSpace D := (convex_closedBall a r).locallyPathConnectedSpace
  let G : C(D,ℂ) := ⟨fun x => F x-a,hc.sub continuous_const⟩
  have hnG (x : D) : G x ≠ 0 := fun h => hn ⟨x,sub_eq_zero.mp h⟩
  obtain ⟨L,⟨_,hL⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G
    (Complex.exp_log (hnG q)) hnG
  let U (t : ℝ) := (Circle.exp t : ℂ)
  have hU : Continuous U := continuous_subtype_val.comp Circle.exp.continuous
  let b (t : ℝ) : D := ⟨a+(r:ℂ)*U t, by
    simp [D,mem_closedBall,dist_eq_norm,abs_of_pos hr,U]⟩
  have hb : Continuous b := (continuous_const.add (continuous_const.mul hU)).subtype_mk _
  let H (t : ℝ) := (L (b t)).im-t
  have hH : Continuous H := (Complex.continuous_im.comp (L.continuous.comp hb)).sub continuous_id
  have hbdd := isCompact_range (Complex.continuous_im.comp L.continuous)
  obtain ⟨mx,hmx⟩ := hbdd.bddAbove
  obtain ⟨mn,hmn⟩ := hbdd.bddBelow
  have M (s:ℝ) : (L (b s)).im ≤ mx := hmx (mem_range_self (b s))
  have m (s:ℝ) : mn ≤ (L (b s)).im := hmn (mem_range_self (b s))
  obtain ⟨t,ht⟩ : π ∈ range H := mem_range_of_exists_le_of_exists_ge hH
    ⟨mx-π,by dsimp [H]; linarith [M (mx-π)]⟩
    ⟨mn-π,by dsimp [H]; linarith [m (mn-π)]⟩
  let z := L (b t)
  have hIm : z.im=t+π := by change z.im-t=π at ht; linarith
  have he : Complex.exp z = - (Real.exp z.re : ℂ)*U t := by
    calc
      Complex.exp z = Complex.exp ((z.re:ℂ) + (t:ℂ)*I + (π:ℂ)*I) := by
        apply congrArg Complex.exp
        calc
          z = (z.re:ℂ)+(z.im:ℂ)*I := (Complex.re_add_im z).symm
          _ = _ := by rw [hIm,Complex.ofReal_add]; ring
      _ = _ := by simp [Complex.exp_add,Complex.exp_pi_mul_I,U,Circle.coe_exp,Complex.ofReal_exp]
  have hrel : F (b t) - a = -(Real.exp z.re:ℂ)*U t := (congrFun hL (b t)).symm.trans he
  have Hbd := hclose (b t) (by simp [b,dist_eq_norm,U,abs_of_pos hr])
  rw [dist_eq_norm] at Hbd
  have hrw : F (b t) - (b t).val = -((Real.exp z.re+r:ℝ):ℂ)*U t := by
    rw [Complex.ofReal_add]; dsimp only [b]; linear_combination hrel
  simp only [hrw,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,U,Circle.norm_coe, mul_one,abs_of_pos (add_pos (Real.exp_pos _) hr)] at Hbd
  linarith [Real.exp_pos z.re]

open scoped Affine
private theorem volume_line_eq_zero (a b : ℂ) : volume ((line[ℝ,a,b] : AffineSubspace ℝ ℂ) : Set ℂ)=0 := by
  apply Measure.addHaar_affineSubspace
  intro h
  have hc := (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, h, AffineSubspace.direction_top] at hc
  simp at hc

/-- A continuous two-tag partition of unity whose active representatives all lie closer than
`d` to their point cannot exist on any set containing a closed disk of radius greater than `d`. -/
theorem no_binary_weights {V : Type*} [Fintype V] {Q : Set ℂ} {c : ℂ} {R d : ℝ}
    (hQ : closedBall c R ⊆ Q) (hd : 0<d) (hR : d < R) (p : V → ℂ)
    (w : Q → V → ℝ) (hw : Continuous w) (hpos : ∀x i, 0≤w x i)
    (hsum : ∀x,∑ i,w x i=1)
    (h2 : ∀x,∃a b,∀i,w x i ≠ 0 → i=a ∨ i=b)
    (hnear : ∀x i,w x i ≠ 0 → dist (p i) (x:ℂ)<d) : False := by
  classical
  let A := ⋃ i, ⋃ j, ((line[ℝ,p i,p j] : AffineSubspace ℝ ℂ) : Set ℂ)
  have hA : volume A = 0 := measure_iUnion_null fun _ => measure_iUnion_null fun _ => volume_line_eq_zero ..
  have hdense : Dense Aᶜ := volume.dense_of_ae <| ae_iff.mpr <| by simpa using hA
  obtain ⟨a,ha,hac⟩ := hdense.exists_mem_open isOpen_ball (nonempty_ball.mpr (sub_pos.mpr hR))
  have hsub : closedBall a d ⊆ Q := (closedBall_subset_closedBall' (by linarith [mem_ball.mp hac] : d+dist a c≤R)).trans hQ
  let J (x : closedBall a d) : Q := ⟨x,hsub x.2⟩
  have hJ : Continuous J := continuous_subtype_val.subtype_mk _
  let F (x : Q) : ℂ := ∑ i,w x i • p i
  have hF : Continuous F := continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).comp hw).smul continuous_const
  have hconv {S : Set ℂ} (hc : Convex ℝ S) (x : Q) (h : ∀i, w x i ≠ 0 → p i ∈ S) : F x ∈ S := by
    simpa only [F,finsum_eq_sum_of_fintype] using hc.finsum_mem (hpos x) (by simpa [finsum_eq_sum_of_fintype] using hsum x) h
  have hclose (x : Q) : dist (F x) (x:ℂ)<d := hconv (convex_ball x.val d) x (hnear x)
  obtain ⟨x,hx⟩ := center_mem_range hd (F ∘ J) (hF.comp hJ) fun x _ => hclose (J x)
  obtain ⟨i,j,hij⟩ := h2 (J x)
  have hm : F (J x) ∈ (line[ℝ,p i,p j] : AffineSubspace ℝ ℂ) := by
    apply hconv (AffineSubspace.convex _) (J x)
    intro k hk
    rcases hij k hk with rfl|rfl
    · exact left_mem_affineSpan_pair ..
    · exact right_mem_affineSpan_pair ..
  exact ha (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hx ▸ hm⟩⟩)

abbrev square : Set ℂ := {z | |z.re| ≤ 10 ∧ |z.im| ≤ 10}

/-- Fixed square API for rerouting the finite roots. -/
theorem no_square_simplex {V : Type*} [Fintype V] (p : V → ℂ)
    (f : square → stdSimplex ℝ V) (hc : Continuous f)
    (hpair : ∀x,∃a b,∀i,f x i ≠ 0 → i=a ∨ i=b)
    (hclose : ∀x i, f x i ≠ 0 → dist x.val (p i) ≤ 5) : False := by
  have hQ : closedBall (0:ℂ) 10 ⊆ square := by
    intro z hz; rw [mem_closedBall,dist_zero_right] at hz
    exact ⟨z.abs_re_le_norm.trans hz,z.abs_im_le_norm.trans hz⟩
  apply no_binary_weights (d:=6) hQ (by norm_num) (by norm_num) p
    (fun x => (f x : V→ℝ)) (continuous_subtype_val.comp hc)
    (fun x i => (f x).property.1 i) (fun x => (f x).property.2) hpair
  intro x i hi
  rw [dist_comm]; exact (hclose x i hi).trans_lt (by norm_num)

end HN.GraphDisk1
#print axioms HN.GraphDisk1.no_square_simplex
