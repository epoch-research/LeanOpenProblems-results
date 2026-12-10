import Submission.DimensionCap
import Submission.SphericalPhysical

/-! # Affine hyperplanes on genuine Euclidean and gnomonic data

A hyperplane in an affine patch of a sphere lifts to a central hyperplane
in the original Euclidean ambient space. Counts of sites are controlled by the
*physical* distance palette, not by distances after gnomonic projection.
-/

namespace Erdos1083.PhysicalPlaneCaps
open Finset SphericalCoordinates
open scoped RealInnerProductSpace

/-- An affine form with constant coefficient at `0`. -/
def val {n : ℕ} {k : Type*} [Field k] (w : Fin (n+1) → k) (z : Fin n → k) : k :=
  w 0 + ∑ j, w j.succ * z j

open Classical in
/-- Count on the original site labels, so no injectivity of the coordinate map
is needed. All affine hyperplanes (even with origin outside the cloud) are tested. -/
def Cap {X k : Type*} [Field k] {n : ℕ} (P : Finset X) (z : X → Fin n → k) (b : ℕ) : Prop :=
  ∀ w : Fin (n+1) → k, w ≠ 0 → (P.filter fun p => val w (z p) = 0).card ≤ b

private theorem inner_coord {n : ℕ} (w : V n) (p : E n) :
    ⟪WithLp.toLp 2 w,p⟫ = ∑ j, w j * p j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

private theorem normal_rank {d : ℕ} {v : E (d+1)} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ ≤ d := by
  have he := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,finrank_euclideanSpace_fin] at he
  omega

/-- Hyperplane occupancy for a Euclidean cloud from the lower-dimensional
Euclidean distance bound. The same constant handles every hyperplane and cloud. -/
theorem euclidean {d : ℕ} (h : DimensionCap.Euclidean d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset (E (d+1)), Cap P (fun p => p.ofLp)
      ⌊C * ((distinctDistances P : ℝ)+1)^((d:ℝ)/2+ε)⌋₊ := by
  classical
  obtain ⟨C,hC,hbound⟩ := h.flat_bounds (E:=E (d+1)) hε
  refine ⟨C,hC,?_⟩
  intro P w hw
  let Q := P.filter fun p => val w p.ofLp = 0
  change Q.card ≤ _
  obtain hQ | hQ := Q.eq_empty_or_nonempty
  · simp [hQ]
  obtain ⟨a,ha⟩ := hQ
  let v : E (d+1) := WithLp.toLp 2 (fun j => w j.succ)
  have eva (x : E (d+1)) : val w x.ofLp = w 0 + ⟪v,x⟫ := by rw [val,inner_coord]
  have ha' := (mem_filter.mp ha).2
  change val w a.ofLp = 0 at ha'
  rw [eva] at ha'
  have hv : v ≠ 0 := by
    intro hz
    apply hw
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [hz] using ha'
    · exact congrArg (fun x : E (d+1) => x i) hz
  apply Nat.le_floor
  apply hbound P Q (filter_subset _ _) a (ℝ ∙ v)ᗮ (normal_rank hv)
  intro x hx
  have hx' := (mem_filter.mp hx).2
  change val w x.ofLp = 0 at hx'
  rw [eva] at hx'
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right]
  linarith

/-- Hyperplane occupancy in *any* nonsingular physical spherical site patch.
A lifted site lies on a great subsphere, where the intrinsic dimension is `d`,
not `d+1`. Antipodes and repeated chart sites are allowed in this count. -/
theorem spherical {d : ℕ} (h : DimensionCap.Spherical d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : Frame (d+1)) (P : Finset (E ((d+1)+1))),
      (∀ p∈P, ‖p‖=1) → (∀ p∈P, R p 0 ≠ 0) → Cap P (site R)
        ⌊C * ((distinctDistances P : ℝ)+1)^((d:ℝ)/2+ε)⌋₊ := by
  classical
  obtain ⟨C,hC,hbound⟩ := h.flat_bounds (E:=E ((d+1)+1)) hε
  refine ⟨C,hC,?_⟩
  intro R P hu hchart w hw
  let Q := P.filter fun p => val w (site R p) = 0
  let v : E ((d+1)+1) := R.symm (WithLp.toLp 2 w)
  have hvR : R v = WithLp.toLp 2 w := R.apply_symm_apply _
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hvR
    exact hw (congrArg WithLp.ofLp hvR.symm)
  apply Nat.le_floor
  apply hbound P Q (filter_subset _ _) 0 0 1 (ℝ ∙ v)ᗮ (normal_rank hv)
  · intro x hx
    obtain ⟨hxP,hxv⟩ := mem_filter.mp hx
    rw [sub_zero,Submodule.mem_orthogonal_singleton_iff_inner_right]
    have he := eval_patchDot R v x (hchart x hxP)
    simp only [patchDot,map_add,MvPolynomial.eval_C,map_sum,map_mul,MvPolynomial.eval_X,hvR] at he
    change val w (site R x) = _ at he
    rw [hxv] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (hchart x hxP))
  · intro x hx
    simpa only [dist_zero_right] using hu x (mem_filter.mp hx).1

variable {X k : Type*} [Field k] {n b : ℕ} {P : Finset X} {z : X → Fin n → k}

/-- Extension fields do not enlarge affine hyperplane occupancy of a cloud of
rational (in particular, real) sites. Applying a scalar linear functional to a
nonzero coefficient gives one genuine base-field affine equation. -/
theorem Cap.over (h : Cap P z b) (F : Type*) [Field F] [Algebra k F] :
    Cap P (fun p j => algebraMap k F (z p j)) b := by
  classical
  intro w hw
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by contrapose! hw; exact funext hw
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k hi
  refine (card_le_card (t:=P.filter fun p => val (φ ∘ w) (z p) = 0) ?_).trans
    (h (φ ∘ w) (fun hz => hφ (congrFun hz i)))
  intro p hp
  obtain ⟨hpP,he⟩ := mem_filter.mp hp
  apply mem_filter.mpr ⟨hpP,?_⟩
  have he' := congrArg φ he
  change φ (w 0 + ∑ j, w j.succ * algebraMap k F (z p j)) = φ 0 at he'
  simp only [map_add,map_sum,map_zero] at he'
  convert he' using 2
  unfold val
  apply congrArg (φ (w 0) + ·)
  apply sum_congr rfl; intro j _
  change φ (w j.succ) * z p j = _
  rw [mul_comm (w _), ←Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

open Classical in
/-- Occupancy bound in a hyperplane specified relative to a center `a`, not
assumed to be a site. -/
theorem Cap.centered (h : Cap P z b) (a v : Fin n → k) (hv : v ≠ 0) :
    (P.filter fun x => (∑ i, v i*(z x-a) i) = 0).card ≤ b := by
  let w := Fin.cons (α:=fun _ : Fin (n+1) => k) (-(∑ i, v i * a i)) v
  have hw : w ≠ 0 := by intro he; apply hv; ext i; exact congrFun he i.succ
  apply (card_le_card (t:=P.filter fun x => val w (z x) = 0) ?_).trans (h w hw)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  simpa only [val,w,Fin.cons_zero,Fin.cons_succ,neg_add_eq_sub,Pi.sub_apply,
    mul_sub,Finset.sum_sub_distrib] using he

open Classical in
/-- Passing from physical labels to distinct sites only decreases occupancies. -/
theorem Cap.image (h : Cap P z b) : Cap (P.image z) id b := by
  classical
  intro w hw
  rw [filter_image]
  exact card_image_le.trans (h w hw)

open Classical in
/-- Exact projected-site cloud & `hplane` endpoint of `RadialLine.finite_radial`
for `n=3, F=ℂ`. No restriction on the center is necessary. -/
theorem Cap.projected_planes (h : Cap P z b) (F : Type*) [Field F] [Algebra k F]
    (a v : Fin n → F) (hv : v ≠ 0) :
    ((P.image (fun p j => algebraMap k F (z p j))).filter fun x =>
      (∑ i, v i * (x-a) i) = 0).card ≤ b :=
  (h.over F).image.centered a v hv

end Erdos1083.PhysicalPlaneCaps
