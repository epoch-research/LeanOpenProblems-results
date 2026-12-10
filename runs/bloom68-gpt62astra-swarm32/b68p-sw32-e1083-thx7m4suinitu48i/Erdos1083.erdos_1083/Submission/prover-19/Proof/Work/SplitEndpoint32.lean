import Submission.Proof.Work.SplitShore32
import Submission.Proof.Work.PolarRanks28
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.SliceDim32

/-! # Native affine chart and bounded tests on each homogeneous split-polar shore

For a type bin of maximal vector rank `c+1` a `Shore` is a codimension `c` cut,
with a single grade normalizing all section lines. In its affine coordinates,
`hit` tests perpendicularity to an entire opposite subspace. Its quadratic sum
of squares is used only for convenience: the individual equations all have degree one.
-/
noncomputable section
namespace Erdos1083.SplitEndpoint32
open PolarClaims5 SplitShore32 PolarSection PolarRanks28 Module Finset MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {d e f c δ θ : ℕ} {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)}

/-- Dimension of the grade-one vector slice, fixed before the finite input. -/
abbrev width (d c : ℕ) := 2*d+1-c
abbrev Pt (n : ℕ) := Fin n → ℝ

variable (s : Shore B X Y c) (hd : finrank ℝ V = 2*d+2)

include hd in
theorem ker_rank : finrank ℝ s.g.ker = width d c + 1 := by
  have h := s.reg_top.1
  rw [inf_of_le_right le_top,finrank_top ℝ V] at h
  have hne : s.x0 ≠ 0 := by intro h; simpa [h] using s.x0_grade
  have hp : 0 < finrank ℝ s.g.ker := finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨s.x0,s.x0_mem⟩,fun h => hne (congrArg Subtype.val h)⟩
  unfold width; omega

def chart : RootSlice.Chart s.ell s.g.ker (width d c) :=
  RootSlice.chartOf s.ell s.g.ker (ker_rank s hd) s.x0 s.x0_mem s.x0_grade

def coord (U : X) : Pt (width d c) :=
  (chart s hd).equiv.symm ⟨s.x U,(s.x_mem U).2,s.x_grade U⟩

@[simp] theorem F_coord (U : X) : (chart s hd).F (coord s hd U) = s.x U :=
  (chart s hd).F_equiv_symm _

theorem coord_inj : Function.Injective (coord s hd) := fun U J h =>
  s.x_injective (by simpa only [F_coord] using congrArg (chart s hd).F h)

/-- Whole-label readout for f480; outside the current bin it is arbitrary. -/
def point (U : Space V) : Pt (width d c) := by
  classical exact if h : U ∈ X then coord s hd ⟨U,h⟩ else 0

@[simp] theorem point_val (U : X) : point s hd U.val = coord s hd U := by classical simp [point]

theorem point_injOn : Set.InjOn (point s hd) (X : Set (Space V)) := by
  intro u hu v hv h
  have hu' : u∈X := hu
  have hv' : v∈X := hv
  have hc : coord s hd ⟨u,hu'⟩ = coord s hd ⟨v,hv'⟩ := by simpa only [point,dif_pos hu',dif_pos hv'] using h
  exact congrArg Subtype.val (coord_inj s hd hc)

/-- Original linear test for a single vector in an opposite carrier. -/
def equation (v : V) := (chart s hd).affinePoly (B v)

theorem equation_degree (v : V) : (equation s hd v).totalDegree ≤ 1 :=
  (chart s hd).totalDegree_affinePoly_le _

@[simp] theorem eval_equation (z : Pt (width d c)) (v : V) :
    eval z (equation s hd v) = B v ((chart s hd).F z) := (chart s hd).eval_affinePoly _ _

/-- Equations in a basis of `J`; there are exactly `finrank ℝ J` before any repetitions. -/
def hit (J : Space V) := ∑ a : Fin (finrank ℝ J), equation s hd ((finBasis ℝ J a).val) ^ 2

theorem hit_degree (J : Space V) : (hit s hd J).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun a _ => (totalDegree_pow ..).trans (by have := equation_degree s hd (finBasis ℝ J a); omega)

@[simp] theorem eval_hit (J : Space V) (z : Pt (width d c)) : eval z (hit s hd J) = 0 ↔
    (chart s hd).F z ∈ B.orthogonal J := by
  rw [hit,map_sum]
  simp only [map_pow,eval_equation]
  constructor
  · intro h
    have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
    have hp : (B.flip ((chart s hd).F z)).domRestrict J = 0 := (finBasis ℝ J).ext fun a =>
      sq_eq_zero_iff.mp (hz a (mem_univ a))
    exact fun v hv => LinearMap.congr_fun hp (⟨v,hv⟩:J)
  · intro h
    exact sum_eq_zero fun a _ => by rw [h _ (finBasis ℝ J a).property,zero_pow (by decide : 2≠0)]

theorem eval_hit_marker (U : X) (J : Y) : eval (coord s hd U) (hit s hd J.val) = 0 ↔ Perp B U.val J.val := by
  rw [eval_hit,F_coord,s.mem_polar_iff]

theorem eval_hit_point {U J : Space V} (hU : U∈X) (hJ : J∈Y) :
    eval (point s hd U) (hit s hd J) = 0 ↔ Perp B U J := by
  simpa only [point,dif_pos hU] using eval_hit_marker s hd ⟨U,hU⟩ ⟨J,hJ⟩

/-- `δ=0` is the null-flat bin; its markers ARE null. In the spanning-quadric
bin only the carrier, not its linear section marker, is tested for nullity. -/
def guard (δ : ℕ) : MvPolynomial (Fin (width d c)) ℝ := if δ=0 then (chart s hd).quadPoly B else 0

theorem guard_degree (δ : ℕ) : (guard s hd δ).totalDegree ≤ 2 := by
  by_cases h : δ=0
  · simpa [guard,h] using (chart s hd).totalDegree_quadPoly_le B
  · simp [guard,h]

def root (δ : ℕ) : Set (Pt (width d c)) := {z | eval z (guard s hd δ) = 0}
def cut (δ : ℕ) (J : Space V) : Set (Pt (width d c)) :=
  root s hd δ ∩ {z | eval z (hit s hd J) = 0}

theorem mem_root (z : Pt (width d c)) : z ∈ root s hd δ ↔ δ=0 → B ((chart s hd).F z) ((chart s hd).F z) = 0 := by
  by_cases h : δ=0 <;> simp [root,guard,h]

omit [FiniteDimensional ℝ V] in
private theorem null_of_rank {i : ℕ} {U : Space V} (hU : QuadricCore.Carrier B i U) (h : finrank ℝ U = i+1) :
    QuadricCore.TotallyNull B U := by
  rcases hU with hn | hg
  · exact hn.1
  · have := hg.2; omega

private theorem rank_bit {J : Space V} (hs : B.IsSymm) (hJ : QuadricCore.Carrier B f J)
    (h : finrank ℝ J = f+1+θ) (hθ : θ=1) : 3 ≤ formRank B J := by
  rcases hJ with hn | ⟨⟨g⟩, _⟩
  · have := hn.2; omega
  · exact g.finrank_range_ge (QuadricCore.restrict_symm B hs J)

theorem mark_mem_root (U : X) (hU : QuadricCore.Carrier B e U.val) (hu : finrank ℝ U.val = e+1+δ) :
    coord s hd U ∈ root s hd δ := by
  rw [mem_root,F_coord]
  rintro rfl
  exact null_of_rank hU hu (s.x U) (s.x_mem U).1 (s.x U) (s.x_mem U).1

theorem mark_mem_cut_iff (U : X) (J : Y) (hU : QuadricCore.Carrier B e U.val)
    (hu : finrank ℝ U.val = e+1+δ) : coord s hd U ∈ cut s hd δ J.val ↔ Perp B U.val J.val :=
  and_iff_right_of_imp (fun _ => mark_mem_root s hd U hU hu) |>.trans (eval_hit_marker s hd U J)

private theorem not_null_of_rank {T : Space V} (hn : 0 < formRank B T) :
    ¬ (∀ x∈T, ∀ y∈T, B x y = 0) := by
  intro h
  exact hn.ne' (formRank_eq_zero_iff.mpr fun y hy x hx => h x hx y hy)

section Dimensions
variable {s hd} (t : Shore B X Y (e+δ)) (hi : finrank ℝ V = 2*d+2)

/-- The *whole* support of the homogeneous type bin, with dimension fixed before
looking at the finite selected set. -/
theorem dim_root (hs : B.IsSymm) (hn : B.Nondegenerate) (he : 2 ≤ d-e) (hδ : δ≤1) :
    RealRank.dim (root t hi δ) ≤ 2*d-e := by
  let C := chart t hi
  have ht := regular_ambient_ranks hn t.reg_top
  by_cases hb : δ=0
  · have hpos : 0 < formRank B t.g.ker := by omega
    have h := SliceDim32.dim_le_of_subset_quadLocus C t.g.ker le_rfl B hs (not_null_of_rank hpos)
      (S := root t hi δ) (fun z hz => ⟨C.F_mem z,(mem_root t hi _).mp hz hb⟩)
    omega
  · have h := SliceDim32.dim_le_of_subset_linearLocus C t.g.ker le_rfl (S := root t hi δ) (fun z _ => C.F_mem z)
    omega

/-- On each full opposite test the common bound is `s-1-θ`, where `θ` is
the *opposite* rank bit. The source bit affects the affine slice dimension and
whether its quadric equation is enforced, and these two effects cancel exactly. -/
theorem dim_cut (hs : B.IsSymm) (hn : B.Nondegenerate) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (hδ : δ≤1) (hθ : θ≤1) (J : Y) (hJ : QuadricCore.Carrier B f J.val) (hj : finrank ℝ J.val = f+1+θ) :
    RealRank.dim (cut t hi δ J.val) ≤ (d-e)+(d-f)-1-θ := by
  let C := chart t hi
  let T := reducedPolar B J.val t.g
  have hr := homogeneous_test_ranks (δr := δ) hs hn hi hj (by omega : e≤d) (by omega : f+θ≤d) (t.reg_polar J)
  have hl : ∀ z ∈ cut t hi δ J.val, C.F z ∈ T := fun z hz => ⟨(eval_hit t hi _ _).mp hz.2,C.F_mem z⟩
  change finrank ℝ T = _ ∧ formRank B T = _ at hr
  by_cases hb : δ=0
  · have hpos : 0 < formRank B T := by
      have hcomp := rank_bit hs hJ hj
      rw [hr.2]; change 0 < min (finrank ℝ T) _; omega
    have := SliceDim32.dim_le_of_subset_quadLocus C T inf_le_right B hs (not_null_of_rank hpos)
      (S := cut t hi δ J.val) (fun z hz => ⟨hl z hz,(mem_root t hi _).mp hz.1 hb⟩)
    omega
  · have := SliceDim32.dim_le_of_subset_linearLocus C T inf_le_right (S := cut t hi δ J.val) hl
    omega

include hi in
/-- Distinct linear supports of the tests, even when their affine parts in the
chosen chart are empty. -/
theorem spaces_injective (hn : B.Nondegenerate) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (hδ : δ≤1) (hθ : θ≤1) (hY : ∀ J ∈ Y, finrank ℝ J = f+1+θ) :
    Function.Injective (fun J : Y => reducedPolar B J.val t.g) := by
  intro i j hij
  by_contra hne
  have hi' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  exact reducedPolar_ne hn hi' ((hY i.val i.property).trans (hY j.val j.property).symm)
    (by rw [hY i.val i.property,hi]; omega) (t.reg_polar_sup i j) hij

end Dimensions
end Erdos1083.SplitEndpoint32
