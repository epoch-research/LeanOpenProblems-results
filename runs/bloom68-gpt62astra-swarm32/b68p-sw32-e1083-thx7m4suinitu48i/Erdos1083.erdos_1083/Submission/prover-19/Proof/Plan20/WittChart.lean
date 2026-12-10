import Submission.Proof.Work.QuadricCore

/-! .                                                          -/
noncomputable section
namespace Erdos1083.WittChart20
open Finset LinearMap Module MvPolynomial
open QuadricCore (Good)
abbrev Pt (h : ℕ) := Fin h → ℝ
abbrev Poly (h : ℕ) := MvPolynomial (Fin h) ℝ
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- .                                         -/
def N (G : Good B) : Submodule ℝ V := (B G.e).ker ⊓ (B G.f).ker

theorem dim_N [FiniteDimensional ℝ V] (G : Good B) (hs : B.IsSymm) :
    finrank ℝ (N G) + 2 = finrank ℝ V := by
  let p := (B G.e).prod (B G.f)
  have sur : Function.Surjective p := by
    rintro ⟨u,v⟩
    refine ⟨u • G.f + v • G.e, ?_⟩
    ext <;> simp [p, G.ef, G.fe hs, G.ee, G.ff]
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective p sur, finrank_top, Module.finrank_prod,
    Module.finrank_self] at h
  rw [N, ← LinearMap.ker_prod]
  dsimp only [p] at h
  omega

structure Chart (G : Good B) (h : ℕ) where
  basis : Basis (Fin h) ℝ (N G)
variable {G : Good B} {h : ℕ}

def chart [FiniteDimensional ℝ V] (G : Good B) (hs : B.IsSymm)
    (hd : finrank ℝ V = h+2) : Chart G h := ⟨finBasisOfFinrankEq ℝ (N G) (by
      have := dim_N G hs
      omega)⟩

namespace Chart
variable (c : Chart G h) (hs : B.IsSymm)

def lift : Pt h →ₗ[ℝ] V := (N G).subtype.comp c.basis.equivFun.symm.toLinearMap
@[simp] theorem e_lift (w : Pt h) : B G.e (c.lift w) = 0 :=
  (c.basis.equivFun.symm w).property.1
@[simp] theorem f_lift (w : Pt h) : B G.f (c.lift w) = 0 :=
  (c.basis.equivFun.symm w).property.2

/-- .                                           -/
def projN (G : Good B) (hs : B.IsSymm) : V →ₗ[ℝ] N G := by
  let f := LinearMap.id (R := ℝ) (M := V) - (B G.f).smulRight G.e - (B G.e).smulRight G.f
  exact f.codRestrict (N G) fun v => ⟨G.e_normal v, G.f_normal hs v⟩
@[simp] theorem projN_val (v : V) : (projN G hs v : V) = G.normal v := rfl

def read : V →ₗ[ℝ] Pt h := c.basis.equivFun.toLinearMap.comp (projN G hs)
@[simp] theorem lift_read (v : V) : c.lift (c.read hs v) = G.normal v := by
  change ((c.basis.equivFun.symm (c.basis.equivFun (projN G hs v))) : V) = _
  rw [LinearEquiv.symm_apply_apply, projN_val]
@[simp] theorem read_lift (w : Pt h) : c.read hs (c.lift w) = w := by
  change c.basis.equivFun (projN G hs (c.lift w)) = _
  apply c.basis.equivFun.symm.injective
  apply Subtype.ext
  simp only [LinearEquiv.symm_apply_apply, projN_val, QuadricCore.Pair.normal, c.f_lift, c.e_lift,
    zero_smul, sub_zero]
  rfl
@[simp] theorem read_e : c.read hs G.e = 0 := by
  change c.basis.equivFun (projN G hs G.e) = 0
  rw [map_eq_zero_iff _ c.basis.equivFun.injective]
  ext
  simp [QuadricCore.Pair.normal, G.fe hs, G.ee]
@[simp] theorem read_f : c.read hs G.f = 0 := by
  change c.basis.equivFun (projN G hs G.f) = 0
  rw [map_eq_zero_iff _ c.basis.equivFun.injective]
  ext
  simp [QuadricCore.Pair.normal, G.ef, G.ff]

/-- .                                                                            -/
def gradeLift (w : Pt (h+1)) : V := G.f + c.lift (fun j => w j.succ) + w 0 • G.e

def gradeRead (v : V) : Pt (h+1) := Fin.cons (B G.f v) (c.read hs v)
@[simp] theorem e_gradeLift (w : Pt (h+1)) : B G.e (c.gradeLift w) = 1 := by
  simp [gradeLift, G.ef, G.ee]
include hs in
@[simp] theorem f_gradeLift (w : Pt (h+1)) : B G.f (c.gradeLift w) = w 0 := by
  simp [gradeLift, G.ff, G.fe hs]
@[simp] theorem gradeRead_gradeLift (w : Pt (h+1)) : c.gradeRead hs (c.gradeLift w) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [gradeRead, f_gradeLift c hs]
  · simp [gradeRead, gradeLift, c.read_f hs, c.read_e hs, c.read_lift hs]

theorem gradeLift_gradeRead {v : V} (hv : B G.e v = 1) : c.gradeLift (c.gradeRead hs v) = v := by
  simp only [gradeLift, gradeRead, Fin.cons_zero, Fin.cons_succ, c.lift_read,
    QuadricCore.Pair.normal, hv, one_smul]
  abel

/-- .                                                                                       -/
def mark (w : Pt h) : V := G.f + c.lift w - (B (c.lift w) (c.lift w) / 2) • G.e
@[simp] theorem e_mark (w : Pt h) : B G.e (c.mark w) = 1 := by
  simp [mark, G.ef, G.ee]
@[simp] theorem read_mark (w : Pt h) : c.read hs (c.mark w) = w := by
  simp [mark, c.read_e hs, c.read_f hs, c.read_lift hs]
include hs in
@[simp] theorem mark_null (w : Pt h) : B (c.mark w) (c.mark w) = 0 := by
  simp only [mark, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, G.ef, G.fe hs, G.ff, G.ee, c.e_lift, c.f_lift,
    hs.eq (c.lift w) G.e, hs.eq (c.lift w) G.f]
  ring

theorem mark_read {v : V} (hg : B G.e v = 1) (hv : B v v = 0) : c.mark (c.read hs v) = v := by
  have hcoef : B (G.normal v) (G.normal v) / 2 = - B G.f v := by
    rw [G.norm_normal hs, hg, hv]; ring
  rw [mark, c.lift_read, hcoef, QuadricCore.Pair.normal, hg, one_smul, neg_smul]
  abel

include hs in
theorem full_polar (w u : Pt (h+1)) : B (c.gradeLift w) (c.gradeLift u) =
    w 0 + u 0 + B (c.lift fun i => w i.succ) (c.lift fun i => u i.succ) := by
  simp only [gradeLift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, G.ef, G.fe hs, G.ff, G.ee, c.e_lift, c.f_lift,
    hs.eq (c.lift _) G.e, hs.eq (c.lift _) G.f]
  ring

/-- .                                                            -/
def normPoly : Poly h := ∑ i, ∑ j, X i * (X j * C (B (c.basis j) (c.basis i)))

/-- .                                                                                -/
def pull (L : Module.Dual ℝ V) : Poly h := C (L G.f) + ∑ i, X i * C (L (c.basis i))
    - C (L G.e / 2) * c.normPoly

theorem lift_sum (w : Pt h) : c.lift w = ∑ i, w i • (c.basis i : V) := by
  change (N G).subtype (c.basis.equivFun.symm w) = _
  simp only [Basis.equivFun_symm_apply, map_sum, map_smul, Submodule.subtype_apply]

theorem eval_normPoly (w : Pt h) : eval w c.normPoly = B (c.lift w) (c.lift w) := by
  rw [c.lift_sum]
  simp only [normPoly, map_sum, map_mul, eval_X, eval_C, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

@[simp] theorem eval_pull (L : Module.Dual ℝ V) (w : Pt h) : eval w (c.pull L) = L (c.mark w) := by
  simp only [pull, map_sub, map_add, eval_C, map_sum, map_mul, eval_X, c.eval_normPoly,
    mark, map_smul, smul_eq_mul]
  rw [show L (c.lift w) = ∑ i, w i * L (c.basis i) by simp [c.lift_sum]]
  ring

theorem degree_normPoly : c.normPoly.totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans (Nat.add_le_add (b := 1) (d := 1) (by simp) ?_)
  exact (totalDegree_mul ..).trans (by simp)

theorem degree_pull (L : Module.Dual ℝ V) : (c.pull L).totalDegree ≤ 2 := by
  refine (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans <| max_le (by simp) ?_) ?_)
  · exact totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  · exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using c.degree_normPoly)

/-- .                                                                                  
                                                                                             -/
theorem pull_ne_zero (L : Module.Dual ℝ V) (hL : L G.e ≠ 0) : c.pull L ≠ 0 := by
  intro hz
  have zero (w : Pt h) : L (c.mark w) = 0 := by rw [← c.eval_pull, hz, map_zero]
  have hf : L G.f = 0 := by simpa [mark] using zero 0
  let w : Pt h := c.basis.equivFun ⟨G.z, G.ez, G.fz⟩
  have he : c.lift w = G.z := by
    change ((c.basis.equivFun.symm (c.basis.equivFun ⟨G.z, G.ez, G.fz⟩)) : V) = _
    simp only [LinearEquiv.symm_apply_apply]
  have hv := zero w
  have hv' := zero (-w)
  simp only [mark, map_neg, map_sub, map_add, map_smul, LinearMap.neg_apply, smul_eq_mul, hf, he] at hv hv'
  have hprod : B G.z G.z * L G.e = 0 := by linear_combination -(hv+hv')
  exact (mul_ne_zero G.zz hL) hprod

theorem continuous_pull (L : Module.Dual ℝ V) : Continuous (fun w : Pt h => L (c.mark w)) := by
  simp_rw [← c.eval_pull]
  exact (c.pull L).continuous_eval

/-- .                               -/
def linearPart : Pt (h+1) →ₗ[ℝ] V := c.lift.comp (LinearMap.pi fun i => LinearMap.proj i.succ)
  + (LinearMap.proj (0 : Fin (h+1)) : Pt (h+1) →ₗ[ℝ] ℝ).smulRight G.e

theorem linearPart_apply (w : Pt (h+1)) : c.linearPart w = c.lift (fun j => w j.succ) + w 0 • G.e := rfl

theorem gradeLift_eq (w : Pt (h+1)) : c.gradeLift w = c.linearPart w + G.f := by
  rw [c.linearPart_apply, gradeLift]; abel

def affine : Pt (h+1) →ᵃ[ℝ] V where
  toFun := c.gradeLift
  linear := c.linearPart
  map_vadd' x y := by
    change c.gradeLift (y+x) = c.linearPart y + c.gradeLift x
    rw [c.gradeLift_eq, c.gradeLift_eq, map_add, add_assoc]

/-- .                                                                             
                                                                                        -/
def row (q : V) : Pt (h+1) →ᵃ[ℝ] ℝ := (B q).toAffineMap.comp c.affine

@[simp] theorem row_apply (q : V) (v : Pt (h+1)) : c.row q v = B q (c.gradeLift v) := rfl

include hs in
theorem vertex_test (w : Pt (h+1)) : c.pull (B (c.gradeLift w)) ≠ 0 := by
  apply c.pull_ne_zero
  rw [hs.eq, c.e_gradeLift]; exact one_ne_zero

/-- .                                                                             
                                                                                           -/
theorem proper_read {P : Poly h} (hn : P ≠ 0) :
    ∃ v : V, B G.e v = 1 ∧ B v v = 0 ∧ eval (c.read hs v) P ≠ 0 := by
  have h : ∃ w, eval w P ≠ 0 := by
    by_contra! hall; exact hn (MvPolynomial.funext (by simpa using hall))
  obtain ⟨w,hw⟩ := h
  exact ⟨c.mark w, c.e_mark w, c.mark_null hs w, by rwa [c.read_mark hs]⟩

/-- .                                                                                   -/
theorem nullWall_eq {P : Poly h} :
    {v : V | B G.e v = 1 ∧ B v v = 0 ∧ eval (c.read hs v) P = 0} =
      c.mark '' {w : Pt h | eval w P = 0} := by
  ext v
  constructor
  · rintro ⟨hg,hq,hp⟩
    exact ⟨c.read hs v, hp, c.mark_read hs hg hq⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨c.e_mark _, c.mark_null hs _, by rwa [c.read_mark hs]⟩

/-- .                                                                                 
                                                                               -/
theorem image_nullWall {n : ℕ} (e : V →ₗ[ℝ] Pt n) (P : Poly h) :
    e '' {v : V | B G.e v = 1 ∧ B v v = 0 ∧ eval (c.read hs v) P = 0} =
    (fun w i => eval w (c.pull ((LinearMap.proj i).comp e))) '' {w : Pt h | eval w P = 0} := by
  rw [c.nullWall_eq hs, Set.image_image]
  simp

end Chart
end Erdos1083.WittChart20
