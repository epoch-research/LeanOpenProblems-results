import Submission.HN.ResearchDense4.AngularTopology
import Submission.HN.ResearchDense4.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


namespace HN4.Angular
open Set Filter Metric
open scoped Topology
noncomputable section


def rot : Circle := ⟨⟨1/2,Real.sqrt 3/2⟩, by
  apply mem_sphere_zero_iff_norm.mpr
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]⟩

lemma rot_sq : (rot : ℂ)^2 = rot - 1 := by
  apply Complex.ext <;> simp [rot,pow_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
lemma rot_cube : rot^3 = -1 := by
  apply Circle.ext; simp only [Circle.coe_pow,Circle.coe_neg,Circle.coe_one]
  linear_combination ((rot : ℂ) + 1)*rot_sq
lemma rot_six : rot^6 = 1 := by rw [show 6=3*2 by decide,pow_mul,rot_cube]; simp


def step (j : Fin 6) : Circle ≃ₜ Circle := Homeomorph.mulLeft (rot ^ j.val)

lemma step_act (i j : Fin 6) (x : Circle) : step (i+j) x = step j (step i x) := by
  change rot^((i+j).val)*x = rot^j.val*(rot^i.val*x)
  have h (n : Nat) : rot^(n % 6) = rot^n := by
    calc rot^(n%6) = rot^(n%6+6*(n/6)) := by rw [pow_add,pow_mul,rot_six,one_pow,mul_one]
         _ = rot^n := by rw [Nat.mod_add_div]
  rw [Fin.val_add,h,pow_add]; ac_rfl

@[simp] lemma step_zero (x : Circle) : step 0 x = x := by simp [step]
@[simp] lemma step_one (x : Circle) : step 1 x = rot*x := by simp [step]
@[simp] lemma step_three (x : Circle) : step 3 x = -x := by
  change rot^3*x=-x; rw [rot_cube,neg_one_mul]

lemma norm_rot_sub : ‖(rot : ℂ)-1‖ = 1 := by
  rw [← rot_sq,norm_pow,Circle.norm_coe,one_pow]
lemma norm_rot_add : ‖1+(rot : ℂ)‖ = Real.sqrt 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Complex.sq_norm, Real.sq_sqrt (by norm_num)]
  simp [rot,Complex.normSq_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
lemma adjacent_distance (p : Plane) (u : Circle) : dist (p+↑u) (p+↑(rot*u)) = 1 := by
  rw [dist_comm,Complex.dist_eq,Circle.coe_mul,show p+↑rot*↑u-(p+↑u)=(↑rot-1)*(↑u:ℂ) by ring,
    norm_mul,norm_rot_sub,Circle.norm_coe,one_mul]
lemma adjacent_cross (u : Circle) : planeCross (u : ℂ) (↑(rot*u)) ≠ 0 := by
  have hn := Circle.normSq_coe u
  simp only [Complex.normSq_apply] at hn
  have he : planeCross (u : ℂ) (↑(rot*u)) = Real.sqrt 3/2 * ((u : ℂ).re*(u:ℂ).re+(u:ℂ).im*(u:ℂ).im) := by
    rw [Circle.coe_mul]; simp [planeCross,rot,Complex.mul_re,Complex.mul_im]; ring
  rw [he,hn,mul_one]; positivity


def rimHomeo (p : Plane) : Circle ≃ₜ Metric.sphere p 1 where
  toFun u := ⟨p+u, by simp [Circle.norm_coe]⟩
  invFun z := ⟨(z:Plane)-p, by apply mem_sphere_zero_iff_norm.mpr; simpa only [mem_sphere,Complex.dist_eq] using z.property⟩
  left_inv _ := Circle.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _

lemma map_rim_nhds (p : Plane) (u : Circle) :
    Filter.map (fun v : Circle => p+↑v) (𝓝 u) = 𝓝[Metric.sphere p 1] (p+↑u) := by
  change map (Subtype.val ∘ rimHomeo p) _ = _
  rw [← Filter.map_map, (rimHomeo p).map_nhds_eq, map_nhds_subtype_val]; rfl

end
end HN4.Angular

namespace HN4.Chart
open Set Filter Angular Metric
open scoped Topology
noncomputable section
variable (C : Chart)

theorem dense_angular_regular {X : Type*} [TopologicalSpace X] {γ : X → Plane} (h : Continuous γ) :
    Dense (Regular (C.L ∘ γ)) := by
  apply dense_regular_closed (s := C.F) (fun _ => isClosed_closure) h
  intro x y H; ext i; exact (C.mem_L).trans ((H i).trans (C.mem_L).symm)


theorem sphere_regular_open_dense (p : Plane) (r : ℝ) :
    IsOpen (Regular (fun x : Metric.sphere p r => C.L x)) ∧
      Dense (Regular (fun x : Metric.sphere p r => C.L x)) :=
  ⟨open_regular _,C.dense_angular_regular continuous_subtype_val⟩


theorem sphere_regular_card_le_two {p : Plane} {r : ℝ} (hr : 0<r) {x : Metric.sphere p r}
    (hx : x ∈ Regular (fun z : Metric.sphere p r => C.L z)) : (C.L x).card ≤ 2 := by
  have hd := Metric.mem_sphere.mp x.property
  apply C.card_le_two_of_arc_germs (p := p) (dist_ne_zero.mp (hd.trans_ne hr.ne'))
  intro i hi; rw [hd,← map_nhds_subtype_val x,Filter.mem_map]
  exact (show ∀ᶠ z : Metric.sphere p r in 𝓝 x, C.L z=C.L x from hx).mono fun z hz =>
    C.mem_L.mp (show i ∈ C.L z by rw [hz]; exact hi)

abbrev rimList (p : Plane) (u : Circle) := C.L (p+u)
abbrev rimReg (p : Plane) := Regular (C.rimList p)

theorem rim_regular_open_dense (p : Plane) : IsOpen (C.rimReg p) ∧ Dense (C.rimReg p) :=
  ⟨open_regular _, C.dense_angular_regular (continuous_const.add continuous_subtype_val)⟩

theorem rim_arc {p : Plane} {u : Circle} (hu : u ∈ C.rimReg p) {i : Label} (hi : i ∈ C.rimList p u) :
    C.F i ∈ 𝓝[sphere p 1] (p+↑u) := by
  rw [← map_rim_nhds]; exact (show ∀ᶠ v in 𝓝 u, C.rimList p v = C.rimList p u from hu).mono
    fun v hv => C.mem_L.mp (show i ∈ C.rimList p v by rw [hv]; exact hi)

theorem rim_card_le_two {p : Plane} {u : Circle} (hu : u ∈ C.rimReg p) :
    (C.rimList p u).card ≤ 2 := by
  have hd : dist (p+↑u) p = 1 := by simp [Circle.norm_coe]
  apply C.card_le_two_of_arc_germs (dist_ne_zero.mp (hd.trans_ne one_ne_zero))
  intro i hi; rw [hd]; exact C.rim_arc hu hi

theorem rim_disjoint {p : Plane} {u : Circle} (hu : u ∈ C.rimReg p) :
    Disjoint (C.rimList p u) (C.rimList p (rot*u)) :=
  C.disjoint_lists_of_unit_arc (p := p) (by simp [Circle.norm_coe])
    (by simp [Circle.norm_coe]) (adjacent_distance p u) fun _ => C.rim_arc hu

theorem rim_sum_disjoint {p : Plane} {u : Circle} (hu : u ∈ C.rimReg p) (hv : rot*u ∈ C.rimReg p) :
    Disjoint (C.rimList p u ∪ C.rimList p (rot*u)) (C.L (p+↑u+↑(rot*u))) :=
  C.sum_disjoint_parent_lists (Circle.norm_coe _) (Circle.norm_coe _) (adjacent_cross _)
    (fun _ => C.rim_arc hu) (fun _ => C.rim_arc hv)
end
end HN4.Chart
