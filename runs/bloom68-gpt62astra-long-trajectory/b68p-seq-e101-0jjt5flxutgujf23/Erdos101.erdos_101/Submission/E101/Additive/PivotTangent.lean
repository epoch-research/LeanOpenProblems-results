import Submission.E101.Additive.PivotMotion
import Submission.E101.Additive.PivotGeneric

/-! Image = tangent for the actual inner core. Parameters 0–2 are the A
private vector, 3–19 are the common generator and defect coordinates (the
fourth generator's last coordinate is omitted), and 20–22 are the B vector. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix LinearMap Module
abbrev Parameters := Fin 23 → ℝ
abbrev Form := Parameters →ₗ[ℝ] ℝ

def common (c : Fin 21) : Form := if c=14 then 0 else LinearMap.proj (Fin.ofNat 23 (if c.val<14 then c.val else c.val-1))
def wa (k : Fin 3) : Form := LinearMap.proj (Fin.ofNat 23 k.val)
def wb (k : Fin 3) : Form := LinearMap.proj (Fin.ofNat 23 (20+k.val))
def defect (p : Point ℝ) (k : Fin 3) : Form := den p • ![-common 19,-common 20,common 18] k

def privateW (p : Point ℝ) (r : Role) (k : Fin 3) : Form := match r with
  | A => wa k | B => wb k | C => wa k+wb k | D => wa k+p.z • wb k+p.t • defect p k

def params (p : Point ℝ) (r : Role) : Parameters →ₗ[ℝ] Raw := LinearMap.pi fun c =>
  if c.val<3 then privateW p r (Fin.ofNat 3 c.val) else common c

def profiles (p : Point ℝ) : Parameters →ₗ[ℝ] State := LinearMap.pi fun r =>
  (matrix p (packet r)).mulVecLin.comp (params p r)

def generator (v : Parameters) (f : Factor) : Vec := fun k => common (Fin.ofNat 21 (3*(f.val+1)+k.val)) v

theorem base_block (p : Point ℝ) (v : Parameters) (r) : block (params p r v) 0 = fun k => privateW p r k v := by
  funext k; fin_cases k <;> rfl

theorem gen_block (p : Point ℝ) (v : Parameters) (r) (f : Factor) : block (params p r v) (f.val+1) = generator v f := by
  funext k; fin_cases f <;> fin_cases k <;> rfl

theorem site_profiles (p : Point ℝ) (r : Role) (i : Cell) (v : Parameters) :
    site p r i (profiles p v) = read p r (slot r i) (x i) (y i) (params p r v) := by
  let w := if r=B then x i else y i
  let j := slot r i
  have e : (if r=B then p.eval (x i) else p.eval (y i)) = p.eval w := by dsimp [w]; split <;> rfl
  change (1-_)* (matrix p (packet r)).mulVec _ (endIdx j 0) + _*(matrix p (packet r)).mulVec _ (endIdx j 1) = _
  rw [e,packet_end,packet_end]; simp only [ite_true,show (1:Fin 2) ≠ 0 by decide,if_false]
  rw [← atWire_affine]; unfold atWire
  have hx : p.eval (chart r (level r j) w).1 = p.eval (x i) := by
    cases r <;> simp +decide [chart,w,j,qWire,x]
    · have hc := level_law p false i; simp [out,rho,x] at hc; linarith
    · have hd := level_law p true i; simp [out,rho,x] at hd; linarith
  have hy : p.eval (chart r (level r j) w).2 = p.eval (y i) := by cases r <;> simp +decide [chart,w,j,y]
  simp only [read_eq,hx,hy,j]

theorem profiles_tangent (p : Point ℝ) : (profiles p).range ≤ (jac p).ker := by
  rintro _ ⟨v,rfl⟩; apply (jac_zero_iff ..).mpr; intro b i
  simp only [site_profiles,read_eq,base_block,gen_block,phi_law,deriv_law]
  cases b <;> simp +decide [out,rho,dq,pWire,qWire,privateW,nrm,defect,sum5,Point.eval,
    show ∀ r, params p r v 18 = common 18 v by intro; rfl,
    show ∀ r, params p r v 19 = common 19 v by intro; rfl,
    show ∀ r, params p r v 20 = common 20 v by intro; rfl] <;> ring

theorem profiles_injective {p : Point ℝ} (h : Regular p) : Function.Injective (profiles p) := by
  apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
  intro v he
  have Z (r : Role) : params p r v = 0 := packet_unique h r rfl (by
    rw [Matrix.mulVec_zero]; exact congrFun he r)
  funext k
  let r := if k.val<20 then A else B
  let c := Fin.ofNat 21 (if k.val<14 then k.val else if k.val<20 then k.val+1 else k.val-20)
  have pick : params p r v c = v k := by dsimp only [r,c]; fin_cases k <;> rfl
  exact pick.symm.trans (congrFun (Z r) c)

/-- Rank-nullity now closes both inequalities, without assuming that the true
point is smooth or that motions arise by differentiating a path of redraws. -/
theorem image_eq_tangent {p : Point ℝ} (h : Regular p) : (profiles p).range = (jac p).ker := by
  have da := (matrix p axis).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at da
  have ra := h.axisRank; change 157 ≤ finrank ℝ (matrix p axis).mulVecLin.range at ra
  have dm := dim_motion_le_axis h
  apply Submodule.eq_of_le_of_finrank_le (profiles_tangent _) ?_
  rw [finrank_range_of_inj (profiles_injective h),finrank_fin_fun]; omega

theorem dim_motion {p : Point ℝ} (h : Regular p) : finrank ℝ (jac p).ker = 23 := by
  rw [← image_eq_tangent h,finrank_range_of_inj (profiles_injective h),finrank_fin_fun]

theorem axis_rank {p : Point ℝ} (h : Regular p) : (matrix p axis).rank = 157 := by
  have da := (matrix p axis).mulVecLin.finrank_range_add_finrank_ker
  have dm := dim_motion_le_axis h
  rw [finrank_fin_fun] at da; rw [dim_motion h] at dm
  have hr := h.axisRank; unfold Matrix.rank at hr ⊢; omega

theorem unique_parameters {p : Point ℝ} (h : Regular p) {w : State} (hw : jac p w = 0) :
    ∃! v, profiles p v = w := by
  obtain ⟨v,e⟩ := (image_eq_tangent h).ge (show w ∈ (jac p).ker from hw)
  exact ⟨v,e,fun q hq => profiles_injective h (hq.trans e.symm)⟩

end E101.Terminal.Pivot
