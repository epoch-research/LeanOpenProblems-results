import Submission.E101.Model.RefitGrid
import Submission.E101.Model.GaugeChartPoly

/-! # Compact macro coordinates and the lab dilation

Translate **after** dilating: the constant coefficient is the value at the
macro corner, and all the other coefficients carry at least one power of
`1/R`. The estimate is in the original six-coefficient norm on the symbol
space, independently of the local frame.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory Filter Set TopologicalSpace E101.Gauge
open scoped Topology
noncomputable section
abbrev Tag := unitInterval × unitInterval

def tag : C(Plane,Tag) := ⟨fun q => (projIcc 0 1 zero_le_one q.1,projIcc 0 1 zero_le_one q.2),
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩

def point (a : Tag) : Plane := (a.1.val,a.2.val)

@[fun_prop] theorem continuous_point : Continuous point :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem point_tag {q : Plane} (hq : q ∈ unitWindow.region) : point (tag q) = q := by
  rw [unit_region] at hq
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ico_subset_Icc_self hq.1)))
    (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ico_subset_Icc_self hq.2)))

variable {b : ℕ} {C : Set (ℝ × Vec b)}
abbrev Poly (C : Set (ℝ × Vec b)) := GaugePoly.Space C

/-- A constant *local polynomial*, not the input polynomial. -/
def target (P : Poly C) (q : Plane) : Poly C := GaugePoly.constMap C (P.val.eval q)

@[fun_prop] theorem continuous_target : Continuous (fun u : Poly C × Plane => target u.1 u.2) :=
  (GaugePoly.constMap C).continuous_of_finiteDimensional.comp
    (QPoly.continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

abbrev polyList (C : Set (ℝ × Vec b)) := denseSeq (Poly C)

/-- One member of the fixed dense list approximates the adaptive target on the *entire* macro tag. -/
theorem exists_uniform_poly (P : Poly C) {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, ∀ a : Tag,
    ‖target P (point a) - target (polyList C i) (point a)‖ < ε := by
  let f : C(Poly C × Tag,Poly C) := ⟨_,continuous_target.comp (continuous_fst.prodMk (continuous_point.comp continuous_snd))⟩
  have h := f.curry.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f.curry P) hε)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq (Poly C)).mem_nhds h
  have hh : dist (f.curry P) (f.curry (polyList C i)) < ε := (dist_comm ..).trans_lt hi
  refine ⟨i,fun a => ?_⟩
  exact (ContinuousMap.dist_apply_le_dist (f := f.curry P) (g := f.curry (polyList C i)) a).trans_lt hh

/-- This same polynomial is used at every root of a fixed crop. -/
def labPoly (P : Poly C) (t : ℝ) : Poly C := ⟨P.val.dilate t,fun x hx => by rw [QPoly.symbol_dilate,P.property x hx,mul_zero]⟩

private theorem six (j : Fin 6) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +revert

private theorem translate_dilate (P : QPoly b) (g : Plane) (t : ℝ) :
    (P.dilate t).translate g = (P.translate (t • g)).dilate t := by
  funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [QPoly.dilate,QPoly.translate,QPoly.mk,QPoly.eval,QPoly.quad] <;> (try simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]) <;> ring

private theorem dilate_sub_bound (Q : QPoly b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Q.dilate t - QPoly.mk (Q 0) 0 0 0 0 0‖ ≤ t * ‖Q‖ := by
  have h₁ i : t*‖Q i‖ ≤ t * ‖Q‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm Q i) ht.1
  have h₂ i : t^2*‖Q i‖ ≤ t * ‖Q‖ := (mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]) (norm_nonneg _)).trans (h₁ i)
  have h₀ : 0 ≤ t*‖Q‖ := mul_nonneg ht.1 (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg h₀).mpr; intro i
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [QPoly.dilate,QPoly.mk,norm_smul,Real.norm_of_nonneg ht.1,h₁,h₂,h₀]

/-- Uniform `O(1/R)` in the actual coefficient space. No assumption on offsets or on local norming slots. -/
theorem slow_lab_bound (P : Poly C) : ∃ D : ℝ, ∀ {N : ℕ}, 0 < N → ∀ q ∈ unitWindow.region,
    ‖GaugePoly.shift C (((root N q).1:ℝ),((root N q).2:ℝ)) (labPoly P (1/N)) - target P (corner N q)‖ ≤ (1/N) * D := by
  let f : C(Tag,QPoly b) := ⟨fun a => P.val.translate (point a),by
    apply continuous_pi; intro i; rcases six i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact QPoly.continuous_eval.comp (continuous_const.prodMk continuous_point)
    all_goals dsimp [QPoly.translate,QPoly.mk]; fun_prop⟩
  refine ⟨‖f‖,fun {N} hN q hq => ?_⟩
  let t := 1/(N:ℝ); let g : Plane := ((root N q).1,(root N q).2)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by dsimp [t]; positivity,by simpa [t] using (one_div_le_one_div_of_le zero_lt_one hn)⟩
  have eq : t • g = corner N q := by ext <;> dsimp [t,g,corner,location] <;> ring
  change ‖(P.val.dilate t).translate g - QPoly.mk (P.val.eval (corner N q)) 0 0 0 0 0‖ ≤ _
  rw [translate_dilate,eq]
  have h := dilate_sub_bound (P.val.translate (corner N q)) ht
  apply h.trans (mul_le_mul_of_nonneg_left _ ht.1)
  have hh := f.norm_coe_le_norm (tag (corner N q)); simpa only [f,ContinuousMap.coe_mk,point_tag (corner_mem hN hq)] using hh

end
end E101.Model.Refit
