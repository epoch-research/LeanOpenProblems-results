import Submission.HN.HNArcSumAC
import Submission.HN.HNTranslationIntegral

/-!
# Rigidity of measurable proper three-colorings near a unit triangle

No differentiability or geometric regularity of the color classes is needed.
Use one common probability law on two small rotation angles. Two applications of
`0/1`-valued rainbow equalities express a hue indicator, pointwise in a neighborhood,
as a linear combination of continuous translated integrals.
-/
noncomputable section

open MeasureTheory Set Filter HNArcSumAC
open scoped Topology

namespace HNOpenTriangle

def ProperOn (E : Set ℂ) (c : ℂ → Fin 3) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → ‖y - x‖ = 1 → c x ≠ c y

def hue (c : ℂ → Fin 3) (i : Fin 3) (x : ℂ) : ℝ :=
  if c x = i then 1 else 0

private theorem hue_sum (i a b d : Fin 3) (h₁ : a ≠ b) (h₂ : a ≠ d) (h₃ : b ≠ d) :
    ((if a = i then 1 else 0) : ℝ) + (if b = i then 1 else 0) + (if d = i then 1 else 0) = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> (first | contradiction | (fin_cases i <;> norm_num))

@[simp] private theorem ang_zero : ang 0 = 1 := by simp [ang]
@[simp] private theorem norm_ang (t : ℝ) : ‖ang t‖ = 1 := by simp [ang, Complex.norm_exp]
@[fun_prop] private theorem continuous_ang : Continuous ang := by unfold ang; fun_prop
@[fun_prop] private theorem continuous_ans (a b : ℂ) : Continuous (ans a b) := by unfold ans; fun_prop

private theorem sum_rotation {E : Set ℂ} {c : ℂ → Fin 3} (hp : ProperOn E c) (i : Fin 3)
    {x a b : ℂ} (s : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a-b‖ = 1)
    (hx : x ∈ E) (hxa : x + ang s * a ∈ E) (hxb : x + ang s * b ∈ E) :
    hue c i x + hue c i (x + ang s * a) + hue c i (x + ang s * b) = 1 := by
  apply hue_sum
  · apply hp hx hxa
    simp [ha]
  · apply hp hx hxb
    simp [hb]
  · apply hp hxa hxb
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_ang, one_mul, norm_sub_rev, hab]

private def Good (E : Set ℂ) (a b x : ℂ) (p : ℝ × ℝ) : Prop :=
  x ∈ E ∧ x + ang p.1 * a ∈ E ∧ x + ang p.1 * b ∈ E ∧
  x + ans a (-a) p ∈ E ∧ x + ans a (b-a) p ∈ E ∧
  x + ans b (-b) p ∈ E ∧ x + ans b (a-b) p ∈ E

private theorem good_nhds {E : Set ℂ} (hE : IsOpen E) {x a b : ℂ}
    (hx : x ∈ E) (ha : x + a ∈ E) (hb : x + b ∈ E) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (0 : ℝ × ℝ), ∀ x' ∈ U, ∀ p ∈ V, Good E a b x' p := by
  let q : ℂ × (ℝ × ℝ) := (x, 0)
  have ent (f : ℂ × (ℝ × ℝ) → ℂ) (hf : Continuous f) (hm : f q ∈ E) :
      ∀ᶠ s in 𝓝 q, f s ∈ E := hf.continuousAt (hE.mem_nhds hm)
  have h : {s : ℂ × (ℝ × ℝ) | Good E a b s.1 s.2} ∈ 𝓝 q := by
    filter_upwards [ent Prod.fst continuous_fst hx,
      ent (fun s ↦ s.1 + ang s.2.1 * a) (by fun_prop) (by simpa [q] using ha),
      ent (fun s ↦ s.1 + ang s.2.1 * b) (by fun_prop) (by simpa [q] using hb),
      ent (fun s ↦ s.1 + ans a (-a) s.2) (by fun_prop) (by simpa [q, ans] using hx),
      ent (fun s ↦ s.1 + ans a (b-a) s.2) (by fun_prop) (by simpa [q, ans] using hb),
      ent (fun s ↦ s.1 + ans b (-b) s.2) (by fun_prop) (by simpa [q, ans] using hx),
      ent (fun s ↦ s.1 + ans b (a-b) s.2) (by fun_prop) (by simpa [q, ans] using ha)] with s h1 h2 h3 h4 h5 h6 h7 using ⟨h1,h2,h3,h4,h5,h6,h7⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp h
  exact ⟨U, hU, V, hV, fun x' hx' p hp ↦ @hUV (x',p) ⟨hx',hp⟩⟩

private theorem local_sum {E : Set ℂ} {c : ℂ → Fin 3} (hp : ProperOn E c) {x a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a-b‖ = 1) {p : ℝ × ℝ}
    (h : Good E a b x p) (i : Fin 3) :
    hue c i x = hue c i (x + ans a (-a) p) + hue c i (x + ans a (b-a) p) +
      hue c i (x + ans b (-b) p) + hue c i (x + ans b (a-b) p) - 1 := by
  obtain ⟨hx, h1, h2, h3, h4, h5, h6⟩ := h
  have hroot := sum_rotation hp i p.1 ha hb hab hx h1 h2
  have hleft := sum_rotation hp i (a := -a) (b := b-a) p.2
    (by simpa using ha) (by simpa only [norm_sub_rev b a] using hab) (by convert hb using 1; abel_nf; simp)
    h1 (by simpa only [add_assoc, ans] using h3) (by simpa only [add_assoc, ans] using h4)
  have hright := sum_rotation hp i (a := -b) (b := a-b) p.2
    (by simpa using hb) hab (by convert ha using 1; abel_nf; simp)
    h2 (by simpa only [add_assoc, ans] using h5) (by simpa only [add_assoc, ans] using h6)
  simp only [add_assoc, ans] at hleft hright ⊢
  linarith

/-- Pointwise local constancy at the first vertex of *any* unit triangle in an open
properly 3-colored region. Each hue only has to be measurable up to null sets. -/
theorem eventually_eq_at_unit_triangle {E : Set ℂ} (hE : IsOpen E) {c : ℂ → Fin 3}
    (hc : ∀ i, AEMeasurable (hue c i) volume) (hp : ProperOn E c) {x a b : ℂ}
    (hx : x ∈ E) (hxa : x + a ∈ E) (hxb : x + b ∈ E)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a-b‖ = 1) : ∀ᶠ z in 𝓝 x, c z = c x := by
  obtain ⟨U, hU, V, hV, hUV⟩ := good_nhds hE hx hxa hxb
  obtain ⟨r, _, _, hμprob, _, hμV, A, B, C, D⟩ := exists_common_probability ha hb hab hV
  let μ := angleLaw r
  have : IsProbabilityMeasure μ := hμprob
  let f := hue c (c x)
  have hf : AEMeasurable f volume := hc _
  have hB (z : ℂ) : |f z| ≤ 1 := by simp [f, hue]; split <;> norm_num
  let I (a b z : ℂ) : ℝ := ∫ p, f (z + ans a b p) ∂μ
  have cI {a b : ℂ} (ac : μ.map (ans a b) ≪ volume) : Continuous (I a b) :=
    continuous_integral_add_comp_of_map_ac (continuous_ans _ _).aemeasurable ac hf hB
  have intI {a b : ℂ} (ac : μ.map (ans a b) ≪ volume) (z : ℂ) :
      Integrable (fun p ↦ f (z + ans a b p)) μ :=
    integrable_add_comp_of_map_ac (continuous_ans _ _).aemeasurable ac hf hB z
  let G := fun z ↦ I a (-a) z + I a (b-a) z + I b (-b) z + I b (a-b) z - 1
  have cont : Continuous G := ((((cI A).add (cI C)).add (cI B)).add (cI D)).sub continuous_const
  have agree : f =ᶠ[𝓝 x] G := by
    filter_upwards [hU] with z hz
    have eq : (fun _ : ℝ × ℝ ↦ f z) =ᵐ[μ] fun p ↦ f (z + ans a (-a) p) +
        f (z + ans a (b-a) p) + f (z + ans b (-b) p) + f (z + ans b (a-b) p) - 1 := by
      filter_upwards [hμV] with p hpV using local_sum hp ha hb hab (hUV z hz p hpV) _
    have he := integral_congr_ae eq
    rw [integral_sub (((((intI A z).fun_add (intI C z)).fun_add (intI B z)).fun_add (intI D z)))
        (integrable_const (1:ℝ)),
      integral_add (((intI A z).fun_add (intI C z)).fun_add (intI B z)) (intI D z),
      integral_add ((intI A z).fun_add (intI C z)) (intI B z), integral_add (intI A z) (intI C z)] at he
    simpa [G, I, Measure.real] using he
  have hcf : ContinuousAt f x := cont.continuousAt.congr_of_eventuallyEq agree
  have pos : (0:ℝ) < f x := by simp [f, hue]
  filter_upwards [hcf.eventually (Ioi_mem_nhds pos)] with z hz
  by_contra ne
  simp [f, hue, ne] at hz

/-- The open triangle locus of the domain is covered by open hue regions. The input
and output definitions are spelled out to match both HNRibbon.TriLocus and
HN15.hueOpen without importing either of those geometric libraries. -/
theorem triLocus_cover {E : Set ℂ} (hE : IsOpen E) {c : ℂ → Fin 3}
    (hc : AEMeasurable c volume)
    (hp : ∀ ⦃x y : ℂ⦄, x ∈ E → y ∈ E → dist x y = 1 → c x ≠ c y) :
    {x | x ∈ E ∧ ∃ y ∈ E, ∃ w ∈ E, ‖y-x‖ = 1 ∧ ‖w-x‖ = 1 ∧ ‖w-y‖ = 1} ⊆
      ⋃ (i : Fin 3), {x | ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
        ∀ᵐ z ∂(volume : Measure ℂ), z ∈ U → z ∈ E ∧ c z = i} := by
  rintro x ⟨hx,y,hy,w,hw,hxy,hxw,hyw⟩
  have hmeas (i : Fin 3) : AEMeasurable (hue c i) volume :=
    (measurable_of_finite (fun j : Fin 3 ↦ (if j = i then 1 else 0 : ℝ))).comp_aemeasurable hc
  have hp' : ProperOn E c := by
    intro u hu v hv hd
    exact hp hu hv ((dist_eq_norm' u v).trans hd)
  have heq := eventually_eq_at_unit_triangle hE hmeas hp' (a := y-x) (b := w-x) hx
    (by simpa using hy) (by simpa using hw) hxy hxw
    (by simpa only [sub_sub_sub_cancel_right, norm_sub_rev y] using hyw)
  obtain ⟨U,hUsub,hU,hxU⟩ := mem_nhds_iff.mp (inter_mem (hE.mem_nhds hx) heq)
  exact mem_iUnion.mpr ⟨c x,U,hU,hxU,ae_of_all _ (fun _ hz ↦ hUsub hz)⟩

end HNOpenTriangle
