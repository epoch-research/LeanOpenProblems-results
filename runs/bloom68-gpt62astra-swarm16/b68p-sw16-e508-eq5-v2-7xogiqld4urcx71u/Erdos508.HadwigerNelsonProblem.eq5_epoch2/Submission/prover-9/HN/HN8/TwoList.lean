import Submission.HN.HN8.FiniteR16
import Submission.HN.HN8.Match
import Mathlib

/-! The positive-arclength frequency of any three-element forbidden palette is zero.
A non-bipartite finite configuration on two nearby circles can be tested at a single
randomly translated, then rotated pose. The shift is applied to all vertices,
not to the prescribed forbidden-label families. -/
namespace HN8
open Set Filter Function Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ComplexConjugate Real ENNReal
noncomputable section

abbrev phase (a : ℝ) : ℂ := (Circle.exp a : ℂ)

def angleSum (p : ℝ × ℝ) : ℂ := phase p.1 + phase p.2

/-- Plane-null forward image, even for a nonmeasurable pair predicate. -/
theorem ae_plane_of_ae_angle_pair {G : ℂ → ℝ → Prop}
    (hG : ∀ᵐ p : ℝ × ℝ, G (angleSum p) p.1) :
    ∀ᵐ z : ℂ, ∀ a b : ℝ, phase a + phase b = z → G z a := by
  let f : ℂ → ℂ := fun z ↦ angleSum (z.re,z.im)
  let N := {p : ℝ × ℝ | ¬ G (angleSum p) p.1}
  have hN : volume N = 0 := ae_iff.mp hG
  let N' := Complex.measurableEquivRealProd ⁻¹' N
  have hN' : volume N' = 0 := Complex.volume_preserving_equiv_real_prod.preimage_null hN
  have hf : Differentiable ℝ f := by dsimp [f, angleSum, phase]; fun_prop
  have hbad := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hf.differentiableOn hN'
  have hgood : ∀ᵐ z : ℂ, z ∉ f '' N' := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hbad
  filter_upwards [hgood] with z hz
  intro a b hab
  by_contra hfail
  apply hz
  refine ⟨Complex.mk a b, ?_, hab⟩
  change ¬ G (phase a + phase b) a
  simpa only [hab] using hfail

/-- A Borel null majorant permits swapping the order of the two choices.
There is no joint measurability restriction on the family of predicates `P`. -/
theorem ae_translate_rotate_body {ι : Type*} [Countable ι] (w : ι → ℂ)
    {P : ι → ℂ → Prop} (h : ∀ i, ∀ᵐ z, P i z) :
    ∀ᵐ e : ℂ, ∀ᵐ a : ℝ, ∀ i, P i (phase a * (w i + e)) := by
  have H (i : ι) : ∀ᵐ e : ℂ, ∀ᵐ a : ℝ, P i (phase a * (w i + e)) := by
    obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp (h i))
    have hfun : Measurable (fun p : ℝ × ℂ ↦ phase p.1 * (w i + p.2)) := by
      simp only [phase, Circle.coe_exp]; fun_prop
    have hcomm := ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
      (p := fun a e ↦ phase a * (w i + e) ∉ B) (hfun hBm).compl
    have hall : ∀ a : ℝ, ∀ᵐ e : ℂ, phase a * (w i + e) ∉ B := by
      intro a
      have H := ((rotation (Circle.exp a)).measurePreserving.comp
        (measurePreserving_add_left volume (w i))).quasiMeasurePreserving.tendsto_ae
      have hb : ∀ᵐ z : ℂ, z ∉ B := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hB0
      exact H.eventually hb
    filter_upwards [hcomm.mp (.of_forall hall)] with e he
    filter_upwards [he] with a ha using by_contra (fun x ↦ ha (hB x))
  filter_upwards [ae_all_iff.mpr H] with e he using ae_all_iff.mpr he

/-- Radius-angle local lift. Any real arguments may be used for the other summand. -/
def SectionProperty : Prop := ∀ (v : Circle) (w : ℂ),
  ‖w - (v:ℂ)‖ = 1 → (w * conj (v:ℂ)).im ≠ 0 →
  ∃ s : ℂ → Circle, s 0 = v ∧ ContinuousAt s 0 ∧
    ∀ᶠ e in 𝓝 (0:ℂ), ‖w + e - (s e : ℂ)‖ = 1

private theorem real_sections (hs : SectionProperty) {ι : Type*} [Finite ι]
    (w : ι → ℂ) (α : ι → ℝ) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 16)
    (hα : ∀ i, α i ∈ ({0,d} : Set ℝ))
    (hg : ∀ i, ‖w i - phase (α i)‖ = 1 ∧ (w i * conj (phase (α i))).im ≠ 0) :
    ∃ β : ι → ℂ → ℝ, (∀ i, ContinuousAt (β i) 0) ∧ (∀ i, β i 0 = α i) ∧
      ∀ᶠ e in 𝓝 (0:ℂ), ∀ i, ‖w i + e - phase (β i e)‖ = 1 := by
  choose s hv hc hE using fun i ↦ hs (Circle.exp (α i)) (w i) (hg i).1 (hg i).2
  let β (i : ι) (e : ℂ) := ((s i e : Circle):ℂ).arg
  have bounds (i : ι) : -π / 2 < α i ∧ α i < π/2 := by
    rcases hα i with hi|hi
    · rw [hi]; constructor <;> linarith [Real.pi_gt_three]
    · rw [Set.mem_singleton_iff.mp hi]; constructor <;> linarith [Real.pi_gt_three]
  refine ⟨β,?_,?_,?_⟩
  · intro i
    change ContinuousAt (Complex.arg ∘ (fun e ↦ (s i e : ℂ))) 0
    apply ContinuousAt.comp
    · apply Complex.continuousAt_arg
      rw [hv i]
      apply Or.inl
      simpa [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos] using Real.cos_pos_of_mem_Ioo (x := α i) (by simpa [neg_div] using bounds i)
    · exact continuous_subtype_val.continuousAt.comp (hc i)
  · intro i
    simp only [β,hv]
    apply Circle.arg_exp <;> linarith [(bounds i).1,(bounds i).2,Real.pi_pos]
  · filter_upwards [eventually_all.mpr hE] with e he i
    simpa only [phase, β, Circle.exp_arg] using he i

theorem null_fixed_forbidden_palette (hs : SectionProperty) (x : ℂ) (C : ℂ → Fin 5)
    (hC : ∀ z z', ‖z - z'‖ = 1 → C z ≠ C z')
    (T : Finset (Fin 5)) (hT : 3 ≤ T.card) {M : Set ℝ} (hm : NullMeasurableSet M volume)
    (hfin : volume M ≠ ∞)
    (h : ∀ᵐ p : ℝ × ℝ, p.1 ∈ M → C (x + angleSum p) ∉ T) : volume M = 0 := by
  classical
  by_contra hn
  obtain ⟨d,hd,_,hd',hpair⟩ := exists_small_shift_volume_inter_pos hm hfin
    (pos_iff_ne_zero.mpr hn) zero_lt_one
  obtain ⟨W,α,hα,hgeom,hbad⟩ := exists_transverse_angle_finset r16CloseCircleObstruction hd hd'
  obtain ⟨β,hcont,hβ0,hβedge⟩ := real_sections hs ((↑) : W → ℂ) α hd hd' hα hgeom
  have hmatch := eventually_volume_match_pos_of_pair hm hfin hpair α β hα hcont hβ0
  obtain ⟨e,hE,hm',hgood⟩ : ∃ e : ℂ, (∀ i : W, ‖(i:ℂ)+e-phase (β i e)‖ = 1) ∧
      0 < volume {θ : ℝ | θ ∈ M ∧ ∀ i, θ + β i e ∈ M} ∧
      ∀ᵐ θ : ℝ, ∀ i : W, ∀ a b : ℝ, phase a + phase b = phase θ * ((i:ℂ)+e) →
        a ∈ M → C (x + phase θ * ((i:ℂ)+e)) ∉ T := by
    have hall := ae_plane_of_ae_angle_pair (G := fun z a ↦ a ∈ M → C (x+z) ∉ T) h
    have h := ae_translate_rotate_body (w := ((↑) : W → ℂ))
      (P := fun _ z ↦ ∀ a b : ℝ, phase a + phase b = z → a ∈ M → C (x+z) ∉ T) (fun _ ↦ hall)
    obtain ⟨U,hU,h0,hUU⟩ := _root_.mem_nhds_iff.mp (hβedge.and hmatch)
    have posU : 0 < volume U := h0.measure_pos volume ⟨0,hUU⟩
    have ex : ∃ e ∈ U, ∀ᵐ θ : ℝ, ∀ i : W, ∀ a b : ℝ, phase a + phase b = phase θ * ((i:ℂ)+e) →
        a ∈ M → C (x + phase θ * ((i:ℂ)+e)) ∉ T := by
      by_contra fail
      exact posU.ne' (measure_mono_null (fun e he he' ↦ fail ⟨e,he,he'⟩) (ae_iff.mp h))
    obtain ⟨e,he,hp⟩ := ex
    exact ⟨e,(hU he).1,(hU he).2,hp⟩
  have ex : ∃ θ : ℝ, (θ ∈ M ∧ ∀ i, θ + β i e ∈ M) ∧ ∀ i : W, ∀ a b : ℝ,
      phase a + phase b = phase θ * ((i:ℂ)+e) → a ∈ M → C (x + phase θ * ((i:ℂ)+e)) ∉ T := by
    by_contra hno
    apply hm'.ne'
    apply measure_mono_null _ (ae_iff.mp hgood)
    exact fun θ ht hg ↦ hno ⟨θ,ht,hg⟩
  obtain ⟨θ,hθ,hG⟩ := ex
  apply false_of_avoid_three_on_pose hbad hT C hC (x := x) (u := Circle.exp θ) (e := e)
  intro i
  let v : Circle := ⟨(i:ℂ)+e-phase (β i e),mem_sphere_zero_iff_norm.mpr (hE i)⟩
  apply hG i (θ+β i e) (θ+(v:ℂ).arg) _ (hθ.2 i)
  simp only [phase,Circle.exp_add,Circle.coe_mul, Circle.exp_arg]
  change phase θ * phase (β i e) + phase θ * ((i:ℂ) + e - phase (β i e)) = _
  ring

/-- On any finite-volume angular window, product-a.e. angular exclusion implies
that the forbidden list has at most two labels arclength-a.e. The list itself need
only have null-measurable fibers. -/
theorem ae_card_le_two_of_sections (hs : SectionProperty) (x : ℂ) (C : ℂ → Fin 5)
    (hC : ∀ z z', ‖z-z'‖=1 → C z ≠ C z') (L : ℝ → Finset (Fin 5))
    (hL : ∀ T, NullMeasurableSet (L ⁻¹' {T}) volume)
    (h : ∀ᵐ p : ℝ × ℝ, C (x + angleSum p) ∉ L p.1)
    (J : Set ℝ) (hJ : MeasurableSet J) (hfin : volume J ≠ ∞) :
    ∀ᵐ θ ∂volume.restrict J, (L θ).card ≤ 2 := by
  classical
  have haux (T : Finset (Fin 5)) (hT : 3 ≤ T.card) :
      ∀ᵐ θ ∂volume.restrict J, L θ ≠ T := by
    let M := (L ⁻¹' {T}) ∩ J
    have hM : volume M = 0 := null_fixed_forbidden_palette hs x C hC T hT
      ((hL T).inter hJ.nullMeasurableSet)
      (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)) (h.mono fun p hp hv ↦ by
        have hl : L p.1 = T := hv.1
        rwa [← hl])
    apply ae_iff.mpr
    simpa only [M, preimage, mem_singleton_iff, not_not, restrict_apply' hJ] using hM
  have hev : ∀ T : Finset (Fin 5), ∀ᵐ θ ∂volume.restrict J, 3 ≤ T.card → L θ ≠ T := by
    intro T
    by_cases hT : 3 ≤ T.card
    · exact (haux T hT).mono fun _ hu _ ↦ hu
    · exact .of_forall fun _ h' ↦ False.elim (hT h')
  filter_upwards [ae_all_iff.mpr hev] with θ hθ
  by_contra! hh
  exact hθ (L θ) hh rfl

end
end HN8
