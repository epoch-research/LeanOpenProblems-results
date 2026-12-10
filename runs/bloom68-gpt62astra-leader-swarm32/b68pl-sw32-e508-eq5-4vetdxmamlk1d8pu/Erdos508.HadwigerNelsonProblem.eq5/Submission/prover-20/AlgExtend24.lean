import Mathlib

noncomputable section
namespace HN
namespace AE24
open Set Filter Topology
open scoped InnerProductSpace

abbrev Algs := ↥(algebraicClosure ℚ ℂ)
local notation "K" => algebraicClosure ℚ ℂ

lemma dense_alg : Dense (algebraicClosure ℚ ℂ : Set ℂ) := by
  let f : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have hd : DenseRange (f ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  apply Dense.mono _ hd
  rintro z ⟨⟨p,q⟩,rfl⟩
  have hI : Complex.I ∈ K := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (n:=2) (by norm_num)
    simpa using (show IsIntegral ℚ (1:ℂ) from isIntegral_one).neg
  simp only [Function.comp_apply, Prod.map_apply, f, Complex.equivRealProdCLM_symm_apply,
    Complex.ofReal_ratCast]
  change (p:ℂ) + (q:ℂ)*Complex.I ∈ K
  simpa only [eq_ratCast] using (K).add_mem ((K).algebraMap_mem p) ((K).mul_mem ((K).algebraMap_mem q) hI)

/-- Algebraic unit vectors form a dense subset of the Archimedean unit circle. -/
lemma dense_alg_unit (habs : ∀ a:Algs, (‖(a:ℂ)‖:ℂ) ∈ K) :
    ∀ z:ℂ, ‖z‖=1 → z ∈ closure (Set.range (fun d : {a : Algs // ‖a‖ = 1} ↦ (d.val:ℂ))) := by
  intro z hz
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  have hcont : ContinuousAt (fun a : ℂ ↦ a / (‖a‖:ℂ)) z := by fun_prop (disch := simp [hz])
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨w,hw,hwδ⟩ := Metric.mem_closure_iff.mp (dense_alg z) _ (lt_min hδ (by norm_num : 0 < (1/2:ℝ)))
  have hw0 : w ≠ 0 := by
    intro hw0
    rw [hw0, dist_zero_right, hz] at hwδ
    linarith [(lt_min_iff.mp hwδ).2]
  have hv : ‖w / (‖w‖:ℂ)‖ = 1 := by simp [hw0]
  let v : Algs := ⟨_,(K).div_mem hw (habs ⟨w,hw⟩)⟩
  refine ⟨v, ⟨⟨v,hv⟩,rfl⟩, ?_⟩
  have hd := h (x:=w) ((dist_comm w z).symm ▸ (lt_min_iff.mp hwδ).1)
  simpa only [v, hz, Complex.ofReal_one, div_one, dist_comm] using hd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The continuous orbit of one vector under a possibly discontinuous translation action
extends to every Euclidean translation. -/
theorem extend_orbit {B : Type*} [NormedAddCommGroup B]
    (T : B → E ≃ₗᵢ[ℝ] E) (hadd : ∀ x y v, T (x+y) v = T x (T y v)) (g : E)
    (h : ContinuousAt (fun z ↦ T z g) 0) : UniformContinuous (fun z ↦ T z g) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,fun x y hxy ↦ ?_⟩
  have h₁ : dist (x-y) 0 < δ := by simpa [dist_eq_norm] using hxy
  have he := (T y).isometry.dist_eq (T (x-y) g) (T 0 g)
  rw [← hadd, ← hadd, add_sub_cancel, add_zero] at he
  exact he.trans_lt (h h₁)

variable [CompleteSpace E]

/-- Extend a finite positive partition of unity in a Hilbert space over algebraic
translations, preserving its zero inner products along algebraic unit shifts at every
archimedean basepoint. Applied with `E = Lp ℝ 2 μ` for the invariant coloring law. -/
theorem extend_parts [Preorder E] [OrderClosedTopology E] {k : ℕ}
    (T : Algs → E ≃ₗᵢ[ℝ] E) (hadd : ∀ x y v, T (x+y) v = T x (T y v))
    (g : Fin k → E) (e : E) (hc : ∀ i, ContinuousAt (fun x ↦ T x (g i)) 0)
    (hn : ∀ i x, 0 ≤ T x (g i)) (hs : ∀ x, ∑ i, T x (g i) = e)
    (he : ∀ u : Algs, ‖u‖ = 1 → ∀ i, inner ℝ (g i) (T u (g i)) = 0) :
    ∃ f : Fin k → ℂ → E, (∀ i, Continuous (f i)) ∧ (∀ i z, 0 ≤ f i z) ∧
      (∀ z, ∑ i, f i z = e) ∧
      (∀ (d : {v : Algs // ‖v‖ = 1}) (z : ℂ) i, inner ℝ (f i z) (f i (z+d.val)) = 0) := by
  let F (i : Fin k) : ℂ → E := dense_alg.extend (fun x : Algs ↦ T x (g i))
  have hU i := extend_orbit T hadd (g i) (hc i)
  have hcF (i:Fin k) : Continuous (F i) := (dense_alg.uniformContinuous_extend (hU i)).continuous
  have hF (i : Fin k) (x : Algs) : F i ↑x = T x (g i) := dense_alg.extend_of_ind (hU i) x
  refine ⟨F, hcF, ?_, ?_, ?_⟩
  · intro i z
    apply dense_alg.denseRange_val.induction_on (p := fun y : ℂ ↦ 0 ≤ F i y) z
      (isClosed_le continuous_const (hcF i))
    intro x
    simpa only [hF] using hn i x
  · intro z
    apply dense_alg.denseRange_val.induction_on (p := fun y : ℂ ↦ ∑ i, F i y = e) z
      (isClosed_eq (continuous_finsetSum _ (fun i _ ↦ hcF i)) continuous_const)
    intro x
    simpa only [hF] using hs x
  · intro d z i
    apply dense_alg.denseRange_val.induction_on
      (p := fun y:ℂ ↦ inner ℝ (F i y) (F i (y+d.val)) = 0) z
      (isClosed_eq ((hcF i).inner ((hcF i).comp (continuous_id.add continuous_const))) continuous_const)
    intro a
    change inner ℝ (F i ↑a) (F i ↑(a+d.val)) = 0
    rw [hF, hF, hadd, LinearIsometryEquiv.inner_map_map, he d.val d.property]

end AE24
end HN

