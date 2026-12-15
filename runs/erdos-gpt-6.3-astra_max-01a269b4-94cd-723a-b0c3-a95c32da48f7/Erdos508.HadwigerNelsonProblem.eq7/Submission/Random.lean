import Submission.Cloud

/-! # From countable observations to jointly measurable random colorings

The finite-cloud frequency vectors converge almost surely at each fixed site.
Moreover at the endpoints of each fixed unit edge they almost surely have
disjoint positive coordinates. No joint exceptional set for all edges is used.
-/

namespace Erdos508.Average
open Filter Topology MeasureTheory Finset Observation
open scoped BigOperators
noncomputable section

namespace Cloud
variable {ρ : ℕ → ℝ} (C : Cloud ρ)

def value (x : ℂ) (ω : SampleSpace) (k : Label) := limsup (fun n => freq (C.q n x) ω k) atTop

lemma meas_value (k : Label) : Measurable (fun p : SampleSpace × ℂ => C.value p.2 p.1 k) := by
  apply Measurable.limsup
  intro n
  have ev : Measurable fun p : SampleSpace × Index => p.1 p.2 :=
    measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
  simp only [freq,Fintype.expect_eq_sum_div_card]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun (ev.comp (measurable_fst.prodMk
    ((C.meas n i).comp measurable_snd))) measurable_const

def choose (f : Label → Bool) :=
  if h : ∃ k, f k = true then h.choose else (0:Label)

def color (p : SampleSpace × ℂ) := choose fun k => if 0 < C.value p.2 p.1 k then true else false

lemma measurable_color : Measurable C.color := by
  let g (p : SampleSpace × ℂ) (k) := if 0 < C.value p.2 p.1 k then true else false
  have h : Measurable g := measurable_pi_iff.mpr fun k =>
    Measurable.ite (measurableSet_lt measurable_const (C.meas_value k)) measurable_const measurable_const
  exact (measurable_of_countable choose).comp h

lemma color_pos {ω : SampleSpace} {x : ℂ} (h : ∑ k, C.value x ω k = 1) :
    0 < C.value x ω (C.color (ω,x)) := by
  have e : 0 < ∑ k, C.value x ω k := by rw [h]; norm_num
  have pos : ∃ k, 0 < C.value x ω k := by
    by_contra! nh
    exact e.not_ge (sum_nonpos fun k _ => nh k)
  obtain ⟨k,hk⟩ := pos
  let f := fun i => if 0 < C.value x ω i then true else false
  have a : ∃ i, f i = true := ⟨k,if_pos hk⟩
  have b : f (choose f) = true := by rw [choose,dif_pos a]; exact a.choose_spec
  simpa [color,f] using b

end Cloud

namespace Bounds
variable {c : ℂ → ℝ} (hc : Radial c) (B : Bounds c) (C : Cloud B.ρ) (A : Observation c C.b)
include hc

lemma int_sq (x : ℂ) (k : Label) (n : ℕ) :
    (∫ ω, (freq (C.q n x) ω k - freq (C.q (n+1) x) ω k)^2 ∂A.μ) ≤ 6 * err n ^ 2 := by
  have a := B.self_le hc C n x
  have b := B.self_le hc C (n+1) x
  have e := B.step_ge C n x
  apply le_trans _ (show (∫ ω, deviation (C.q n x) (C.q (n+1) x) ω ∂A.μ) ≤ _ from ?_)
  · refine integral_mono (A.int (((cont _ k).sub (cont _ k)).pow 2)) (A.int (cont_dev _ _)) ?_
    exact fun ω => single_le_sum
      (f := fun j => (freq (C.q n x) ω j - freq (C.q (n+1) x) ω j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  rw [A.int_dev]
  rw [show err (n+1) = err n * (1/2) by unfold err;rw [pow_succ]] at b
  nlinarith [sq_nonneg (err n)]

lemma at_point (x : ℂ) : ∀ᵐ ω ∂A.μ, (∑ k, C.value x ω k = 1) ∧
    ∀ k, 0 ≤ C.value x ω k ∧ Tendsto (fun n => freq (C.q n x) ω k) atTop (𝓝 (C.value x ω k)) := by
  have a : ∀ᵐ ω ∂A.μ, ∀ k, ∃ y, Tendsto (fun n => freq (C.q n x) ω k) atTop (𝓝 y) := by
    refine ae_all_iff.mpr fun k => ?_
    apply ae_converge (fun n => (cont _ k).measurable) (fun n => A.int (cont _ k)) _
      (B.int_sq hc C A x k)
    exact fun n => A.int (((cont _ k).sub (cont _ k)).pow 2)
  filter_upwards [a] with ω hω
  have t (k) : Tendsto (fun n => freq (C.q n x) ω k) atTop (𝓝 (C.value x ω k)) := by
    obtain ⟨y,hy⟩ := hω k
    unfold Cloud.value
    rw [hy.limsup_eq]
    exact hy
  refine ⟨?_,fun k => ⟨ge_of_tendsto (t k) (Eventually.of_forall fun n => freq_nonneg ..),t k⟩⟩
  exact tendsto_nhds_unique (tendsto_finsetSum univ (fun k _ => t k)) (by simp_rw [mass];exact tendsto_const_nhds)

lemma proper {x y : ℂ} (d : dist x y = 1) :
    ∀ᵐ ω ∂A.μ, C.color (ω,x) ≠ C.color (ω,y) := by
  have t : ∀ᵐ ω ∂A.μ, Tendsto (fun n => joint (C.q n x) (C.q n y) ω) atTop (𝓝 0) := by
    have p (n) (ω) : 0 ≤ joint (C.q n x) (C.q n y) ω :=
      sum_nonneg fun k _ => mul_nonneg (freq_nonneg (C.q n x) ω k) (freq_nonneg (C.q n y) ω k)
    apply ae_zero (F := fun n => joint (C.q n x) (C.q n y)) p
      (fun n => (cont_joint (C.q n x) (C.q n y)).measurable)
      (fun n => A.int (cont_joint (C.q n x) (C.q n y)))
    exact fun n => (A.int_joint _ _).le.trans (B.unit_le C n d)
  filter_upwards [t,B.at_point hc C A x,B.at_point hc C A y] with ω ht hx hy
  have u := tendsto_finsetSum univ (fun k _ => ((hx.2 k).2).mul (hy.2 k).2)
  have e : ∑ k, C.value x ω k * C.value y ω k = 0 := tendsto_nhds_unique u ht
  have z := C.color_pos hx.1
  intro r
  rw [r] at z
  have lt := mul_pos z (C.color_pos hy.1)
  exact lt.not_ge (le_of_le_of_eq (single_le_sum (fun k _ => mul_nonneg (hx.2 k).1 (hy.2 k).1)
    (mem_univ _)) e)

end Bounds

/-- A Borel random coloring with zero probability of agreement on each unit edge. -/
theorem random_coloring (f : ℂ → Label) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) :
    ∃ (μ : Measure SampleSpace) (_ : IsProbabilityMeasure μ) (g : SampleSpace × ℂ → Label),
      Measurable g ∧ ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, g (ω,x) ≠ g (ω,y) := by
  obtain ⟨A⟩ := isoMean_exists
  obtain ⟨B⟩ := fine A f hf
  obtain ⟨C⟩ := has_cloud B.ρ B.pos
  obtain ⟨μ,prob,e⟩ := A.process f C.b
  exact ⟨μ,prob,C.color,C.measurable_color,fun _ _ => B.proper (A.radial f) C ⟨μ,prob,e⟩⟩

/-- A Borel coloring proper almost everywhere with respect to any prescribed
σ-finite family of unit edges. -/
theorem borel_coloring {D : Type} [MeasurableSpace D] (ν : Measure D) [SFinite ν]
    (X Y : D → ℂ) (mx : Measurable X) (my : Measurable Y) (d : ∀ z, dist (X z) (Y z) = 1)
    (f : ℂ → Label) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) :
    ∃ g : ℂ → Label, Measurable g ∧ ∀ᵐ z ∂ν, g (X z) ≠ g (Y z) := by
  obtain ⟨μ,prob,g,m,e⟩ := random_coloring f hf
  have h : MeasurableSet {x : D × SampleSpace | g (x.2,X x.1) ≠ g (x.2,Y x.1)} :=
    (measurableSet_eq_fun (m.comp (measurable_snd.prodMk (mx.comp measurable_fst)))
      (m.comp (measurable_snd.prodMk (my.comp measurable_fst)))).compl
  have u : ∀ᵐ ω ∂μ, ∀ᵐ z ∂ν, g (ω,X z) ≠ g (ω,Y z) :=
    (Measure.ae_ae_comm h).mp (ae_of_all _ (fun z => e _ _ (d z)))
  obtain ⟨ω,hω⟩ := u.exists
  exact ⟨_,m.comp (measurable_prodMk_left (x := ω)),hω⟩

end
end Erdos508.Average
