import Submission.Lifts1
/-! # Near-center equations for measurable ternary circle marks -/
namespace HN.AngleShell1
open Set Filter MeasureTheory Real Complex Metric
open scoped Topology NNReal ENNReal

/-- Quantified nonsingularity for angle branches just on the interval in use. -/
theorem measure_preimage_on {J : Set ℝ} {f : ℝ → ℝ}
    (ha : ∀ x ∈ J, ∀ y ∈ J, |x-y| ≤ 2 * |f x - f y|) (S : Set ℝ) :
    volume (J ∩ f ⁻¹' S) ≤ 2 * volume S := by
  let h : J → ℝ := fun x => f x.val
  have hA : AntilipschitzWith (2 : ℝ≥0) h := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa [Subtype.dist_eq,Real.dist_eq,h] using ha x x.2 y y.2
  have hI := Isometry.hausdorffMeasure_image (isometry_subtype_coe (s:=J)) (d:=1) (Or.inl (by norm_num)) (h ⁻¹' S)
  have hset : ((↑) : J → ℝ) '' (h ⁻¹' S) = J ∩ f ⁻¹' S := by ext x; simp [h, and_comm]
  rw [hausdorffMeasure_real,hset] at hI
  rw [hI, ← hausdorffMeasure_real]
  simpa using hA.hausdorffMeasure_preimage_le (show (0:ℝ)≤1 by norm_num) S

theorem ae_comp_on {J : Set ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ J, ∀ y ∈ J, |x-y|≤2*|f x-f y|) {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, x ∈ J → P (f x) := by
  rw [ae_iff] at hp ⊢
  have z := measure_preimage_on h {x | ¬ P x}; rw [hp,mul_zero,nonpos_iff_eq_zero] at z
  refine measure_mono_null ?_ z
  intro x hx; simp at hx; exact hx

/-- Arc-wise regular sign compatibility under unit separation. -/
def EdgeNeg (Good : ℂ → Prop) (g : ℂ → ℝ) :=
  ∀ x y, Good x → Good y → ‖x-y‖=1 → g x = -g y

/-- Almost all angular traces are in the effective palette at a specified center. -/
def GoodAt (Good : ℂ → Prop) (p : ℂ) := ∀ᵐ s : ℝ ∂volume, Good (p+e s)

theorem cross_AE {Good : ℂ → Prop} {g : ℂ → ℝ} (hn : EdgeNeg Good g)
    (p : ℂ) (s₀ : ℝ) (hp : GoodAt Good p) :
    ∃ ε>0, ∃ δ>0, δ≤1 ∧ ∀ t : ℂ, ‖t‖<δ → GoodAt Good (p+t) →
      (∀ s∈ball s₀ ε, ∀ r∈ball s₀ ε, |s-r|≤2*|V t s-V t r| ∧ |V t s-V t r|≤2*|s-r|) ∧
      ∀ᵐ s : ℝ ∂volume, s ∈ ball s₀ ε → g (p+e s)=g (p+e (V t s)) := by
  obtain ⟨ε,he,δ,hd,h1,H⟩ := local_branch_box s₀
  refine ⟨ε,he,δ,hd,h1,?_⟩
  intro t ht hq
  obtain ⟨hs,hv,hw⟩ := H t ht
  refine ⟨hv,?_⟩
  have ha := ae_comp_on (fun x hx y hy => (hv x hx y hy).1) hp
  have hw' : ∀ x∈ball s₀ ε, ∀ y∈ball s₀ ε, |x-y|≤2*|(W t x + π) - (W t y + π)| := by
    simpa only [add_sub_add_right_eq_sub] using (fun x hx y hy => (hw x hx y hy).1)
  have hb := ae_comp_on hw' hq
  filter_upwards [hp,ha,hb] with s hp' ha' hb' hs'
  have hwneg : e (W t s + π) = -e (W t s) := by rw [e_add,e_pi,mul_neg_one]
  specialize ha' hs'; specialize hb' hs'; rw [hwneg] at hb'
  have hsq : t = e s + e (V t s) + e (W t s) := (hs s hs').symm
  let x := p+t+ - e (W t s)
  have hxa : ‖p + e s - x‖=1 := by
    rw [show p + e s - x = -e (V t s) by dsimp [x]; linear_combination -hsq]; simp
  have hxb : ‖p+e (V t s)-x‖=1 := by
    rw [show p+e (V t s)-x = -e s by dsimp [x]; linear_combination -hsq]; simp
  exact (hn _ _ hp' hb' hxa).trans (hn _ _ ha' hb' hxb).symm

lemma omega_chord (p : ℂ) (s : ℝ) : ‖p+e s - (p+e (s+π/3))‖=1 := by
  have hω : ‖1-e (π/3)‖=1 := by
    have hh := Complex.sq_norm (1-e (π/3))
    rw [normSq_sub, ← Complex.sq_norm (e _), e_norm, normSq_one] at hh
    simp only [one_mul, conj_re] at hh
    have hre : (e (π/3)).re=1/2 := by simp [e,Complex.exp_re,Real.cos_pi_div_three]
    nlinarith [norm_nonneg (1-e (π/3))]
  rw [e_add,show p+e s -(p+e s*e (π/3))=e s*(1-e (π/3)) by ring,norm_mul,e_norm,hω,one_mul]

theorem shell_anti {Good : ℂ → Prop} {g : ℂ → ℝ} (hn : EdgeNeg Good g)
    {p : ℂ} (hp : GoodAt Good p) : ∀ᵐ s : ℝ ∂volume, g (p+e s) = -g (p+e (s+π/3)) := by
  filter_upwards [hp,(quasiMeasurePreserving_add_right volume (π/3)).ae hp] with s h1 h2
  exact hn _ _ h1 h2 (omega_chord p s)

theorem shell_period {Good : ℂ → Prop} {g : ℂ → ℝ} (hn : EdgeNeg Good g)
    {p : ℂ} (hp : GoodAt Good p) : ∀ᵐ s : ℝ ∂volume, g (p+e s)=g (p+e (s+2*π/3)) := by
  have h := shell_anti hn hp
  filter_upwards [h,(quasiMeasurePreserving_add_right volume (π/3)).ae h] with s h1 h2
  change g (p+e (s+π/3))= -g (p+e ((s+π/3)+π/3)) at h2
  rw [show (s+π/3)+π/3=s+2*π/3 by ring] at h2
  linarith

end HN.AngleShell1
