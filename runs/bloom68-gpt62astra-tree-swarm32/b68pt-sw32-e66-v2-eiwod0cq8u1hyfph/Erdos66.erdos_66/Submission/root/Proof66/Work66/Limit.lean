import Submission.Proof66.Work66.StageProb
/-! A sufficient stagewise criterion for the required (ordinary, not density-one) limit. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace E66.Layout
variable (L : Layout)

/-- The number of distinct possible good-count functions is subexponential in a stage's
logarithmic size. It is enough to exhibit finite codes and recover the sampled count. -/
def SmallProfiles : Prop := ∀ δ > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈nearIdx j,
  ∃ C : ℕ, ∃ code : L.targets j → Fin C, (C:ℝ) ≤ Real.exp (δ*L.t j) ∧
    ∀ n n' : L.targets j, code n=code n' → ∀ ω:L.Sample, L.goodObs ω i j n = L.goodObs ω i j n'

/-- An eventwise, uncompressed upper bound suited to bad or small-summand terms. -/
theorem raw_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : ℕ → Finset ℕ) (hc : ∀ j,(I j).card≤j+6) (E : ℕ → ℕ → ℕ → Set Ω)
    (ht : ∀ᶠ j in atTop, ((L.targets j).card:ℝ) ≤ Real.exp (2*L.t j))
    (hP : ∀ᶠ j in atTop, ∀ i∈I j,∀ n∈L.targets j,μ.real (E i j n) ≤ Real.exp (-4*L.t j)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈I j, ω ∉ E i j n := by
  classical
  apply L.ae_stage_pass μ I hc E (d:=4) (by norm_num)
  filter_upwards [ht,hP] with j hj hJ i hi
  norm_num
  exact ⟨(Nat.cast_le.mpr card_image_le).trans hj,by simpa only [neg_mul] using hJ i hi⟩

/-- Countably many inverse accuracies suffice for the near and far deterministic sums. -/
private theorem ae_all_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Ω → ℝ → Prop)
    (hm : ∀ ω x y, x ≤ y → P ω x → P ω y)
    (h : ∀ x > 0, ∀ᵐ ω ∂μ, P ω x) : ∀ᵐ ω ∂μ, ∀ x > 0, P ω x := by
  have hc : ∀ m : ℕ, ∀ᵐ ω ∂μ, P ω ((m:ℝ)+1)⁻¹ := fun m => h _ (by positivity)
  filter_upwards [ae_all_iff.2 hc] with ω hw x hx
  obtain ⟨m,hm'⟩ := exists_nat_one_div_lt hx
  exact hm ω _ x (by simpa [one_div] using hm'.le) (hw m)

theorem ae_near_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Ω → ℕ → ℕ → ℕ → ℝ)
    (h : ∀ ε > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀n∈L.targets j,∀i∈nearIdx j,|F ω i j n|≤ε*L.t j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => L.nearby (F ω) n / Real.log n) atTop (𝓝 0) := by
  apply (ae_all_pos _ ?_ h).mono
  · intro ω hw; exact L.tendsto_nearby_zero hw
  · intro ω x y hxy he
    filter_upwards [he] with j hj n hn i hi
    exact (hj _ hn _ hi).trans (mul_le_mul_of_nonneg_right hxy (Real.log_nonneg (by exact_mod_cast L.M_pos j)))

theorem ae_far_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (F : Ω → ℕ → ℕ → ℕ → ℝ)
    (h : ∀ ε > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀n∈L.targets j, ∀i∈L.farIdx j,
      |F ω i j n|≤ε*L.t j / ((j-L.bot j+5:ℕ):ℝ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => L.distant (F ω) n / Real.log n) atTop (𝓝 0) := by
  apply (ae_all_pos _ ?_ h).mono
  · intro ω hw; exact L.tendsto_distant_zero hw
  · intro ω x y hxy he
    filter_upwards [he] with j hj n hn i hi
    exact (hj _ hn _ hi).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxy (Real.log_nonneg (by exact_mod_cast L.M_pos j))) (by positivity))
end E66.Layout

namespace E66.Layout
variable (L : Layout)

/-- Conditions for concentrating the counts of regular and exceptional nearby pairs and
of representations in the intermediate range of smaller summands. The union over tests
for the first condition will be taken *only over distinct profiles*. -/
structure StageEstimates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → L.Sample) (w : ℕ → ℝ) : Prop where
  targets_small : ∀ᶠ j in atTop, ((L.targets j).card:ℝ) ≤ Real.exp (2*L.t j)
  good_mean : ∀ᶠ j in atTop, ∀ i∈nearIdx j, ∀ n∈L.targets j,
    L.goodMass w i j n = ∫ z,L.goodObs (X z) i j n ∂μ
  good_tail : ∀ ε > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈nearIdx j, ∀ n∈L.targets j,
    μ.real {z | ε*L.t j < |L.goodObs (X z) i j n-L.goodMass w i j n|} ≤ Real.exp (-d*L.t j)
  bad_tail : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈nearIdx j, ∀ n∈L.targets j,
    μ.real {z | ε*L.t j < L.badObs (X z) i j n} ≤ Real.exp (-4*L.t j)
  mid_tail : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ i∈L.farIdx j, ∀ n∈L.targets j,
    μ.real {z | ε*L.t j/((j-L.bot j+5:ℕ):ℝ) < L.midObs (X z) i j n} ≤ Real.exp (-4*L.t j)

theorem StageEstimates.good_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → L.Sample} {w : ℕ → ℝ} (h : L.StageEstimates μ X w) (hp : L.SmallProfiles) :
    ∀ᵐ z ∂μ,Tendsto (fun n => L.nearby (fun i j n => L.goodObs (X z) i j n - L.goodMass w i j n) n / Real.log n) atTop (𝓝 0) := by
  classical
  apply L.ae_near_zero
  intro ε hε
  obtain ⟨d,hd,hP⟩ := h.good_tail ε hε
  let E (i j n : ℕ) := {z | ε*L.t j < |L.goodObs (X z) i j n-L.goodMass w i j n|}
  have H := L.ae_stage_pass μ nearIdx (fun j => (card_nearIdx_le j).trans (by omega)) E hd (by
    filter_upwards [hp (d/2) (half_pos hd),h.good_mean,hP] with j hj hmean hprob i hi
    obtain ⟨C,code,hC,hcode⟩ := hj i hi
    refine ⟨le_trans ?_ hC,hprob i hi⟩
    exact_mod_cast (card_image_le_of_code _ (E i j) code (by
      intro n m hnm
      have ho (z:Ω) : L.goodObs (X z) i j n = L.goodObs (X z) i j m := hcode n m hnm (X z)
      have he : L.goodMass w i j n = L.goodMass w i j m := by
        rw [hmean _ hi n n.prop,hmean _ hi m m.prop]; simp_rw [ho]
      ext z; simp only [E,Set.mem_setOf_eq,ho,he])).trans_eq (Fintype.card_fin C))
  filter_upwards [H] with z hz
  filter_upwards [hz] with j hj n hn i hi
  exact le_of_not_gt (hj n hn i hi)

theorem StageEstimates.bad_near {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → L.Sample} {w : ℕ → ℝ} (h : L.StageEstimates μ X w) :
    ∀ᵐ z ∂μ,Tendsto (fun n => L.nearby (L.badObs (X z)) n / Real.log n) atTop (𝓝 0) := by
  apply L.ae_near_zero; intro ε hε
  have H := L.raw_ae μ nearIdx (fun j => (card_nearIdx_le j).trans (by omega)) _ h.targets_small (h.bad_tail ε hε)
  filter_upwards [H] with z hz
  filter_upwards [hz] with j hj n hn i hi
  rw [abs_of_nonneg (Nat.cast_nonneg (L.chosen ..))]; exact le_of_not_gt (hj n hn i hi)

theorem StageEstimates.mid_far {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → L.Sample} {w : ℕ → ℝ} (h : L.StageEstimates μ X w) :
    ∀ᵐ z ∂μ,Tendsto (fun n => L.distant (L.midObs (X z)) n / Real.log n) atTop (𝓝 0) := by
  apply L.ae_far_zero; intro ε hε
  have H := L.raw_ae μ L.farIdx (fun j => (L.card_farIdx_le j).trans (by omega)) _ h.targets_small (h.mid_tail ε hε)
  filter_upwards [H] with z hz
  filter_upwards [hz] with j hj n hn i hi
  rw [abs_of_nonneg (Nat.cast_nonneg (L.chosen ..))]; exact le_of_not_gt (hj n hn i hi)

end E66.Layout

namespace E66.Layout
open AdditiveCombinatorics
variable (L : Layout)
/-- End-to-end assembly. The partition error is deterministic (the tiny older
summands and, inside one stage, the cell pairs on the dividing line). -/
theorem exists_set_of_estimates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → L.Sample) {w : ℕ → ℝ} (hS : L.StageEstimates μ X w) (hp : L.SmallProfiles)
    (hm : Tendsto (fun n => L.nearby (L.goodMass w) n / Real.log n) atTop (𝓝 (1/2:ℝ)))
    (hc : ∀ ω:L.Sample,Tendsto (fun n => ((sumRep (L.realization ω) n:ℝ) -
      2*(L.nearby (L.goodObs ω) n + L.nearby (L.badObs ω) n + L.distant (L.midObs ω) n)) / Real.log n) atTop (𝓝 0)) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n:ℝ) / Real.log n) atTop (𝓝 1) := by
  have hall := (hS.good_centered L hp).and ((hS.bad_near L).and (hS.mid_far L))
  obtain ⟨z,hgood,hbad,hmid⟩ := hall.exists
  refine ⟨L.realization (X z),?_⟩
  have heq (n) : L.nearby (fun i j n => L.goodObs (X z) i j n - L.goodMass w i j n) n =
      L.nearby (L.goodObs (X z)) n - L.nearby (L.goodMass w) n := by simp [nearby,sum_sub_distrib]
  simp_rw [heq] at hgood
  convert (hc (X z)).add (tendsto_const_nhds (x:=(2:ℝ)) |>.mul (((hgood.add hm).add hbad).add hmid)) using 1
  · ext n; ring
  · norm_num
end E66.Layout
