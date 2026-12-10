import Submission.E101.Analysis.FitLawStrips
import Submission.E101.Analysis.FitLawTransfer

/-! # Identifying the finite mass of the limiting fit law

There are four roles. `p` may initially be a plane readout: only for almost
every mark must it admit an offset representative. The six identities are
under six **product** laws. The proof freezes a tuple under those laws, not
under a fourfold sampler or by evaluating a law at a chosen crossing.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Set Filter
open E101.Ridge (normal)
open scoped ENNReal
noncomputable section

/-- Probabilities of the finite and blind events can both be read this way. -/
def eventMass {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X] (K : Kernel Q X)
    (D : Set X) (q : Q) : ℝ := (K q).real D

@[fun_prop] theorem measurable_eventMass {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]
    (K : Kernel Q X) {D : Set X} (h : MeasurableSet D) : Measurable (eventMass K D) :=
  (K.measurable_coe h).ennreal_toReal

/-- The blind masses are charged to the **boundary**, not just to the
whole probability space. Pairwise a.e. disjointness suffices. -/
theorem blind_budget {X I : Type*} [MeasurableSpace X] [Fintype I] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : Set X} (mF : MeasurableSet F) {D : I → Set X} (mD : ∀ i, MeasurableSet (D i))
    (disj : Pairwise fun i j ↦ AEDisjoint ν (D i) (D j)) (outside : ∀ i, D i ⊆ Fᶜ) :
    ∑ i, ν.real (D i) ≤ 1 - ν.real F := by
  have eqn := measureReal_biUnion_finset₀ (s := Finset.univ) (f := D)
    (μ := ν) (fun i _ j _ hij ↦ disj hij) (fun i _ ↦ (mD i).nullMeasurableSet)
  simp only [Finset.mem_univ, iUnion_true] at eqn
  rw [← eqn, ← probReal_compl_eq_one_sub mF]
  exact measureReal_mono (iUnion_subset outside)

/-- Deterministic algebra of the simultaneous products at positive mass. -/
theorem eq_sqrt_of_pair_products {p : Fin 4 → ℝ} {m : ℝ} (hm : 0 < m) (hp : ∀ i, 0 ≤ p i)
    (pairs : ∀ i j, i < j → p i * p j = m) : ∀ i, p i = √m := by
  have h01 := pairs 0 1 (by decide)
  have h02 := pairs 0 2 (by decide)
  have h03 := pairs 0 3 (by decide)
  have h12 := pairs 1 2 (by decide)
  have h0 : p 0 ≠ 0 := fun h ↦ hm.ne' (by simpa [h] using h01.symm)
  have h1 : p 1 ≠ 0 := fun h ↦ hm.ne' (by simpa [h] using h01.symm)
  have h21 := mul_left_cancel₀ h0 (h02.trans h01.symm)
  have h31 := mul_left_cancel₀ h0 (h03.trans h01.symm)
  have h20 : p 2 = p 0 := mul_left_cancel₀ h1 (h12.trans ((mul_comm ..).trans h01).symm)
  have sq : p 0 = √m := ((Real.sqrt_eq_iff_eq_sq hm.le (hp 0)).mpr (by nlinarith [h01,h20,h21])).symm
  intro i; fin_cases i
  · exact sq
  · exact h21.symm.trans (h20.trans sq)
  · exact h20.trans sq
  · exact h31.trans (h21.symm.trans (h20.trans sq))

/-- Either there is no escape or the finite mass is at most `1/9`. -/
theorem mass_gap {p blind : Fin 4 → ℝ} {m : ℝ} (hp : ∀ i, p i ∈ Icc 0 1)
    (pairs : ∀ i j, i < j → p i * p j = m) (bound : ∀ i, p i - m ≤ blind i)
    (budget : ∑ i, blind i ≤ 1-m) : m = 1 ∨ m ≤ 1/9 := by
  rcases le_or_gt m 0 with hm|hm
  · right; linarith
  have eqn := eq_sqrt_of_pair_products hm (fun i ↦ (hp i).1) pairs
  have hb := (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ bound i)).trans budget
  simp only [eqn, Fin.sum_univ_four] at hb
  have hsq := Real.sq_sqrt hm.le
  have hle := eqn 0 ▸ (hp 0).2
  rcases lt_or_eq_of_le hle with hlt|he
  · right
    have h : √m ≤ 1/3 := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 3 * √m - 1 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1/3 - √m by linarith) (show 0 ≤ 1/3 + √m by positivity)]
  · left; nlinarith

/-- The only bounded window in the identification is the fit test. -/
def unitSquare : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

@[simp] theorem volume_unitSquare : volume unitSquare = 1 := by
  simp [unitSquare,volume_eq_prod,prod_prod,Real.volume_Ioo]

@[simp] theorem volumeReal_unitSquare : volume.real unitSquare = 1 := by simp [Measure.real_def]

/-- Only the *positivity* argument is local. A nonzero integral already
implies Bochner integrability on the test window. -/
theorem positive_one_level {m : Plane → ℝ} (gap : ∀ᵐ q, m q = 1 ∨ m q ≤ 1/9)
    (fit : 3/4 ≤ ∫ q in unitSquare, m q) : volume {q | m q = 1} ≠ 0 := by
  intro hz
  have hlow : ∀ᵐ q, m q ≤ 1/9 := by
    filter_upwards [gap,measure_eq_zero_iff_ae_notMem.mp hz] with q hg hn using hg.resolve_left hn
  have hi : IntegrableOn m unitSquare := by
    by_contra hn
    rw [integral_undef hn] at fit; norm_num at fit
  have h := setIntegral_mono_ae hi (integrableOn_const (C := (1:ℝ)/9) (by simp)) hlow
  rw [setIntegral_const,volumeReal_unitSquare,one_smul] at h
  linarith

/-- A total blind budget of `1` *without* the finite mass is insufficient,
even for constant (hence linewise) data on every pair of distinct ports. -/
theorem counterexample_total_budget : ∃ (p b : Fin 4 → ℝ) (m : ℝ),
    (∀ i, p i ∈ Icc 0 1 ∧ 0 ≤ p i - m ∧ p i - m ≤ b i) ∧
    (∀ i j, i < j → p i * p j = m) ∧ (∑ i, b i) ≤ 1 ∧
    3/4 ≤ (∫ _q in unitSquare, m) ∧ m ≠ 1 := by
  refine ⟨fun _ ↦ 9/10,fun _ ↦ 9/100,81/100,?_⟩
  norm_num [Fin.sum_univ_four, setIntegral_const, Set.mem_Icc]

private theorem pair_one_iff {a b m : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (e : a*b=m) :
    m = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have h₁ := mul_le_of_le_one_right ha.1 hb.2
    have h₂ := mul_le_of_le_one_left hb.1 ha.2
    exact ⟨le_antisymm ha.2 (by linarith),le_antisymm hb.2 (by linarith)⟩
  · rintro ⟨rfl,rfl⟩; simpa using e.symm

/-- For a fixed mark, even unnamed a.e. constants on lines admit one
measurable offset representative. Averaging on a *unit time interval* reads
off that constant; it makes no global integrability assumption. -/
theorem offset_rep_of_linewise_constant {p : Plane → ℝ} (mp : Measurable p) (v : ℝ)
    (line : ∀ᵐ H : ℝ, ∃ a, ∀ᵐ τ : ℝ, p (τ,H+v*τ) = a) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p q = f (normal v q) := by
  let f (H : ℝ) := ∫ τ in Ioc (0:ℝ) 1, p (τ,H+v*τ)
  have mf : Measurable f := (show Measurable (fun u : Plane ↦ p (u.2,u.1+v*u.2)) by fun_prop).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1)) |>.measurable
  refine ⟨f,mf,(Ridge.ae_iff_ae_lines v (measurableSet_eq_fun mp (mf.comp (by unfold normal; fun_prop)))).mpr ?_⟩
  filter_upwards [line] with H ⟨a,ha⟩
  have h : f H = a := by
    dsimp [f]; rw [integral_congr_ae (g := fun _ ↦ a) (ae_restrict_of_ae ha),setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
  simpa only [Function.comp_apply,normal,add_sub_cancel_right,h] using ha

variable {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]

/-- Positive-mass disintegration at a single root: the six a.e. equations
are a functional identity on mark spaces, not just equations at one witness.
Every role marginal is a.e. `√m`. -/
theorem ae_sqrt_of_mark_products {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {p : ∀ i, A i → ℝ} {m : ℝ} (hm : 0 < m) (mp : ∀ i, Measurable (p i))
    (hp : ∀ i, ∀ᵐ a ∂μ i, 0 ≤ p i a)
    (pair : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), p i ab.1 * p j ab.2 = m) :
    ∀ i, ∀ᵐ a ∂μ i, p i a = √m := by
  let ν (i : Fin 4) := (μ i).toFinite
  have H := ae_good_product_tuple (μ := μ) hp (P := fun i j ab ↦ p i ab.1 * p j ab.2 = m) pair
  intro i; rw [← ae_toFinite (μ := μ i)]
  change ∀ᵐ a ∂ν i, p i a = √m
  rw [← (measurePreserving_eval ν i).map_eq,ae_map_iff (measurable_pi_apply i).aemeasurable
    (measurableSet_eq_fun (mp i) measurable_const)]
  exact H.mono fun a ⟨h₁,h₂⟩ ↦ eq_sqrt_of_pair_products hm h₁ h₂ i

/-- **Mass identification.** Each role has a nonzero offset intensity. At a.e.
mark its finite probability is a measurable function of a *single offset*.
The hypotheses on pairs and on bounds need only hold jointly almost everywhere.
The result is on the entire Lebesgue macro plane. -/
theorem ae_one_of_pair_laws {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {v : ∀ i, A i → ℝ} {p : ∀ i, Plane → A i → ℝ} {m : Plane → ℝ} {blind : Plane → Fin 4 → ℝ}
    (line : ∀ i, ∀ᵐ a ∂μ i, ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p i q a = f (normal (v i a) q))
    (sep : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), v i ab.1 ≠ v j ab.2)
    (pairs : ∀ i j, i < j → ∀ᵐ u ∂volume.prod ((μ i).prod (μ j)), p i u.1 u.2.1 * p j u.1 u.2.2 = m u.1)
    (bounds : ∀ i, ∀ᵐ u ∂volume.prod (μ i), p i u.1 u.2 ∈ Icc 0 1 ∧ p i u.1 u.2 - m u.1 ≤ blind u.1 i)
    (budget : ∀ᵐ q, ∑ i, blind q i ≤ 1 - m q) (fit : 3/4 ≤ ∫ q in unitSquare, m q) :
    ∀ᵐ q, m q = 1 := by
  obtain ⟨a,ha,hab⟩ := exists_good_tuple (μ := μ)
    (fun i ↦ (line i).and (freeze_right (P := fun q a ↦ p i q a ∈ Icc 0 1 ∧ p i q a - m q ≤ blind q i) (bounds i)))
    (fun i j hij ↦ (sep i j hij).and (freeze_right (P := fun q (ab : A i × A j) ↦ p i q ab.1 * p j q ab.2 = m q) (pairs i j hij)))
  choose f mf hf using fun i ↦ (ha i).1
  have allB := ae_all_iff.mpr fun i ↦ (ha i).2
  have allP : ∀ᵐ q, ∀ i j, i < j → p i q (a i) * p j q (a j) = m q :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ (hab i j hij).2
  have pos := positive_one_level (m := m) (by
    filter_upwards [budget,allB,allP] with q h₁ h₂ h₃
    exact mass_gap (fun i ↦ (h₂ i).1) h₃ (fun i ↦ (h₂ i).2) h₁) fit
  let D (i : Fin 4) := (f i) ⁻¹' ({1} : Set ℝ)
  have hD (i j : Fin 4) (hij : i < j) : ∀ᵐ q, q ∈ {q | m q = 1} ↔
      normal (v i (a i)) q ∈ D i ∧ normal (v j (a j)) q ∈ D j := by
    filter_upwards [allB,allP,hf i,hf j] with q h₁ h₂ e₁ e₂
    simpa only [D,mem_preimage,mem_singleton_iff,mem_ofPred_eq,← e₁,← e₂] using
      pair_one_iff (h₁ i).1 (h₁ j).1 (h₂ i j hij)
  exact conull_of_pair_strips (hab 0 1 (by decide)).1.symm (hab 1 2 (by decide)).1.symm
    (hab 0 2 (by decide)).1.symm ((mf 0) (measurableSet_singleton _)) ((mf 1) (measurableSet_singleton _))
    pos (hD 0 1 (by decide)) (hD 0 2 (by decide)) (hD 1 2 (by decide))

/-- A whole-wire probability evaluated at the *offset*, not at a separately
resampled point on the line. -/
def offsetRead {B : Type*} (v : B → ℝ) (p : ℝ × B → ℝ) (q : Plane) (a : B) : ℝ :=
  p (normal (v a) q,a)

/-- The offset argument is unchanged all along the line, irrespective of
whether this representative is used pointwise or only modulo null sets. -/
@[simp] theorem offsetRead_on_line {B : Type*} (v : B → ℝ) (p : ℝ × B → ℝ) (a : B) (H τ : ℝ) :
    offsetRead v p (τ,H + v a * τ) a = p (H,a) := by simp [offsetRead,normal]

@[fun_prop] theorem measurable_offsetRead {B : Type*} [MeasurableSpace B] {v : B → ℝ} {p : ℝ × B → ℝ}
    (hv : Measurable v) (hp : Measurable p) : Measurable (fun u : Plane × B ↦ offsetRead v p u.1 u.2) := by
  unfold offsetRead normal; fun_prop

/-- Direct measurable offset-kernel interface, in the disintegration order
`a.e. q, product-a.e. pair`. The identities may have a distinct-speed guard. -/
theorem ae_one_of_offset_laws {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {v : ∀ i, A i → ℝ} {p : ∀ i, ℝ × A i → ℝ} {m : Plane → ℝ} {blind : Plane → Fin 4 → ℝ}
    (hv : ∀ i, Measurable (v i)) (hp : ∀ i, Measurable (p i)) (hm : Measurable m)
    (hb : ∀ i, Measurable (fun q ↦ blind q i))
    (sep : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), v i ab.1 ≠ v j ab.2)
    (pairs : ∀ i j, i < j → ∀ᵐ q, ∀ᵐ ab ∂(μ i).prod (μ j), v i ab.1 ≠ v j ab.2 →
      offsetRead (v i) (p i) q ab.1 * offsetRead (v j) (p j) q ab.2 = m q)
    (bounds : ∀ i, ∀ᵐ q, ∀ᵐ a ∂μ i, offsetRead (v i) (p i) q a ∈ Icc 0 1 ∧
      offsetRead (v i) (p i) q a - m q ≤ blind q i)
    (budget : ∀ᵐ q, ∑ i, blind q i ≤ 1 - m q) (fit : 3/4 ≤ ∫ q in unitSquare, m q) :
    ∀ᵐ q, m q = 1 := by
  apply ae_one_of_pair_laws (p := fun i ↦ offsetRead (v i) (p i)) (blind := blind) _ sep _ _ budget fit
  · exact fun i ↦ ae_of_all _ fun a ↦ ⟨fun H ↦ p i (H,a), (hp i).comp measurable_prodMk_right, ae_of_all _ fun _ ↦ rfl⟩
  · intro i j hij
    apply (ae_prod_iff_ae_ae _).mpr
    · filter_upwards [pairs i j hij] with q hq
      filter_upwards [hq,sep i j hij] with ab hab hs using hab hs
    · apply measurableSet_eq_fun _ (hm.comp measurable_fst)
      unfold offsetRead normal; fun_prop
  · intro i
    apply (ae_prod_iff_ae_ae _).mpr (bounds i)
    exact (measurableSet_Icc.preimage (measurable_offsetRead (hv i) (hp i))).inter
      (measurableSet_le ((measurable_offsetRead (hv i) (hp i)).sub (hm.comp measurable_fst)) ((hb i).comp measurable_fst))

end
end E101.FitLaw
