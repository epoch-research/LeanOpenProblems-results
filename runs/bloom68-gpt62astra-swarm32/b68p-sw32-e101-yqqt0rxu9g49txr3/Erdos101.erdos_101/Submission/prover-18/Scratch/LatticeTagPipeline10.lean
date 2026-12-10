import Submission.Scratch.PairCross20

/-! # Conditional score law for the two actual line names at a common site -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Set MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory BigOperators
namespace Erdos101.LatticeTagRate
abbrev Pt := ℝ × ℝ

section
variable {I Ω Z C : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C]
abbrev reportKernel {E : Type*} [MeasurableSpace E] (J : Kernel Ω E) (b : Ω × E → Z) : Kernel Ω Z :=
  (Kernel.id ×ₖ J).map b

theorem reportKernel_apply {E : Type*} [MeasurableSpace E] (J : Kernel Ω E) [IsSFiniteKernel J]
    {b : Ω × E → Z} (hb : Measurable b) (ω : Ω) :
    reportKernel J b ω = (J ω).map (fun e => b (ω,e)) := by
  rw [reportKernel, Kernel.map_apply _ hb, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hb measurable_prodMk_left]
  rfl
theorem compProd_reportKernel {E : Type*} [MeasurableSpace E] (μ : Measure Ω) [SFinite μ]
    (J : Kernel Ω E) [IsSFiniteKernel J] {b : Ω × E → Z} (hb : Measurable b) :
    μ ⊗ₘ reportKernel J b = (μ ⊗ₘ J).map (fun s => (s.1,b s)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hr : Measurable (fun s : Ω × E => (s.1,b s)) := measurable_fst.prodMk hb
  rw [Measure.lintegral_compProd hf, lintegral_map hf hr,
    Measure.lintegral_compProd (f := fun s => f (s.1,b s)) (hf.comp hr)]
  apply lintegral_congr
  intro ω
  rw [reportKernel_apply _ hb, lintegral_map (f := fun z => f (ω,z)) (hf.comp measurable_prodMk_left)
    (g := fun e => b (ω,e)) (hb.comp measurable_prodMk_left)]
variable {H V : Type*} [MeasurableSpace H] [MeasurableSpace V]
theorem ae_eq_of_compProd_rightFinite {m : Measure H} [IsFiniteMeasure m]
    {κ η : Kernel H V} [CountableOrCountablyGenerated H V] [IsSFiniteKernel κ] [IsFiniteKernel η]
    (h : m ⊗ₘ κ = m ⊗ₘ η) : κ =ᵐ[m] η := by
  classical
  have hmass : (fun t => κ t univ) =ᵐ[m] fun t => η t univ := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe .univ) (η.measurable_coe .univ)
    intro t ht _
    rw [← Measure.compProd_apply_prod ht .univ, h, Measure.compProd_apply_prod ht .univ]
  let U := {t | κ t univ ≤ η.bound}
  have hU : MeasurableSet U := measurableSet_le (κ.measurable_coe .univ) measurable_const
  have hmem : ∀ᵐ t ∂m, t ∈ U := hmass.mono (fun t ht => ht.trans_le (η.measure_le_bound t univ))
  let κ' := Kernel.piecewise hU κ 0
  have he : κ =ᵐ[m] κ' := hmem.mono (fun t ht => by simp [κ', Kernel.piecewise_apply, ht])
  have : IsFiniteKernel κ' := ⟨η.bound, η.bound_lt_top, fun t => by
    by_cases ht : t ∈ U
    · simpa [κ', Kernel.piecewise_apply, ht] using (show κ t univ ≤ η.bound from ht)
    · simp [κ', Kernel.piecewise_apply, ht]⟩
  exact he.trans (Kernel.ae_eq_of_compProd_eq ((Measure.compProd_congr he.symm).trans h))
theorem prod_compProd_exchange (Λ : Measure Z) [SFinite Λ] (m : Measure H) [SFinite m]
    (q : Kernel H C) [IsSFiniteKernel q] :
    (Λ.prod (m ⊗ₘ q)).map (fun p => (p.2.1,p.1,p.2.2)) = m ⊗ₘ (Kernel.const H Λ ×ₖ q) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have ha : Measurable (fun p : Z × (H × C) => (p.2.1,p.1,p.2.2)) := by fun_prop
  rw [lintegral_map hf ha, lintegral_prod_symm (fun v : Z × (H × C) => f (v.2.1,v.1,v.2.2)) (hf.comp ha).aemeasurable]
  have hu : Measurable (fun x : H × C => ∫⁻ z, f (x.1,z,x.2) ∂Λ) :=
    (show Measurable (fun v : (H × C) × Z => f (v.1.1,v.2,v.1.2)) by fun_prop).lintegral_prod_right'
  rw [Measure.lintegral_compProd hu, Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro t
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod_symm (fun z : Z × C => f (t,z)) (hf.comp measurable_prodMk_left).aemeasurable]
theorem passive_score_fiber {E : Type*} [MeasurableSpace E] {μ : Measure Ω} [SFinite μ]
    {J : Kernel Ω E} [IsSFiniteKernel J] {tag : Ω × E → Z} (htag : Measurable tag)
    {Λ : Measure Z} [IsFiniteMeasure Λ] {p : Ω → H} {c : Ω → C} (hp : Measurable p) (hc : Measurable c)
    (hjoint : (μ ⊗ₘ J).map (fun z => (tag z, p z.1, c z.1)) = Λ.prod (μ.map (fun ω => (p ω,c ω))))
    {m : Measure H} [IsFiniteMeasure m] {q : Kernel H C} [IsMarkovKernel q]
    (hdis : μ.map (fun ω => (p ω, c ω)) = m ⊗ₘ q)
    {κ : Kernel H (Z × V)} [IsSFiniteKernel κ] [CountableOrCountablyGenerated H (Z × V)]
    {M : Ω × E → V} {F : Z × C → V} (hF : Measurable F)
    (hfit : ∀ᵐ s ∂μ ⊗ₘ J, M s = F (tag s,c s.1))
    (hcount : (μ ⊗ₘ J).map (fun s => (p s.1,tag s,M s)) = m ⊗ₘ κ) :
    ∀ᵐ t ∂m, κ t = (Λ.prod (q t)).map (fun v => (v.1,F v)) := by
  let g (v : Z × C) := (v.1,F v)
  have hg : Measurable g := measurable_fst.prodMk hF
  let b (s : Ω × E) := (tag s,p s.1,c s.1)
  have hb : Measurable b := by dsimp [b]; fun_prop
  let a (s : Z × (H × C)) := (s.2.1,s.1,s.2.2)
  have ha : Measurable a := by dsimp [a]; fun_prop
  have H : m ⊗ₘ κ = m ⊗ₘ ((Kernel.const H Λ ×ₖ q).map g) := by
    rw [← hcount, Measure.compProd_map hg, ← prod_compProd_exchange, ← hdis, ← hjoint,
      Measure.map_map ha hb, Measure.map_map (measurable_id.prodMap hg) (ha.comp hb)]
    apply Measure.map_congr
    filter_upwards [hfit] with s hs
    exact Prod.ext rfl (Prod.ext rfl hs)
  filter_upwards [ae_eq_of_compProd_rightFinite H] with t ht
  simpa only [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.const_apply] using ht
theorem passive_raw_fiber {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y] {μ : Measure Ω} [SFinite μ]
    {J : Kernel Ω E} [IsSFiniteKernel J] {tag : Ω × E → Z} (htag : Measurable tag)
    {Λ : Measure Z} [IsFiniteMeasure Λ] {p : Ω → H} {c : Ω → C} (hp : Measurable p) (hc : Measurable c)
    (hjoint : (μ ⊗ₘ J).map (fun z => (tag z,p z.1,c z.1)) = Λ.prod (μ.map (fun ω => (p ω,c ω))))
    {m : Measure H} [IsFiniteMeasure m] {q : Kernel H C} [IsMarkovKernel q]
    (hdis : μ.map (fun ω => (p ω, c ω)) = m ⊗ₘ q)
    {κ : Kernel H (Z × V)} [IsSFiniteKernel κ] [CountableOrCountablyGenerated H (Z × Y)]
    {R : Ω × E → V} (hR : Measurable R) {u : H × V → Y} (hu : Measurable u) {F : Z × C → Y} (hF : Measurable F)
    (hfit : ∀ᵐ s ∂μ ⊗ₘ J, u (p s.1,R s) = F (tag s,c s.1))
    (hcount : (μ ⊗ₘ J).map (fun s => (p s.1,tag s,R s)) = m ⊗ₘ κ) :
    ∀ᵐ t ∂m, (Λ.prod (q t)).map (fun v => (v.1,F v)) = (κ t).map (fun z => (z.1,u (t,z.2))) := by
  let b (z : H × (Z × V)) := (z.2.1,u (z.1,z.2.2))
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hs : (μ ⊗ₘ J).map (fun s => (p s.1,tag s,u (p s.1,R s))) = m ⊗ₘ reportKernel κ b := by
    rw [compProd_reportKernel _ _ hb, ← hcount,
      Measure.map_map (measurable_fst.prodMk hb) (show Measurable (fun s : Ω × E => (p s.1,tag s,R s)) by fun_prop)]
    rfl
  filter_upwards [passive_score_fiber htag hp hc hjoint hdis hF hfit hs] with t ht
  exact ht.symm.trans (reportKernel_apply κ hb t)
end

section
variable {Ω E Z H V C X : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Z]
  [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace C] [MeasurableSpace X]
abbrev counted (μ : Measure Ω) (J : Kernel Ω E) (p : Ω → H) (tag : Ω × E → Z) (R : Ω × E → V) :=
  (μ ⊗ₘ J).map (fun s => (p s.1,tag s,R s))

theorem counted_fst {μ : Measure Ω} [SFinite μ] {J : Kernel Ω E} [IsSFiniteKernel J]
    {tag : Ω × E → Z} (htag : Measurable tag) {R : Ω × E → V} (hR : Measurable R)
    {Λ : Measure Z} [SFinite Λ] {p : Ω → H} {c : Ω → C} (hc : Measurable c)
    (hjoint : (μ ⊗ₘ J).map (fun z => (tag z,p z.1,c z.1)) = Λ.prod (μ.map (fun ω => (p ω,c ω)))) :
    (counted μ J p tag R).fst = Λ univ • (μ.map p) := by
  have he := congrArg (fun l : Measure (Z × (H × C)) => l.snd.fst) hjoint
  simp only [Measure.snd_map_prodMk htag, Measure.fst_map_prodMk (Y := fun z : Ω × E => c z.1)
    (hc.comp measurable_fst)] at he
  rw [Measure.snd, Measure.map_snd_prod, Measure.fst, Measure.map_smul, ← Measure.fst, Measure.fst_map_prodMk hc] at he
  exact (Measure.fst_map_prodMk (htag.prodMk hR)).trans he

theorem counted_finite {μ : Measure Ω} [IsFiniteMeasure μ] {J : Kernel Ω E} {tag : Ω × E → Z}
    {R : Ω × E → V} {p : Ω → H} {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hf : (counted μ J p tag R).fst = a • (μ.map p)) : IsFiniteMeasure (counted μ J p tag R) := by
  constructor
  rw [← Measure.fst_univ, hf, Measure.smul_apply]
  exact (ENNReal.mul_ne_top ha (measure_ne_top _ _)).lt_top

def scale (a : ℝ≥0) (K : Kernel H V) : Kernel H V where
  toFun t := a • K t
  measurable' := Measure.measurable_of_measurable_coe _ (fun _s hs => measurable_const.mul (K.measurable_coe hs))

@[simp] theorem scale_apply (a : ℝ≥0) (K : Kernel H V) (t : H) : scale a K t = a • K t := rfl

instance (a : ℝ≥0) (K : Kernel H V) [IsFiniteKernel K] : IsFiniteKernel (scale a K) :=
  ⟨a * K.bound, (ENNReal.mul_ne_top ENNReal.coe_ne_top K.bound_ne_top).lt_top,
    fun t => mul_le_mul_right (K.measure_le_bound t univ) _⟩

theorem compProd_scale (m : Measure H) [SFinite m] (a : ℝ≥0) (K : Kernel H V) [IsFiniteKernel K] :
    m ⊗ₘ scale a K = ((a : ℝ≥0∞) • m) ⊗ₘ K := by
  ext s hs
  rw [Measure.compProd_smul_left, Measure.smul_apply, Measure.compProd_apply hs,
    Measure.compProd_apply hs]
  simp only [scale_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)
theorem canonical_counted_fibers [StandardBorelSpace V] [Nonempty V] {ρ : Measure (H × V)}
    [IsFiniteMeasure ρ] {m : Measure H} [SFinite m] {a : ℝ≥0∞} (ha : a ≠ ∞) (hf : ρ.fst = a • m) :
    m ⊗ₘ scale a.toNNReal ρ.condKernel = ρ ∧ ∀ t, scale a.toNNReal ρ.condKernel t univ = a := by
  constructor
  · rw [compProd_scale, ENNReal.coe_toNNReal ha, ← hf]
    exact ρ.disintegrate ρ.condKernel
  · intro t
    simp [ENNReal.smul_def, ha]
theorem exists_counted_kernel {μ : Measure Ω} [IsFiniteMeasure μ] {J : Kernel Ω E} [IsSFiniteKernel J]
    {tag : Ω × E → Z} (htag : Measurable tag) {R : Ω × E → V} (hR : Measurable R)
    [StandardBorelSpace (Z × V)] [Nonempty (Z × V)]
    {Λ : Measure Z} [IsFiniteMeasure Λ] {p : Ω → H} {c : Ω → C} (hc : Measurable c)
    (hjoint : (μ ⊗ₘ J).map (fun z => (tag z,p z.1,c z.1)) = Λ.prod (μ.map (fun ω => (p ω,c ω))))
    {m : Measure H} [SFinite m] {q : Kernel H C} [IsMarkovKernel q]
    (hdis : μ.map (fun ω => (p ω,c ω)) = m ⊗ₘ q) :
    ∃ K : Kernel H (Z × V), IsFiniteKernel K ∧
      counted μ J p tag R = m ⊗ₘ K ∧ ∀ t, K t univ = Λ univ := by
  have hf := counted_fst htag hR hc hjoint
  have : IsFiniteMeasure (counted μ J p tag R) := counted_finite (measure_ne_top _ _) hf
  have hmp : μ.map p = m := by
    have he := congrArg Measure.fst hdis
    simpa only [Measure.fst_map_prodMk hc, Measure.fst_compProd] using he
  rw [hmp] at hf
  have he := canonical_counted_fibers (measure_ne_top _ _) hf
  exact ⟨_, inferInstance, he.1.symm, he.2⟩
theorem nested_fibers (τ : Measure H) [SFinite τ] (s : Measure X) [SFinite s]
    (K : Kernel (H × X) V) [IsSFiniteKernel K] :
    (((τ.prod s) ⊗ₘ K).map MeasurableEquiv.prodAssoc = τ ⊗ₘ ((Kernel.const H s) ⊗ₖ K)) ∧
    ∀ h, (Kernel.const H s ⊗ₖ K) h = s ⊗ₘ (K.sectR h) := by
  refine ⟨?_, fun h => Kernel.compProd_apply_eq_compProd_sectR _ _ h⟩
  rw [← Measure.compProd_const, Measure.compProd_assoc']
theorem nested_unscale (τ : Measure H) [SFinite τ] (s u : Measure X) [SFinite s]
    (a : ℝ≥0∞) (hs : a • s = u) (K : Kernel (H × X) V) [IsSFiniteKernel K] :
    a • (((τ.prod s) ⊗ₘ K).map MeasurableEquiv.prodAssoc) = τ ⊗ₘ (Kernel.const H u ⊗ₖ K) := by
  rw [← hs, ← Measure.compProd_assoc', Measure.compProd_const, Measure.prod_smul_right,
    Measure.compProd_smul_left, Measure.map_smul]
end

section
variable {α β Ω H D E ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
  [MeasurableSpace H] [MeasurableSpace D] [MeasurableSpace E] [Fintype ι]
def pairScore (A : α → ι → ℝ) (B : β → ι → ℝ) (v : D → ι → ℝ) (z : (α × β) × D) : ℝ × ℝ :=
  (∑ i, A z.1.1 i * v z.2 i, ∑ i, B z.1.2 i * v z.2 i)

@[fun_prop] theorem measurable_pairScore {A : α → ι → ℝ} {B : β → ι → ℝ} {v : D → ι → ℝ}
    (ha : ∀ i, Measurable (fun a => A a i)) (hb : ∀ i, Measurable (fun b => B b i))
    (hv : ∀ i, Measurable (fun d => v d i)) : Measurable (pairScore A B v) := by
  unfold pairScore
  fun_prop
theorem fiber_memLp_of_bound {μ : Measure Ω} {p : Ω → H} {c : Ω → D} (hp : Measurable p)
    (hc : Measurable c) {m : Measure H} [SFinite m] {q : Kernel H D} [IsMarkovKernel q]
    (hdis : μ.map (fun ω => (p ω,c ω)) = m ⊗ₘ q) {v : D → ι → ℝ}
    (hv : ∀ i, Measurable (fun d => v d i)) {U : ι → ℝ} (hU : ∀ᵐ ω ∂μ, ∀ i, |v (c ω) i| ≤ U i) :
    ∀ᵐ t ∂m, ∀ i, MemLp (fun d => v d i) 2 (q t) := by
  have hm : MeasurableSet {z : H × D | ∀ i, |v z.2 i| ≤ U i} :=
    by simpa only [Set.ofPred_forall, comp_apply] using (MeasurableSet.iInter (fun i => (measurableSet_le ((hv i).comp (measurable_snd (α := H))).abs (measurable_const (a := U i))))) 
  have h := (ae_map_iff (hp.prodMk hc).aemeasurable hm).2 hU
  rw [hdis] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with t ht i
  exact MemLp.of_bound (hv i).aestronglyMeasurable (U i) (ht.mono fun d hd => by simpa using hd i)
end

open Erdos101.PairCross
variable {Ω E A B U V C H ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace C] [MeasurableSpace H] [Fintype ι]
theorem identify_jacLaw {Λ : Measure (A × B)} [SFinite Λ] {γ : Measure C} [IsProbabilityMeasure γ]
    (P : Measure A) (Q : Measure B) [SFinite P] [SFinite Q] (m : A → ℝ) (k : B → ℝ)
    (hm : Measurable m) (hk : Measurable k) [SFinite (jacLaw P Q m k)]
    (left : Kernel (A × ℝ) U) (right : Kernel (B × ℝ) V) [IsMarkovKernel left] [IsMarkovKernel right]
    (x : (ℝ × ℝ)) {F : (A × B) × C → ℝ × ℝ} (hF : Measurable F) {u : U × V → ℝ × ℝ} (hu : Measurable u)
    (he : (Λ.prod γ).map (fun z => (z.1,F z)) = (crossKernel P Q m k hm hk left right x).map (Prod.map id u)) :
    Λ = jacLaw P Q m k := by
  have hs := congrArg Measure.fst he
  have hright : ((crossKernel P Q m k hm hk left right x).map (Prod.map id u)).fst =
      (crossKernel P Q m k hm hk left right x).fst := Measure.fst_map_prodMk (hu.comp measurable_snd)
  rw [hright, crossKernel_apply, Measure.fst_compProd, Measure.fst_map_prodMk hF, ← Measure.fst,
    Measure.fst_prod] at hs
  exact hs
theorem frozen_shared_at_site {μ : Measure Ω} [SFinite μ] {J : Kernel Ω E} [IsSFiniteKernel J]
    {p : Ω → H × (ℝ × ℝ)} {c : Ω → C} (hp : Measurable p) (hc : Measurable c)
    {tag : Ω × E → A × B} (htag : Measurable tag) {R : Ω × E → U × V} (hR : Measurable R)
    {Λ : Measure (A × B)} [IsFiniteMeasure Λ]
    (P : H → Measure A) (Q : H → Measure B) [∀ h, SFinite (P h)] [∀ h, SFinite (Q h)]
    {m : A → ℝ} {k : B → ℝ} (hm : Measurable m) (hk : Measurable k) [∀ h, SFinite (jacLaw (P h) (Q h) m k)]
    (hstate : (μ ⊗ₘ J).map (fun z => (tag z,p z.1,c z.1)) = Λ.prod (μ.map (fun ω => (p ω,c ω))))
    {τ : Measure H} [IsFiniteMeasure τ] {s : Measure (ℝ × ℝ)} [IsFiniteMeasure s]
    {q : Kernel (H × (ℝ × ℝ)) C} [IsMarkovKernel q]
    (hdis : μ.map (fun ω => (p ω,c ω)) = (τ.prod s) ⊗ₘ q)
    {raw : Kernel (H × (ℝ × ℝ)) ((A × B) × (U × V))} [IsSFiniteKernel raw]
    [CountableOrCountablyGenerated (H × (ℝ × ℝ)) ((A × B) × (ℝ × ℝ))]
    {gA : A → ι → ℝ} {gB : B → ι → ℝ} {v : C → ι → ℝ} (hF : Measurable (pairScore gA gB v))
    {l : (ℝ × ℝ) × U → ℝ} {r : (ℝ × ℝ) × V → ℝ} (hl : Measurable l) (hr : Measurable r)
    (hfit : ∀ᵐ z ∂μ ⊗ₘ J, (l ((p z.1).2,(R z).1),r ((p z.1).2,(R z).2)) = pairScore gA gB v (tag z,c z.1))
    (hactual : (μ ⊗ₘ J).map (fun z => (p z.1,tag z,R z)) = (τ.prod s) ⊗ₘ raw)
    (left : H → Kernel (A × ℝ) U) (right : H → Kernel (B × ℝ) V) [∀ h, IsMarkovKernel (left h)]
    [∀ h, IsMarkovKernel (right h)] {a : Measure (ℝ × ℝ)} (hnonsing : s ≪ a)
    (hsite : ∀ᵐ h ∂τ, ∀ᵐ x ∂a, raw (h,x) = crossKernel (P h) (Q h) m k hm hk (left h) (right h) x) :
    ∀ᵐ h ∂τ, ∀ᵐ x ∂s, Λ = jacLaw (P h) (Q h) m k ∧
      ((jacLaw (P h) (Q h) m k).prod (q (h,x))).map (fun z => (z.1,pairScore gA gB v z)) =
      (crossKernel (P h) (Q h) m k hm hk (left h) (right h) x).map
        (Prod.map id (Prod.map (fun b => l (x,b)) (fun b => r (x,b)))) := by
  let u (z : (H × (ℝ × ℝ)) × (U × V)) := (l (z.1.2,z.2.1),r (z.1.2,z.2.2))
  have hu : Measurable u := by dsimp [u]; fun_prop
  have hf := passive_raw_fiber htag hp hc hstate hdis hR hu hF hfit hactual
  filter_upwards [Measure.ae_ae_of_ae_prod hf, hsite] with h hh hm'
  filter_upwards [hh, hnonsing.ae_le hm'] with x hx he
  have hj := hx.trans (congrArg (fun M => M.map (fun z : (A × B) × (U × V) => (z.1,u ((h,x),z.2)))) he)
  have hu' : Measurable (fun z : U × V => u ((h,x),z)) := hu.comp measurable_prodMk_left
  have hd := identify_jacLaw (P h) (Q h) m k hm hk (left h) (right h) x hF hu' hj
  exact ⟨hd, hd ▸ hj⟩
theorem shared_of_macro_comparison {μ : Measure Ω} [IsFiniteMeasure μ] {J : Kernel Ω E} [IsSFiniteKernel J]
    {p : Ω → H × Pt} {c : Ω → C} (hp : Measurable p) (hc : Measurable c)
    {tag : Ω × E → A × B} (htag : Measurable tag) {R : Ω × E → U × V} (hR : Measurable R)
    [StandardBorelSpace ((A × B) × U × V)] [Nonempty ((A × B) × U × V)]
    {Λ : Measure (A × B)} [IsFiniteMeasure Λ]
    (P : H → Measure A) (Q : H → Measure B) [∀ h, SFinite (P h)] [∀ h, SFinite (Q h)]
    {m : A → ℝ} {k : B → ℝ} (hm : Measurable m) (hk : Measurable k) [∀ h, SFinite (jacLaw (P h) (Q h) m k)]
    (hstate : (μ ⊗ₘ J).map (fun z => (tag z,p z.1,c z.1)) =
      Λ.prod (μ.map (fun ω => (p ω,c ω))))
    {τ : Measure H} [IsFiniteMeasure τ] {s d : Measure Pt} [IsFiniteMeasure s] [IsFiniteMeasure d]
    {q : Kernel (H × Pt) C} [IsMarkovKernel q] (hdis : μ.map (fun ω => (p ω,c ω)) = (τ.prod s) ⊗ₘ q)
    [CountableOrCountablyGenerated (H × Pt) ((A × B) × (ℝ × ℝ))]
    {gA : A → ι → ℝ} {gB : B → ι → ℝ} {v : C → ι → ℝ} (hF : Measurable (pairScore gA gB v))
    {l : Pt × U → ℝ} {r : Pt × V → ℝ} (hl : Measurable l) (hr : Measurable r)
    (hfit : ∀ᵐ z ∂μ ⊗ₘ J, (l ((p z.1).2,(R z).1),r ((p z.1).2,(R z).2)) = pairScore gA gB v (tag z,c z.1))
    (left : H → Kernel (A × ℝ) U) (right : H → Kernel (B × ℝ) V)
    [∀ h, IsMarkovKernel (left h)] [∀ h, IsMarkovKernel (right h)]
    {a : ℝ≥0∞} (hs : a • s = d) (hnonsing : s ≪ d) (cloud : Measure (H × Pt × (A × B) × U × V))
    (hid : a • (counted μ J p tag R).map MeasurableEquiv.prodAssoc = cloud)
    (macroCompare : ∀ (L : Kernel H (Pt × (A × B) × U × V)) [IsFiniteKernel L],
      τ ⊗ₘ L = cloud → ∀ (K : H → Kernel Pt ((A × B) × U × V)) [∀ h, IsFiniteKernel (K h)],
      (∀ᵐ h ∂τ, d ⊗ₘ K h = L h) → ∀ᵐ h ∂τ, ∀ᵐ x ∂d,
        K h x = crossKernel (P h) (Q h) m k hm hk (left h) (right h) x) :
    ∀ᵐ h ∂τ, ∀ᵐ x ∂s, Λ = jacLaw (P h) (Q h) m k ∧
      ((jacLaw (P h) (Q h) m k).prod (q (h,x))).map (fun z => (z.1,pairScore gA gB v z)) =
      (crossKernel (P h) (Q h) m k hm hk (left h) (right h) x).map
        (Prod.map id (Prod.map (fun b => l (x,b)) (fun b => r (x,b)))) := by
  obtain ⟨K,hK,hraw,_hmass⟩ := exists_counted_kernel htag hR hc hstate hdis
  rw [hraw] at hid
  have hL := (nested_unscale τ s d a hs K).symm.trans hid
  have hsite := macroCompare (Kernel.const H d ⊗ₖ K) hL (fun h => K.sectR h)
    (ae_of_all _ fun h => ((nested_fibers τ d K).2 h).symm)
  exact frozen_shared_at_site hp hc htag hR P Q hm hk hstate hdis hF hl hr hfit hraw left right hnonsing hsite

end Erdos101.LatticeTagRate
