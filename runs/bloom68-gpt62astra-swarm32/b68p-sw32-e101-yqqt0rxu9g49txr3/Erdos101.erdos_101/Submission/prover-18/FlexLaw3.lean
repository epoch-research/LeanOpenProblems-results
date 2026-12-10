import Submission.FlexChoice3
import Submission.RelativeHaar3
/-! # An invariant law of well-conditioned bounded scalar flex frames
-/
noncomputable section
namespace FlexLaw3
open FlexChoice3 FlexBasis3 FlexVolume3 Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix
variable {X : Type*} [MeasurableSpace X] {k : ℕ}
private lemma measurable_frame {Z : Type*} [MeasurableSpace Z] {u : Z → LabelFrame k}
    {a : Z → Mat k} (hu : Measurable u) (ha : Measurable a) : Measurable (fun z => frame (u z) (a z)) := by
  refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => ?_))
  unfold frame combine
  exact Finset.measurable_sum Finset.univ fun l _ => ((hu.eval (a := l)).eval (a := i)).mul (ha.eval (a := l) |>.eval (a := j))
private lemma measurableSet_valid {Z : Type*} [MeasurableSpace Z] {u : Z → LabelFrame k}
    {a : Z → Mat k} (hu : Measurable u) (ha : Measurable a) :
    MeasurableSet {z | a z ∈ D (u z)} := by
  have hm := measurable_frame hu ha
  have hd : Continuous (fun A : Mat k => (Matrix.of A).det) :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  change MeasurableSet {z | (1:ℝ)/2 ≤ |(Matrix.of (a z)).det| ∧ ∀ j i, |frame (u z) (a z) j i| ≤ 1}
  simp only [ofPred_and,ofPred_forall]
  exact (measurableSet_le measurable_const ((hd.measurable.comp ha).abs)).inter <|
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      measurableSet_le ((hm.eval (a := j)).eval (a := i)).abs measurable_const
def sampler {g : X → LabelFrame k} (hg : Measurable g) :
    RelativeHaar3.Family X (LabelFrame k) (volume : Measure (Mat k)) :=
  RelativeHaar3.Family.ofDomain volume {p | p.2 ∈ D (g p.1)}
    (measurableSet_valid (hg.comp measurable_fst) measurable_snd) (fun p => frame (g p.1) p.2)
    (measurable_frame (hg.comp measurable_fst) measurable_snd) 0
def reindex (p : X → ℕ ≃ ℕ) (z : X × LabelFrame k) : LabelFrame k := fun j => z.2 j ∘ p z.1
lemma measurable_reindex {p : X → ℕ ≃ ℕ} (hp : ∀ i, Measurable (fun x => p x i)) :
    Measurable (@reindex X k p) := by
  refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => ?_))
  exact Problem.measurable_eval_at (f := fun z : X × LabelFrame k => z.2 j)
    (fun a => (measurable_snd.eval (a := j)).eval (a := a)) ((hp i).comp measurable_fst)
variable (P : Problem X) {g : X → LabelFrame k} {p : X → Pivot k}
lemma good_sampler (hg : Measurable g) {x : X} (ha : P.reaches k x)
    (hf : IsAuerbach (cubeBall (P.H x)) (g x)) : x ∈ (sampler hg).good := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨(volume_D_ne_zero hf).bot_lt, (volume_D_ne_top hf hb).lt_top⟩
theorem preserving_sampler {μ : Measure X} [SFinite μ] (hg : Measurable g)
    (hf : ∀ᵐ x ∂μ, IsAuerbach (cubeBall (P.H x)) (g x))
    (hr : ∀ᵐ x ∂μ, x ∈ P.rankSet k) {b : X → X} (hb : MeasurePreserving b μ μ)
    (π : X → ℕ ≃ ℕ) (hπ : ∀ i, Measurable (fun x => π x i))
    (he : ∀ᵐ x ∂μ, ∀ w, w ∘ π x ∈ P.H (b x) ↔ w ∈ P.H x) :
    MeasurePreserving (fun z : X × LabelFrame k => (b z.1, reindex π z))
      (μ ⊗ₘ (sampler hg).kernel) (μ ⊗ₘ (sampler hg).kernel) := by
  let := volume_isAddHaarMeasure k
  apply (sampler hg).measurePreserving hb (measurable_reindex hπ)
  · filter_upwards [hf,hr] with x hx hy using good_sampler P hg hy.1 hx
  · filter_upwards [he,hf,hb.quasiMeasurePreserving.ae hf,hr] with x hx hf₁ hf₂ hxr
    obtain ⟨_,hact⟩ := hxr.1
    obtain ⟨T,hD,hv⟩ := exists_changeEquiv_relabel (π x) (P.cube_comp _ _ _ hx) hxr.2 hf₁ hf₂ hact
    exact ⟨T,hD,fun A _ => hv A⟩
def coordinates (g : X → LabelFrame k) (p : X → Pivot k) (z : X × LabelFrame k) : Mat k :=
  coordMatrix (g z.1) (p z.1) z.2
lemma measurable_coordinates (hg : Measurable g) (hp : Measurable p) : Measurable (coordinates g p) := by
  refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
  apply (measurable_coeff (G := g ∘ Prod.fst) (B := p ∘ Prod.fst) (W := fun z : X × LabelFrame k => z.2 j) ?_ ?_).eval
  · intro l a
    exact (Problem.measurable_eval_at (f := fun x => g x a) (fun h => hg.eval.eval (a := h)) (hp.eval (a := l))).comp measurable_fst
  · intro l
    exact Problem.measurable_eval_at (f := fun z : X × LabelFrame k => z.2 j)
      (fun h => (measurable_snd.eval (a := j)).eval (a := h)) ((hp.eval (a := l)).comp measurable_fst)
private lemma coord_read {g₀ : LabelFrame k} {p₀ : Pivot k} (hg : minor g₀ p₀ ≠ 0) (A : Mat k) :
    coordMatrix g₀ p₀ (frame g₀ A) = Matrix.of A := by
  ext i j
  exact (congrFun (eq_coeff_of_combine_eq (c := fun l => A l j) hg rfl) i).symm
def Fits (C : Set (ℕ → ℝ)) (p₀ : Pivot k) (u : LabelFrame k) :=
  (∀ j, u j ∈ C) ∧ minor u p₀ ≠ 0 ∧
    ∀ w ∈ C, combine u (coeff u p₀ w) = w ∧ ∀ j, |coeff u p₀ w j| ≤ 2
lemma ae_fits {μ : Measure X} [SFinite μ] (hg : Measurable g) (hp : Measurable p)
    (hf : ∀ᵐ x ∂μ, IsAuerbach (cubeBall (P.H x)) (g x))
    (hr : ∀ᵐ x ∂μ, RankLE (cubeBall (P.H x)) k)
    (ha : ∀ᵐ x ∂μ, Active (cubeBall (P.H x)) (p x)) :
    ∀ᵐ z ∂(μ ⊗ₘ (sampler hg).kernel), Fits (cubeBall (P.H z.1)) (p z.1) z.2 := by
  let A := coordinates g p
  have hmA : Measurable A := measurable_coordinates hg hp
  have hG : Measurable (fun z : X × LabelFrame k => g z.1) := hg.comp measurable_fst
  let T := {z : X × LabelFrame k | A z ∈ D (g z.1) ∧ frame (g z.1) (A z) = z.2}
  have hmT : MeasurableSet T := (measurableSet_valid hG hmA).inter
    (measurableSet_eq_fun (measurable_frame hG hmA) measurable_snd)
  let F := sampler hg
  have hgood : ∀ᵐ x ∂μ, x ∈ F.good := by
    filter_upwards [hf,ha] with x hx hy using good_sampler P hg ⟨_,hy⟩ hx
  have hT : ∀ᵐ z ∂(μ ⊗ₘ F.kernel), z ∈ T := by
    apply F.ae_compProd_of_forall hmT hgood
    filter_upwards [hf,ha] with x hx hy
    intro v hv
    have ht : A (x,F.eval (x,v)) = v := coord_read (minor_ne_zero_of_active hx hy) v
    exact ⟨ht.symm ▸ (show v ∈ D (g x) from hv), by rw [ht]; rfl⟩
  have hπ := (F.measurePreserving_fst μ).quasiMeasurePreserving
  filter_upwards [hT,hπ.ae hf,hπ.ae ha,hπ.ae hr] with z hz hf' ha' hr'
  obtain ⟨hv,hw⟩ := hz
  rw [← hw]
  refine ⟨fun _ => frame_mem_of_mem_D hf' hv _, minor_ne_zero_of_mem_D (minor_ne_zero_of_active hf' ha') hv, ?_⟩
  intro w hw'
  refine ⟨combine_coeff hr' (fun j => frame_mem_of_mem_D hf' hv j)
    (minor_ne_zero_of_mem_D (minor_ne_zero_of_active hf' ha') hv) hw', ?_⟩
  exact abs_coeff_le_two_of_mem_D hr' hf' ha' hv hw'
theorem exists_frame_law (k : ℕ) (μ : Measure X) [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ P.rankSet k) :
    ∃ (ν : Measure (X × LabelFrame k)) (p : X → Pivot k),
      MeasurePreserving Prod.fst ν μ ∧ Measurable p ∧
      (∀ᵐ z ∂ν, Fits (cubeBall (P.H z.1)) (p z.1) z.2) ∧
      ∀ (b : X → X) (π : X → ℕ ≃ ℕ), MeasurePreserving b μ μ →
        (∀ i, Measurable (fun x => π x i)) →
        (∀ᵐ x ∂μ, ∀ w, w ∘ π x ∈ P.H (b x) ↔ w ∈ P.H x) →
        MeasurePreserving (fun z => (b z.1, reindex π z)) ν ν := by
  obtain ⟨p,hp,hact⟩ := P.exists_pivot k
  obtain ⟨g,hg,hA⟩ := P.exists_auerbach k
  let F := sampler hg
  have hf : ∀ᵐ x ∂μ, IsAuerbach (cubeBall (P.H x)) (g x) := hμ.mono hA
  refine ⟨μ ⊗ₘ F.kernel,p,F.measurePreserving_fst μ,hp,
    ae_fits P hg hp hf (hμ.mono fun _ hx => hx.2) (hμ.mono fun x hx => hact x hx.1),?_⟩
  exact fun _ π hb hπ he => preserving_sampler P hg hf hμ hb π hπ he
end FlexLaw3
