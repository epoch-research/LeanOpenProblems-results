import Submission.PerSiteCov16

/-! # Assembly of four separately disintegrated tagged velocity laws
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Set Erdos101.FlexCollapse Erdos101.PairCross
open scoped ProbabilityTheory BigOperators
namespace FW16.LaneCov
open FW16.PerSiteCov E101FourWebMollify E101FlexProfile E101FlexCoeffs

variable {W B : Type*} [MeasurableSpace W] [MeasurableSpace B]

theorem exists_glue_kernels {J : Type*} [Fintype J] [Nonempty B]
    {A : J → Type*} [∀ j, MeasurableSpace (A j)] (f : (j:J) → A j → W)
    (hf : ∀ j, MeasurableEmbedding (f j)) (hd : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b)
    (κ : (j:J) → Kernel (A j) B) [∀ j, IsMarkovKernel (κ j)] :
    ∃ K : Kernel W B, IsMarkovKernel K ∧ ∀ j a, K (f j a) = κ j a := by
  classical
  suffices ∀ t : Finset J, ∃ K : Kernel W B, IsMarkovKernel K ∧ ∀ j ∈ t, ∀ a, K (f j a) = κ j a by
    obtain ⟨K,hK,h⟩ := this Finset.univ
    exact ⟨K,hK,fun j => h j (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨Kernel.deterministic (fun _ => Classical.ofNonempty) measurable_const,inferInstance,by simp⟩
  | insert i t hit ih =>
    obtain ⟨K,hK,h⟩ := ih
    let F : Kernel W B := ⟨Function.extend (f i) (κ i) K, (hf i).measurable_extend (κ i).measurable K.measurable⟩
    have hF (w:W) : IsProbabilityMeasure (F w) := by
      change IsProbabilityMeasure (Function.extend (f i) (κ i) K w)
      by_cases hx : ∃ a, f i a = w
      · obtain ⟨a,rfl⟩ := hx; rw [(hf i).injective.extend_apply]; infer_instance
      · rw [Function.extend_apply' _ _ _ hx]; infer_instance
    refine ⟨F,⟨hF⟩,?_⟩
    intro j hj a
    rcases Finset.mem_insert.mp hj with rfl|ht
    · exact (hf j).injective.extend_apply _ _ _
    · change Function.extend (f i) (κ i) K (f j a) = _
      rw [Function.extend_apply' _ _ _ (by rintro ⟨b,hb⟩; exact hd i j (fun e => hit (e ▸ ht)) b a hb)]
      exact h j ht a

structure Table (A : Fin 4 → Type*) [∀ j, MeasurableSpace (A j)]
    (T ι : Type*) [MeasurableSpace T] where
  tag : (j : Fin 4) → A j → T
  emb : ∀ j, MeasurableEmbedding (tag j)
  apart : ∀ i j, i ≠ j → ∀ a b, tag i a ≠ tag j b
  μ : (j : Fin 4) → Measure (A j)
  finite : ∀ j, IsFiniteMeasure (μ j)
  live : ∀ j, NeZero (μ j)
  m : T → ℝ
  hm : Measurable m
  row : T → ι → ℝ
  hr : ∀ i, Measurable (fun t => row t i)
  M : ℝ
  mnonneg : 0 ≤ M
  bounded : ∀ j a, |m (tag j a)| ≤ M
  sep : ∀ i j : Fin 2, ∀ a b, m (tag (i.castAdd 2) a) ≠ m (tag (j.natAdd 2) b)

variable {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] {T ι : Type*} [MeasurableSpace T]

namespace Table
attribute [instance] finite live

def unary (L : Table A T ι) := Measure.sum (fun j => (L.μ j).map (L.tag j))
def groupLaw (L : Table A T ι) (j : Fin 2 → Fin 4) := Measure.sum (fun i => (L.μ (j i)).map (L.tag (j i)))

instance (L : Table A T ι) : IsFiniteMeasure L.unary := by unfold unary; infer_instance
instance (L : Table A T ι) (j : Fin 2 → Fin 4) : IsFiniteMeasure (L.groupLaw j) := by unfold groupLaw; infer_instance

theorem ae_unary_iff (L : Table A T ι) {p : T → Prop} :
    (∀ᵐ a ∂L.unary, p a) ↔ ∀ j, ∀ᵐ b ∂L.μ j, p (L.tag j b) := by
  simp only [unary,Measure.ae_sum_iff,(L.emb _).ae_map_iff]

theorem ae_prod_groups_iff (L : Table A T ι) (l r : Fin 2 → Fin 4) {p : T×T → Prop} :
    (∀ᵐ x ∂(L.groupLaw l).prod (L.groupLaw r), p x) ↔ ∀ i j, ∀ᵐ t ∂(L.μ (l i)).prod (L.μ (r j)),
      p (L.tag (l i) t.1,L.tag (r j) t.2) := by
  rw [groupLaw,groupLaw,Measure.prod_sum,Measure.ae_sum_iff,Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Measure.map_prod_map _ _ (L.emb _).measurable (L.emb _).measurable]
  exact ((L.emb _).prodMap (L.emb _)).ae_map_iff

variable [Fintype ι]


def PairTest (L : Table A T ι) (κ : (j : Fin 4) → Kernel (A j × ℝ) B) (u v : B → ℝ)
    (z : E) (P : Measure (ι → ℝ)) (i j : Fin 4) :=
  sharedScores (jacLaw (L.μ i) (L.μ j) (L.m ∘ L.tag i) (L.m ∘ L.tag j)) P
    (L.row ∘ L.tag i) (L.row ∘ L.tag j) id =
    ((crossKernel (L.μ i) (L.μ j) (L.m ∘ L.tag i) (L.m ∘ L.tag j)
      (L.hm.comp (L.emb i).measurable) (L.hm.comp (L.emb j).measurable) (κ i) (κ j)) z).map
      (Prod.map id (Prod.map (fun k => z.1*u k+v k) (fun k => z.1*u k+v k)))

private theorem pair_disintegration (L : Table A T ι) (κ : (j : Fin 4) → Kernel (A j × ℝ) B)
    [∀ j, IsMarkovKernel (κ j)] {u v : B → ℝ} (hu : Measurable u) (hv : Measurable v)
    (z : E) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {i j : Fin 4}
    (sep : ∀ a b, L.m (L.tag i a) ≠ L.m (L.tag j b)) (h : L.PairTest κ u v z P i j) :
    ∀ᵐ t ∂(L.μ i).prod (L.μ j), let x := (L.row (L.tag i t.1)); let y := (L.row (L.tag j t.2))
      let K := atSite (κ i) _ (L.hm.comp (L.emb i).measurable) z
      let V := atSite (κ j) _ (L.hm.comp (L.emb j).measurable) z
      let w := fun k => z.1*u k + v k
      IndepFun (score x id) (score y id) P ∧ (K t.1).map w = P.map (score x id) ∧
        (V t.2).map w = P.map (score y id) := by
  let J := jacLaw (L.μ i) (L.μ j) (L.m ∘ L.tag i) (L.m ∘ L.tag j)
  let m := L.m ∘ L.tag i
  let n := L.m ∘ L.tag j
  have hm := L.hm.comp (L.emb i).measurable
  have hn := L.hm.comp (L.emb j).measurable
  let w := fun k => z.1*u k+v k
  have hw : Measurable w := (measurable_const.mul hu).add hv
  let K := atSite (κ i) m hm z
  let V := atSite (κ j) n hn z
  have : IsFiniteMeasure J := isFinite_jacLaw _ _ m n (C:=L.M+L.M) (fun a b =>
    (abs_sub _ _).trans (add_le_add (L.bounded i a) (L.bounded j b)))
  let F (p : (A i × A j) × (ι → ℝ)) :=
    (score (L.row (L.tag i p.1.1)) id p.2, score (L.row (L.tag j p.1.2)) id p.2)
  have hF : Measurable F := by
    apply Measurable.prodMk <;> apply Finset.measurable_fun_sum <;> intro k _
    · exact ((L.hr k).comp ((L.emb i).measurable.comp measurable_fst.fst)).mul ((measurable_pi_apply k).comp measurable_snd)
    · exact ((L.hr k).comp ((L.emb j).measurable.comp measurable_fst.snd)).mul ((measurable_pi_apply k).comp measurable_snd)
  have hh : J.compProd (scoreLaw P F hF) = J.compProd ((K.map w).parallelComp (V.map w)) :=
    ((compProd_scoreLaw J P F hF).trans h).trans (map_crossKernel_scores _ _ m n hm hn _ _ z hw hw)
  have hcond := (prod_ac_jacLaw (L.μ i) (L.μ j) m n hm hn sep).ae_le (Kernel.ae_eq_of_compProd_eq hh)
  filter_upwards [hcond] with t ht
  have hpair : P.map (fun c => F (t,c)) = ((K t.1).map w).prod ((V t.2).map w) := by
    change P.map _ = _ at ht
    simpa only [Kernel.parallelComp_apply,Kernel.map_apply _ hw] using ht
  have hmF : Measurable (fun c => F (t,c)) := hF.comp measurable_prodMk_left
  have hf := congrArg (Measure.map Prod.fst) hpair
  have hs := congrArg (Measure.map Prod.snd) hpair
  have : IsProbabilityMeasure ((K t.1).map w) := Measure.isProbabilityMeasure_map hw.aemeasurable
  have : IsProbabilityMeasure ((V t.2).map w) := Measure.isProbabilityMeasure_map hw.aemeasurable
  simp only [Measure.map_map measurable_fst hmF,Measure.map_map measurable_snd hmF,
    Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul] at hf hs
  refine ⟨?_,hf.symm,hs.symm⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map hmF.fst.aemeasurable hmF.snd.aemeasurable).2
  exact hpair.trans (by rw [← hf,← hs]; rfl)

theorem site_form (L : Table A T ι) (κ : (j : Fin 4) → Kernel (A j × ℝ) B)
    [∀ j, IsMarkovKernel (κ j)] {u v : B → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hl : AESpans (L.groupLaw (Fin.castAdd 2)) L.row) (hr : AESpans (L.groupLaw (Fin.natAdd 2)) L.row)
    (z : E) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hP : ∀ i, MemLp (fun c => c i) 2 P)
    (hp : ∀ i j : Fin 2, L.PairTest κ u v z P (i.castAdd 2) (j.natAdd 2)) :
    ∃ F : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ j, ∀ᵐ a ∂L.μ j, ∀ᵐ k ∂κ j (a,normal (L.m (L.tag j a)) z),
        z.1*u k+v k = F (L.row (L.tag j a)) := by
  have h (i j : Fin 2) := L.pair_disintegration κ hu hv z P (L.sep i j) (hp i j)
  have hi : ∀ᵐ t ∂(L.groupLaw (Fin.castAdd 2)).prod (L.groupLaw (Fin.natAdd 2)),
      IndepFun (score (L.row t.1) id) (score (L.row t.2) id) P :=
    (L.ae_prod_groups_iff _ _).2 fun i j => (h i j).mono fun _ hx => hx.1
  let d : ι → ℝ := fun i => ∫ c, c i ∂P
  have hc : ∀ᵐ c ∂P, c=d := ae_eq_mean_of_indep_scores hl hr hP hi
  let w := fun k => z.1*u k+v k
  have hw : Measurable w := (measurable_const.mul hu).add hv
  let F := coeffForm (LinearMap.id : (ι→ℝ) →ₗ[ℝ] (ι→ℝ)) d
  have hj (r : ι → ℝ) (ν : Measure B) (hmap : ν.map w = P.map (score r id)) : ∀ᵐ b ∂ν, w b = F r := by
    have hs : score r id =ᵐ[P] fun _ => F r := hc.mono (by intro c hcd; rw [hcd]; rfl)
    apply ae_of_ae_map (p:=fun r' => r'=F r) hw.aemeasurable
    rw [hmap,Measure.map_congr hs,Measure.map_const,measure_univ,one_smul,ae_dirac_eq]
    rfl
  refine ⟨F,fun j => Fin.addCases (m:=2) (n:=2) (motive:=fun j => ∀ᵐ a ∂L.μ j, ∀ᵐ k ∂κ j (a,normal (L.m (L.tag j a)) z), w k = F (L.row (L.tag j a))) ?_ ?_ j⟩
  · intro i
    filter_upwards [Measure.ae_ae_of_ae_prod (h i 0)] with a ha
    exact hj _ _ ha.exists.choose_spec.2.1
  · intro j
    filter_upwards [(Measure.ae_ae_of_ae_prod (h 0 j)).exists.choose_spec] with b hb
    exact hj _ _ hb.2.2

theorem joint_mode_four_lanes (L : Table A T ι) [Nonempty B]
    (κ : (j : Fin 4) → Kernel (A j × ℝ) B) [∀ j, IsMarkovKernel (κ j)]
    {u v : B → ℝ} {C : ℝ} (hu : Measurable u) (hv : Measurable v)
    (ub : ∀ k, |u k| ≤ C) (vb : ∀ k, |v k| ≤ C)
    (hl : AESpans (L.groupLaw (Fin.castAdd 2)) L.row) (hr : AESpans (L.groupLaw (Fin.natAdd 2)) L.row)
    {Λ : Measure (Fin 4 → T)} [SFinite Λ] (frame : IntrinsicFrame L.unary Λ L.m L.row)
    (haf : ∀ᵐ e ∂Λ, ∃ x y : ι→ℝ, ∀ i, L.row (e i) = x + L.m (e i) • y)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ L.unary)
    (hcover : L.unary ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)))
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => L.m (e i))
    (h : ∀ᵐ z ∂volume.restrict (webDiamond L.M), ∃ P : Measure (ι → ℝ), IsProbabilityMeasure P ∧
      (∀ i, MemLp (fun c => c i) 2 P) ∧ ∀ i j : Fin 2, L.PairTest κ u v z P (i.castAdd 2) (j.natAdd 2)) :
    ∃ θ : FlexResidual.Coeff (ι → ℝ), ∀ j, ∀ᵐ a ∂L.μ j, ∀ᵐ s ∂band, ∀ᵐ k ∂κ j (a,s),
      (u k,v k) = FlexResidual.projectiveAt (L.m (L.tag j a)) (L.row (L.tag j a)) s θ := by
  obtain ⟨K,hK,hg⟩ := exists_glue_kernels (B:=B) (fun j => Prod.map (L.tag j) (@id ℝ))
    (fun j => (L.emb j).prodMap MeasurableEmbedding.id)
    (fun i j hij a b hab => L.apart i j hij a.1 b.1 (congrArg Prod.fst hab)) κ
  have hfix (j : Fin 4) (a:A j) (s:ℝ) : K (L.tag j a,s) = κ j (a,s) := hg j (a,s)
  have sites : ∀ᵐ z ∂volume.restrict (webDiamond L.M), ∃ F : (ι→ℝ) →ₗ[ℝ] ℝ,
      ∀ᵐ a ∂L.unary, ∀ᵐ k ∂K (a,normal (L.m a) z), z.1*u k+v k = F (L.row a) := by
    filter_upwards [h] with z hz
    obtain ⟨P,hP,h2,htest⟩ := hz
    obtain ⟨F,hF⟩ := L.site_form κ hu hv hl hr z P h2 htest
    exact ⟨F,L.ae_unary_iff.2 fun j => by simpa only [hfix] using (hF j)⟩
  have hs : ∀ᵐ a ∂L.unary, |L.m a| ≤ L.M := L.ae_unary_iff.2 fun j => ae_of_all _ (L.bounded j)
  obtain ⟨θ,hθ⟩ := projected_to_joint_mode K L.mnonneg L.hm hs frame haf hslot hcover hinj hu hv ub vb sites
  exact ⟨θ,fun j => by simpa only [hfix] using (L.ae_unary_iff.1 hθ j)⟩

end Table
end FW16.LaneCov
