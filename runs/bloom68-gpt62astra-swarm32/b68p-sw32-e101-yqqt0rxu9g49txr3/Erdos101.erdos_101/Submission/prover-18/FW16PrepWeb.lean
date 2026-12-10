import Submission.FW16Leaf19

/-! # From a site-first Palm identity to the edge-first four-web profile law
-/

open MeasureTheory MeasureTheory.Measure Set Filter Function E101FourWebMollify
namespace FW16

private theorem diamond_open (M : ℝ) : IsOpen (webDiamond M) := isOpen_lt
  (by fun_prop : Continuous (fun z:E => |z.2| + M*|z.1|)) continuous_const

theorem ae_normal_diamond {m M : ℝ} (hm : |m| ≤ M) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioo (-1:ℝ) 1), p s) :
    ∀ᵐ z ∂volume.restrict (webDiamond M), p (normal m z) := by
  have hs : QuasiMeasurePreserving (fun z:E => (point (-m) z.2 z.1).2) volume (volume:Measure ℝ) :=
    quasiMeasurePreserving_snd.comp ((measurePreserving_point (-m)).comp measurePreserving_swap).quasiMeasurePreserving
  have he := hs.tendsto_ae.eventually ((ae_restrict_iff' measurableSet_Ioo).1 h)
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (diamond_open M).measurableSet] with z hz hzD
  have hzn : (point (-m) z.2 z.1).2 = normal m z := by simp [point, normal_apply, sub_eq_add_neg]
  rw [hzn] at hz
  apply hz
  change |z.2| + M*|z.1| < 1 at hzD
  apply abs_lt.mp
  calc |z.2-m*z.1| ≤ |z.2| + |m*z.1| := abs_sub _ _
    _ ≤ |z.2| + M*|z.1| := by rw [abs_mul]; gcongr
    _ < 1 := hzD

variable {A : Type*} [MeasurableSpace A]

def leafValue (m : A → ℝ) (U V : A×ℝ → ℝ) (a:A) (z:E) : ℝ :=
  z.1*U (a,normal (m a) z) + V (a,normal (m a) z)

noncomputable def interpField (m : A → ℝ) (U V : A×ℝ → ℝ) (z:E) (e:Fin 4 → A) : E :=
  let w := fun i => leafValue m U V (e i) z
  let p := (m (e 1)-m (e 0))⁻¹ * (w 0-w 1)
  (p,w 0 + m (e 0)*p)

private theorem measurable_leaf {m : A → ℝ} {U V : A×ℝ → ℝ}
    (hm : Measurable m) (hU : Measurable U) (hV : Measurable V) {T : Type*} [MeasurableSpace T]
    {a:T→A} {z:T→E} (ha:Measurable a) (hz:Measurable z) : Measurable fun t => leafValue m U V (a t) (z t) := by
  have hc := hz.snd.sub ((hm.comp ha).mul hz.fst)
  exact (hz.fst.mul (hU.comp (ha.prodMk hc))).add (hV.comp (ha.prodMk hc))

theorem measurable_interpField {m : A → ℝ} {U V : A×ℝ → ℝ}
    (hm : Measurable m) (hU : Measurable U) (hV : Measurable V) :
    Measurable (uncurry (interpField m U V)) := by
  have he (i : Fin 4) : Measurable (fun w : E×(Fin 4 → A) => w.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hL (i : Fin 4) := measurable_leaf hm hU hV (he i) measurable_fst
  let p (w : E×(Fin 4 → A)) := (interpField m U V w.1 w.2).1
  have hp : Measurable p := (((hm.comp (he 1)).sub (hm.comp (he 0))).inv).mul ((hL 0).sub (hL 1))
  exact hp.prodMk ((hL 0).add ((hm.comp (he 0)).mul hp))

omit [MeasurableSpace A] in
private theorem interpField_eq {m : A → ℝ} {U V : A×ℝ → ℝ} {z:E} {e : Fin 4 → A}
    (h : m (e 1) ≠ m (e 0)) {p q : ℝ} (hp : ∀ i, leafValue m U V (e i) z = q - m (e i)*p) :
    interpField m U V z e = (p,q) := by
  have h0 := sub_ne_zero.mpr h
  have hh : (m (e 1)-m (e 0))⁻¹ * (leafValue m U V (e 0) z - leafValue m U V (e 1) z) = p := by
    rw [hp 0,hp 1]; field_simp; ring
  change (_,leafValue m U V (e 0) z + _*_) = _
  rw [hh,hp 0]; congr 1; ring

private theorem leaf_locallyIntegrableOn {m : A→ℝ} {U V : A×ℝ → ℝ} (hm : Measurable m)
    (hU : Measurable U) (hV : Measurable V) (a:A) {M C:ℝ} (hb : |m a|≤M)
    (hC : ∀ᵐ s ∂volume.restrict (Ioo (-1:ℝ) 1), |U (a,s)|≤C ∧ |V (a,s)|≤C) :
    LocallyIntegrableOn (leafValue m U V a) (webDiamond M) volume := by
  refine (locallyIntegrableOn_iff (diamond_open M).isLocallyClosed).2 fun K hKΩ hK => ?_
  have hlim : IntegrableOn (fun z:E => |z.1| * C + C) K volume := ContinuousOn.integrableOn_compact hK (by fun_prop)
  apply hlim.mono' (measurable_leaf hm hU hV (a:=fun _:E => a) measurable_const measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ (ae_normal_diamond hb hC)] with z hz
  calc ‖leafValue m U V a z‖ ≤ |z.1*U (a,normal (m a) z)|+|V (a,normal (m a) z)| := abs_add_le ..
    _ ≤ |z.1| * C + C := by rw [abs_mul]; gcongr; exacts [hz.1,hz.2]

theorem fourWebLaw_of_site {ν : Measure A} {Λ : Measure (Fin 4 → A)} [SFinite Λ]
    {m : A → ℝ} {U V : A×ℝ → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hm : Measurable m) (hU : Measurable U) (hV : Measurable V)
    (hslope : ∀ᵐ a ∂ν, |m a|≤M)
    (hbound : ∀ᵐ w ∂ν.prod (volume.restrict (Ioo (-1:ℝ) 1)), |U w| ≤ C ∧ |V w| ≤ C)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ ν)
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => m (e i))
    (hsite : ∀ᵐ z ∂volume.restrict (webDiamond M), ∀ᵐ e ∂Λ, ∃ p q:ℝ, ∀ i,
      leafValue m U V (e i) z = q - m (e i)*p) :
    ∀ᵐ e ∂Λ, ∃ d:PCoeff, ∀ᵐ s ∂volume.restrict (Ioo (-1:ℝ) 1), ∀ i,
      U (e i,s) = projSlope d (m (e i)) s ∧ V (e i,s) = projIntercept d (m (e i)) s := by
  have atag := Measure.ae_ae_of_ae_prod hbound
  have htag (i : Fin 4) : ∀ᵐ e ∂Λ, |m (e i)|≤M ∧ ∀ᵐ s ∂volume.restrict (Ioo (-1:ℝ) 1),
      |U (e i,s)|≤C ∧ |V (e i,s)|≤C :=
    ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hslope.and atag).filter_mono (hslot i).ae_le)
  let Atest (z:E) (e:Fin 4→A) := ∀i, let v:=interpField m U V z e
    v.2 - m (e i) * v.1 = leafValue m U V (e i) z
  have htestM : MeasurableSet {ze : E×(Fin 4→A) | Atest ze.1 ze.2} := by
    simp only [Atest, ofPred_forall]
    exact MeasurableSet.iInter fun i : Fin 4 =>
      have he : Measurable fun ze : E×(Fin 4→A) => ze.2 i := (measurable_pi_apply i).comp measurable_snd
      have hg := measurable_interpField hm hU hV
      measurableSet_eq_fun (hg.snd.sub ((hm.comp he).mul hg.fst)) (measurable_leaf hm hU hV he measurable_fst)
  have htest : ∀ᵐ e ∂Λ, ∀ᵐ z ∂volume.restrict (webDiamond M), Atest z e := by
    apply (Measure.ae_ae_comm htestM).1
    filter_upwards [hsite] with z hz
    filter_upwards [hinj,hz] with e hi h
    obtain ⟨p,q,hpq⟩ := h
    have hh := interpField_eq (hi.ne (show (1:Fin 4) ≠ 0 by decide)) hpq
    intro i; dsimp only; rw [hh]; exact (hpq i).symm
  filter_upwards [htest,hinj,ae_all_iff.2 htag] with e h hI hB
  let w (i:Fin 4) := leafValue m U V (e i)
  let P := fun z:E => (interpField m U V z e).1
  let Q := fun z:E => (interpField m U V z e).2
  have hw (i:Fin 4) : LocallyIntegrableOn (w i) (webDiamond M) volume :=
    leaf_locallyIntegrableOn hm hU hV _ (hB i).1 (hB i).2
  have hP : LocallyIntegrableOn P (webDiamond M) volume := ((hw 0).sub (hw 1)).smul (_:ℝ)
  have hQ : LocallyIntegrableOn Q (webDiamond M) volume := (hw 0).add (hP.smul (_:ℝ))
  obtain ⟨d,_,hd⟩ := ae_proj_four_web_diamond hM hP hQ hI
    (U:=fun i s => U (e i,s)) (V:=fun i s => V (e i,s)) (fun i => h.mono (fun z hz => hz i))
  exact ⟨d,hd⟩
end FW16
