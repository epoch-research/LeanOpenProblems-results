import Submission.HNLocal.TraceSum

namespace HNLocal.Adapter
open Set MeasureTheory Trace

private def fit (L : ℝ → Finset Ink) (a b : Ink) (t : ℝ) :=
  a ∈ L t ∧ b ∈ L (t + step) ∧ a ∈ L (t + 2 * step) ∧ b ∈ L (t + 3 * step) ∧
    a ∈ L (t + 4 * step) ∧ b ∈ L (t + 5 * step)

private theorem fit_meas {L : ℝ → Finset Ink} (hm : ∀ i, MeasurableSet {t | i ∈ L t})
    (a b : Ink) : MeasurableSet {t | fit L a b t} := by
  have hf (i : Ink) (x : ℝ) : MeasurableSet {t | i ∈ L (t + x)} :=
    (hm i).preimage (measurable_id.add_const x)
  exact (hm a).inter <| (hf b _).inter <| (hf a _).inter <| (hf b _).inter <| (hf a _).inter (hf b _)

private theorem fit_step {L : ℝ → Finset Ink} (hL : Function.Periodic L (6 * step))
    (a b : Ink) (t : ℝ) : fit L a b (t + step) ↔ fit L b a t := by
  have h := hL t
  unfold fit
  ring_nf at h ⊢
  rw [h]
  tauto

private theorem either_fit {L : ℝ → Finset Ink} {a b : Ink} {t : ℝ} {w : Slot → Ink}
    (h : Word L t w) (hor : ∀ j, w j = a ∨ w j = b) : fit L a b t ∨ fit L b a t := by
  obtain ⟨hl, hw⟩ := h
  have hn (i : Slot) := hw i
  have h01 : w 0 ≠ w 1 := hn 0
  have h12 : w 1 ≠ w 2 := hn 1
  have h23 : w 2 ≠ w 3 := hn 2
  have h34 : w 3 ≠ w 4 := hn 3
  have h45 : w 4 ≠ w 5 := hn 4
  have hs (x y : Ink) (h0 : w 0 = x) (hy : ∀ j, w j = x ∨ w j = y) : fit L x y t := by
    have h1 := (hy 1).resolve_left (h0 ▸ h01.symm)
    have h2 := (hy 2).resolve_right (h1 ▸ h12.symm)
    have h3 := (hy 3).resolve_left (h2 ▸ h23.symm)
    have h4 := (hy 4).resolve_right (h3 ▸ h34.symm)
    have h5 := (hy 5).resolve_left (h4 ▸ h45.symm)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | simpa [h0] using hl 0
      | simpa [h1] using hl 1
      | simpa [h2] using hl 2
      | simpa [h3] using hl 3
      | simpa [h4] using hl 4
      | simpa [h5] using hl 5
  rcases hor 0 with ha | hb
  · exact Or.inl (hs _ _ ha hor)
  · exact Or.inr (hs _ _ hb fun j => (hor j).symm)

/-- From almost-everywhere proper two-label words produce a single measurable, coherent
alternating selector. On orbits admitting two choices, the alternating floor parity breaks ties. -/
theorem glue {L : ℝ → Finset Ink} (hm : ∀ i, MeasurableSet {t | i ∈ L t})
    (hL : Function.Periodic L (6 * step)) {a b : Ink}
    (hw : ∀ᵐ t : ℝ, ∃ w : Slot → Ink, Word L t w ∧ ∀ j, w j = a ∨ w j = b) :
    ∃ A : Set ℝ, MeasurableSet A ∧ (∀ᵐ t : ℝ, t + step ∈ A ↔ t ∉ A) ∧
      (∀ᵐ t : ℝ, t ∈ A → a ∈ L t) ∧ ∀ᵐ t : ℝ, t ∉ A → b ∈ L t := by
  let A := {t : ℝ | fit L a b t ∧ (¬fit L b a t ∨ Even ⌊t / step⌋)}
  have hmE : MeasurableSet {t : ℝ | Even ⌊t / step⌋} :=
    (MeasurableSet.of_discrete (s := {m : ℤ | Even m})).preimage (measurable_id.div_const step).floor
  refine ⟨A, (fit_meas hm a b).inter ((fit_meas hm b a).compl.union hmE),?_,?_,?_⟩
  · filter_upwards [hw] with t ⟨w,hww,hor⟩
    have h := either_fit hww hor
    have hpos : 0 < step := by unfold step; positivity
    have he : (t + step) / step = t / step + 1 := by rw [add_div,div_self hpos.ne']
    simp only [A,mem_ofPred_eq,fit_step hL,he,Int.floor_add_one,Int.even_add_one]
    tauto
  · exact ae_of_all _ (fun _ ht => ht.1.1)
  · filter_upwards [hw] with t ⟨w,hww,hor⟩ hn
    by_cases hba : fit L b a t
    · exact hba.1
    · exact (hn ⟨(either_fit hww hor).resolve_right hba,Or.inl hba⟩).elim
end HNLocal.Adapter

namespace HNLocal.Adapter
open Set MeasureTheory Trace

/-- The definitions are transparent to the corresponding HNSel definitions. -/
private def mask (A B : Set ℝ) := {z : ℂ | ∃ u ∈ A, ∃ v ∈ B, phase u + phase v = z}
private def proper (U : Set ℂ) (c : ℂ → Fin 3) :=
  ∀ ⦃x : ℂ⦄, x ∈ U → ∀ ⦃y : ℂ⦄, y ∈ U → ‖x - y‖ = 1 → c x ≠ c y

def Obstruction := ∀ (A : Set ℝ), MeasurableSet A → (∀ᵐ t : ℝ, t + step ∈ A ↔ t ∉ A) →
  ∀ {N : Set ℂ}, volume N = 0 → ∀ c : ℂ → Fin 3, ¬ proper (mask A Aᶜ \ N) c

/-- The finite selector obstruction on the opposite-phase mask, with one arbitrary planar null
set deleted, excludes every two-label almost-everywhere list trace at every fixed center. -/
theorem noAlt_of_selector (obs : Obstruction) {C : Ink → Set ℂ} (hC : Core C) (p : ℂ) :
    NoAlt (lists C p) := by
  classical
  intro a b hab hw
  have hper : Function.Periodic (lists C p) (6 * step) := by
    intro t
    have he : 6 * step = 2 * Real.pi := by unfold step; ring
    simp only [lists,he,phase_periodic t]
  obtain ⟨A,hm,hf,ha,hb⟩ := glue (measurableSet_mem_lists hC.meas p) hper hw
  have hpairs := ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ))).ae ha).and
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hb)
  have hn := phaseSum_image_null 0 (ae_iff.mp hpairs)
  let T : Finset Ink := ({a,b} : Finset Ink)ᶜ
  have hT : Fintype.card T = 3 := by rw [Fintype.card_coe]; dsimp only [T]; rw [Finset.card_compl]; simp [hab,Ink]
  let g := (Fintype.equivFinOfCardEq hT).symm
  let P := fun z : ℂ => ∃ j : Fin 3, p+z ∈ C (g j)
  have hgood : ∀ᵐ z : ℂ, z ∈ mask A Aᶜ → P z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn,
      (measurePreserving_add_left volume p).quasiMeasurePreserving.ae ((sum_avoid hC.meas p).and hC.cover)]
        with z hz ⟨hall,i,hi⟩ ⟨u,hu,v,hv,hz'⟩
    have hq : (u ∈ A → a ∈ lists C p u) ∧ (v ∉ A → b ∈ lists C p v) := by
      by_contra hbad
      exact hz ⟨(u,v),hbad,by simpa only [zero_add] using hz'⟩
    obtain ⟨h1,h2⟩ := hall u v (by rw [add_assoc,hz']) i hi
    have hia : i ≠ a := fun e => h1 (e ▸ hq.1 hu)
    have hib : i ≠ b := fun e => h2 (e ▸ hq.2 hv)
    have hit : i ∈ T := by simp [T,hia,hib]
    obtain ⟨j,hj⟩ := g.surjective ⟨i,hit⟩
    exact ⟨j,by simpa only [hj] using hi⟩
  let N := {z | ¬ (z ∈ mask A Aᶜ → P z)}
  have hN : volume N = 0 := ae_iff.mp hgood
  let c (z : ℂ) : Fin 3 := if h : P z then h.choose else 0
  have hc {z : ℂ} (hz : z ∈ mask A Aᶜ \ N) : p+z ∈ C (g (c z)) := by
    have H : P z := (not_not.mp hz.2) hz.1
    simpa only [c,dif_pos H] using H.choose_spec
  apply obs A hm hf hN c
  intro x hx y hy hxy heq
  have hy' : p+y ∈ C (g (c x)) := heq ▸ hc hy
  exact hC.indep _ _ (hc hx) _ hy' (by rw [dist_eq_norm,add_sub_add_left_eq_sub]; exact hxy)

end HNLocal.Adapter
#print axioms HNLocal.Adapter.noAlt_of_selector
