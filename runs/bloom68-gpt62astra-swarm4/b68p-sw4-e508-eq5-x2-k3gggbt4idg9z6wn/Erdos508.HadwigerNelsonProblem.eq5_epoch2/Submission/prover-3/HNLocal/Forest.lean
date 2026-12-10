import Submission.HNLocal.Cycles
import Submission.HNLocal.WordCycle
import Submission.HNLocal.Stencil

namespace HNLocal
set_option linter.unusedSimpArgs false
open Set MeasureTheory Filter Metric Complex Trace
open scoped Topology ENNReal

/-- Every endpoint of a local omission edge is itself an omittable label. -/
theorem active_of_adj {C : Ink → Set ℂ} {p : ℂ} {i j : Ink} (h : (graph C p).Adj i j) : Active C p i := by
  intro r hr δ hδ
  apply lt_of_lt_of_le (h.2 r hr δ hδ) (measure_mono _)
  intro x hx
  exact ⟨hx.1,(lt_of_le_of_lt (le_add_of_nonneg_right (mass_nonneg (C j) x)) hx.2)⟩

private theorem omit_point {L : ℝ → Finset Ink} {i j : Ink} (ho : CanOmit L {i,j}) :
    ∀ᵐ t : ℝ, ∃ k ∈ L t, k ≠ i ∧ k ≠ j := by
  filter_upwards [ho] with t ⟨w,hw,hw'⟩
  exact ⟨w 0, by simpa using hw.1 0, by simpa using hw' 0⟩

private theorem two_parts {s : Finset Ink} {a b c d z : Ink} (hcard : s.card ≤ 2)
    (hcov : ∀ i : Ink, i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=z)
    (hab : a≠b) (had : a≠d) (hcb : c≠b) (hcd : c≠d)
    (ho : ∀ x, (x=a ∨ x=c) → ∀ y, (y=b ∨ y=d) → ∃ k ∈ s, k≠x ∧ k≠y)
    (hz : z ∉ s) : (a∈s ∧ c∈s) ∨ (b∈s ∧ d∈s) := by
  by_cases h : ∃ x ∈ s, x=a ∨ x=c
  · obtain ⟨x,hxs,hx⟩ := h
    have hn (y : Ink) (hy : y=b ∨ y=d) : y ∉ s := by
      intro hys
      have hxy : x ≠ y := by rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption
      obtain ⟨k,hks,hk⟩ := ho x hx y hy
      exact (not_le_of_gt (Finset.two_lt_card_iff.mpr ⟨k,x,y,hks,hxs,hys,hk.1,hk.2,hxy⟩)) hcard
    obtain ⟨u,hu,hu'⟩ := ho c (.inr rfl) b (.inl rfl)
    obtain ⟨v,hv,hv'⟩ := ho a (.inl rfl) b (.inl rfl)
    have hb := hn _ (.inl rfl); have hd := hn _ (.inr rfl)
    exact .inl ⟨by rcases hcov u with rfl|rfl|rfl|rfl|rfl <;> solve | assumption | tauto,
      by rcases hcov v with rfl|rfl|rfl|rfl|rfl <;> solve | assumption | tauto⟩
  · obtain ⟨u,hu,hu'⟩ := ho a (.inl rfl) d (.inr rfl)
    obtain ⟨v,hv,hv'⟩ := ho a (.inl rfl) b (.inl rfl)
    have ha : a ∉ s := fun hs => h ⟨a,hs,.inl rfl⟩
    have hc : c ∉ s := fun hs => h ⟨c,hs,.inr rfl⟩
    exact .inr ⟨by rcases hcov u with rfl|rfl|rfl|rfl|rfl <;> solve | assumption | tauto,
      by rcases hcov v with rfl|rfl|rfl|rfl|rfl <;> solve | assumption | tauto⟩

/-- The cyclic square's two pairs, and the inactive fifth label, define three angular types. -/
private theorem no_four_cycle {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    (p : ℂ) (a b c d : Ink) (hac : a≠c) (hbd : b≠d) :
    ¬ ((graph C p).Adj a b ∧ (graph C p).Adj b c ∧ (graph C p).Adj c d ∧ (graph C p).Adj d a) := by
  classical
  rintro ⟨eab,ebc,ecd,eda⟩
  obtain ⟨z,hz⟩ := not_forall.mp (stencil_inactive hC hno p)
  have hA := active_of_adj eab; have hB := active_of_adj ebc
  have hC' := active_of_adj ecd; have hD := active_of_adj eda
  have haz : a≠z := fun h => hz (h ▸ hA); have hbz : b≠z := fun h => hz (h ▸ hB)
  have hcz : c≠z := fun h => hz (h ▸ hC'); have hdz : d≠z := fun h => hz (h ▸ hD)
  have hab := eab.ne; have hbc := ebc.ne; have hcd := ecd.ne; have hda := eda.ne
  have he : ({a,b,c,d,z} : Finset Ink) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Ink,hab,hac,Ne.symm hda,haz,hbc,hbd,hbz,hcd,hcz,hdz]
  have hc (i : Ink) : i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=z := by
    have hi := Finset.mem_univ i; rw [←he] at hi; simpa using hi
  have hact {i : Ink} (h : i ≠ z) : Active C p i := by
    rcases hc i with rfl|rfl|rfl|rfl|rfl <;> solve | assumption | contradiction
  let L := lists C p
  let T (t : ℝ) : Fin 3 := if z∈L t then 2 else if a∈L t then 0 else 1
  let pick (j : Fin 3) : Ink := if j=2 then z else if j=0 then a else b
  have hTm : Measurable T := Measurable.ite (measurableSet_mem_lists hC.meas p z) measurable_const
    (Measurable.ite (measurableSet_mem_lists hC.meas p a) measurable_const measurable_const)
  have hper : Function.Periodic T period := fun t => by simp only [T,L,lists,phase_periodic t]
  have hlist := trace_lists hC hno p
  have hom {i j : Ink} (hx : (graph C p).Adj i j) := omit_point (trace_omit_edge hC hx)
  have hparts : ∀ᵐ t : ℝ, (T t=0 → a∈L t ∧ c∈L t) ∧
      (T t=1 → b∈L t ∧ d∈L t) ∧ (T t=2 → z∈L t) ∧ Expose L (Active C p) t (pick (T t)) := by
    filter_upwards [hlist,hom eab,hom eda.symm,hom ebc.symm,hom ecd] with t ht h00 h01 h10 h11
    have h (x) (hx : x=a ∨ x=c) (y) (hy : y=b ∨ y=d) : ∃ k∈L t, k≠x ∧ k≠y := by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h01 : (0:Fin 3) ≠ 1 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    by_cases hzt : z∈L t
    · simp [T,hzt,pick,h02,h02.symm,h01,h01.symm,h12,h12.symm]
      exact ⟨hzt,fun j _ hne => hact hne⟩
    have hps := two_parts ht.2 hc hab hda.symm hbc.symm hcd h hzt
    have h_ex {i : Ink} (hi : i∈L t) : Expose L (Active C p) t i :=
      ⟨hi,fun j hj _ => hact (fun hjz => hzt (hjz ▸ hj))⟩
    by_cases hat : a∈L t
    · have hbot (hs : b∈L t ∧ d∈L t) : False := by
        apply (not_le_of_gt (Finset.two_lt_card_iff.mpr ⟨a,b,d,hat,hs.1,hs.2,hab,hda.symm,hbd⟩)) ht.2
      have ha := hps.resolve_right hbot
      simp [T,hzt,hat,pick,h02,h02.symm,h01,h01.symm,h12,h12.symm,ha.2,h_ex hat]
      exact ha.2
    · have hb := hps.resolve_left (fun hs => hat hs.1)
      simp [T,hzt,hat,pick,h02,h02.symm,h01,h01.symm,h12,h12.symm,hb.1,hb.2,h_ex hb.1]
      exact hb
  have hadj : ∀ᵐ t : ℝ, T t ≠ T (t+step) := by
    filter_upwards [trace_expose hC hno p,hparts,
      (measurePreserving_add_right (volume:Measure ℝ) step).quasiMeasurePreserving.ae hparts]
      with t ht h0 h1 heq
    exact ht (pick (T t)) h0.2.2.2 (heq ▸ h1.2.2.2)
  have hcov0 : ∀ᵐ t : ℝ, T t=0 ∨ T t=1 ∨ T t=2  := by
    have h : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    exact ae_of_all _ (fun t => h (T t))
  have hcov1 := hcov0.mono (fun t (h : T t=0 ∨ T t=1 ∨ T t=2) => show T t=1 ∨ T t=0 ∨ T t=2 by tauto)
  have hPosA := Square.positive_type (hno p) hbz hper hcov0 hadj
    (hparts.mono (fun t ht h => (ht.2.1 h).1)) (hparts.mono (fun t ht => ht.2.2.1))
  have hPosB := Square.positive_type (hno p) haz hper hcov1 hadj
    (hparts.mono (fun t ht h => (ht.1 h).1)) (hparts.mono (fun t ht => ht.2.2.1))
  have hs : Square.SumOn p {t|T t=0} {t|T t=1} (C z) := by
    filter_upwards [phaseSum_qmp p |>.ae hC.cover, pair_avoid hC.meas p,
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ))).ae hparts,
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hparts]
      with u ⟨i,hi⟩ hpair hpt hqt hTl hTr
    obtain ⟨ha,hc'⟩ := hpt.1 hTl; obtain ⟨hb,hd⟩ := hqt.2.1 hTr
    obtain ⟨hn1,hn2⟩ := hpair i hi
    have hiz : i=z := by rcases hc i with rfl|rfl|rfl|rfl|hx <;> solve | assumption | contradiction
    exact hiz ▸ hi
  exact word_cycle_false hTm hper hadj (Square.gaps_of_inactive hC hz
    (measurableSet_eq_fun hTm measurable_const) (measurableSet_eq_fun hTm measurable_const) hs hPosA hPosB)

/-- In a proper measurable five-color core with no two-color selector at any root,
all the simultaneous nearby-omission graphs are forests. -/
theorem forest {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    (p : ℂ) : (graph C p).IsAcyclic := by
  obtain ⟨z,hz⟩ := not_forall.mp (stencil_inactive hC hno p)
  exact acyclic_of_cases (graph C p) ⟨z,fun _ h => hz (active_of_adj h)⟩
    (no_triangle hC hno p) (no_four_cycle hC hno p)

end HNLocal
#print axioms HNLocal.forest
