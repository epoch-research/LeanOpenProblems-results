import Submission.FramePhysical16

/-! # The actual calibrated four-lane input for the intrinsic frame side
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter
open E101FrameRoster E101FlexProfile E101LaneField1 E101Calibrated1 E101GlobalBands1
namespace FW16.FramePhysical
open Erdos101.Ordinary29

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

theorem measurable_quartet (D : Layout Ω) (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g) (e : ℕ) :
    Measurable (quartet D g · e) := by
  apply measurable_pi_iff.mpr; intro j
  have h : Measurable (uncurry fun (i : ℕ) (x : Ω) => atom D g x i) :=
    measurable_from_prod_countable_right fun i => (D.hm i).prodMk ((measurable_pi_apply i).comp hg)
  exact h.comp ((D.hedge e j).prodMk measurable_id)

def allRoster (D : Layout Ω) (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g) : UnitRoster Ω (Fin 4 → Atom k) ℕ where
  tag e x := quartet D g x e
  cell e := {x | e ∈ D.event x}
  htag := measurable_quartet D g hg
  hcell := D.hevent

abbrev allEvents (D : Layout Ω) (P : Measure Ω) (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g) := (allRoster D g hg).law P

instance instSFinite_allEvents (D : Layout Ω) (P : Measure Ω) [IsFiniteMeasure P] (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g) :
    SFinite (allEvents D P g hg) := by unfold allEvents UnitRoster.law; infer_instance

theorem reads_allEvents (D : Layout Ω) (P : Measure Ω) (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g) :
    Reads P D.event (quartet D g) (allEvents D P g hg) := fun _ h => (allRoster D g hg).ae_law_cell P h


def LanesRead {A : Fin 4 → Type*} [∀ j, MeasurableSpace (A j)] (D : Layout Ω) (P : Measure Ω)
    (f : (j:Fin 4) → Ω → ℕ → A j) (μ : (j:Fin 4) → Measure (A j)) : Prop :=
  ∀ j (q : A j → Prop), MeasurableSet {a | q a} →
    ((∀ᵐ a ∂μ j, q a) ↔ ∀ᵐ x ∂P, ∀ i ∈ D.line x, D.slot x i=j → q (f j x i))

variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
    {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel v P}
    {F : BoundedFrame3.Frame O.layout P k} {p : Palette} {S : Domain O}

abbrev readTag (S : Domain O) (F : BoundedFrame3.Frame O.layout P k) (p : Palette) := view S.model.layout p (S.frame F).rows
abbrev unbox (μ : (j:Fin 4) → Measure (Tag p k j)) := Measure.sum fun j => (μ j).map forget

theorem calibrated_reads (C : Controller F p S) {μ : (j:Fin 4) → Measure (Tag p k j)}
    (hl : LanesRead S.model.layout S.law (readTag S F p) μ) :
    Reads S.law S.model.layout.line (atom S.model.layout (S.frame F).rows) (unbox μ) := by
  intro q hq
  have htest (j : Fin 4) : (∀ᵐ a ∂(μ j).map forget, q a) ↔
      ∀ᵐ x ∂S.law, ∀ i ∈ S.model.layout.line x, S.model.layout.slot x i = j → q (forget (readTag S F p j x i)) :=
    (ae_map_iff continuous_forget.measurable.aemeasurable hq).trans (hl j _ (hq.preimage continuous_forget.measurable))
  rw [unbox,Measure.ae_sum_iff]; simp_rw [htest]
  constructor
  · intro h
    filter_upwards [ae_all_iff.2 h] with x hx i hi
    have hi' := hx _ i hi rfl
    simpa only [readTag,C.view_exact x i hi] using hi'
  · intro h j
    filter_upwards [h] with x hx i hi hj
    subst j
    simpa only [readTag,C.view_exact x i hi] using hx i hi

theorem neZero_of_connected {μ : (j:Fin 4) → Measure (Tag p k j)}
    (hl : LanesRead S.model.layout S.law (readTag S F p) μ)
    (hd : ∀ᵐ x ∂S.law, rooted (S.model.layout.sample x)) (j : Fin 4) : NeZero (μ j) := by
  constructor; intro hz
  have hh : ∀ᵐ a ∂μ j, False := by simp [hz]
  have hp := (hl j (fun _ => False) (by simp)).1 hh
  obtain ⟨x,hx,he⟩ := (hd.and hp).exists
  obtain ⟨e,_⟩ := hx
  exact he _ (S.model.layout.live x e e.property j) (S.model.types x e e.property j)

theorem calibrated_side [ErgodicVAdd Γ Ω P] (C : Controller F p S) {μ : (j:Fin 4) → Measure (Tag p k j)}
    (hl : LanesRead S.model.layout S.law (readTag S F p) μ) {Λ : Measure (Fin 4 → Atom k)}
    (he : Reads S.law S.model.layout.event (quartet S.model.layout (S.frame F).rows) Λ)
    (hd : ∀ᵐ x ∂S.law, rooted (S.model.layout.sample x)) : Side (unbox μ) Λ :=
  side_of_reads C.rows_cov (calibrated_reads C hl) he hd

theorem calibrated_side_all [ErgodicVAdd Γ Ω P] (C : Controller F p S) {μ : (j:Fin 4) → Measure (Tag p k j)}
    (hl : LanesRead S.model.layout S.law (readTag S F p) μ)
    (hd : ∀ᵐ x ∂S.law, rooted (S.model.layout.sample x)) :
    Side (unbox μ) (allEvents S.model.layout S.law (S.frame F).rows (S.frame F).rows_meas) :=
  calibrated_side C hl (reads_allEvents _ _ _ _) hd
end FW16.FramePhysical
