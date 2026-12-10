import Submission.FlexOrdinary3
import Submission.BoundedFrame3
/-! # Bounded intrinsic readout on the transported actual line layout
-/
noncomputable section
namespace FlexNamed3
open Erdos101.Ordinary29 FlexOrdinary3 FlexChoice3 FlexVolume3 FlexBasis3 FlexLaw3 Set MeasureTheory Filter Function
open BoundedFrame3
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
def pullLayout (D : Layout X) {f : Y → X} (hf : Measurable f) : Layout Y where
  line := D.line ∘ f
  event := D.event ∘ f
  m := D.m ∘ f
  b := D.b ∘ f
  u := D.u ∘ f
  slot := D.slot ∘ f
  pos := D.pos ∘ f
  edge := D.edge ∘ f
  hline i := hf (D.hline i)
  hevent e := hf (D.hevent e)
  hm i := (D.hm i).comp hf
  hb i := (D.hb i).comp hf
  hu i := (D.hu i).comp hf
  hslot i := (D.hslot i).comp hf
  hpos e := (D.hpos e).comp hf
  hedge e j := (D.hedge e j).comp hf
  live y := D.live (f y)
  finiteLines y := D.finiteLines (f y)
  finiteEvents y := D.finiteEvents (f y)
def pad (D : Layout X) (x : X) (w : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical exact if i ∈ D.line x then w i else 0
lemma measurable_pad (D : Layout X) : Measurable (fun z : X × (ℕ → ℝ) => pad D z.1 z.2) := by
  classical
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (measurable_fst (D.hline i)) (measurable_snd.eval (a := i)) measurable_const
lemma pad_data (D : Layout X) {x : X} {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : Admissible D x w B) :
    pad D x w ∈ totalSpace D x ∧ ∀ i, |pad D x w i| ≤ B := by
  classical
  have ha (e : ℕ) (he : e ∈ D.event x) : (pad D x w) ∘ D.edge x e = w ∘ D.edge x e :=
    funext fun j => by simp [pad, D.live x e he j]
  refine ⟨(mem_totalSpace ..).2 ⟨fun i hi => by simp [pad,hi],fun e he => ?_⟩,fun i => ?_⟩
  · rw [ha e he]; exact hw.2 e he
  · by_cases hi : i ∈ D.line x <;> simp [pad,hi,hB,hw.1]
lemma good_of_fits (D : Layout X) {x : X} {u : LabelFrame k} {p : Pivot k}
    (h : Fits (cubeBall (totalSpace D x)) p u) :
    Good D x (fun i j => u j i) (fun w => coeff u p (pad D x w)) := by
  classical
  refine ⟨fun j => ⟨fun i _ => (h.1 j).2 i, ((mem_totalSpace ..).mp (h.1 j).1).2⟩,?_,?_⟩
  · intro w B hB hw
    let z := pad D x w
    have hz := pad_data D hB hw
    let y := B⁻¹ • z
    have hy i : |y i| ≤ 1 := by
      by_cases hB' : B = 0
      · simp [y,hB']
      · have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB')
        change |B⁻¹ * z i| ≤ 1
        rw [abs_mul,abs_inv,abs_of_pos hp,inv_mul_eq_div]
        exact (div_le_one hp).2 (hz.2 i)
    have hy' : y ∈ cubeBall (totalSpace D x) := ⟨(totalSpace D x).smul_mem _ hz.1,hy⟩
    have hrep : B • y = z := by
      by_cases hB' : B = 0
      · subst B
        funext i
        simpa only [zero_smul,Pi.zero_apply,eq_comm] using abs_eq_zero.mp (le_antisymm (hz.2 i) (abs_nonneg _))
      · simp [y,smul_smul,hB']
    have hc : combine u (B • coeff u p y) = z := by
      calc _ = B • combine u (coeff u p y) := by
                 ext i; simp [combine, Finset.mul_sum, mul_left_comm]
           _ = B • y := congrArg (B • ·) (h.2.2 y hy').1
           _ = z := hrep
    have hcoords := eq_coeff_of_combine_eq h.2.1 hc
    refine ⟨fun i hi => ?_,fun j => ?_⟩
    · have hc' : combine u (coeff u p z) = z := hcoords ▸ hc
      simpa [z,pad,hi,combine] using (congrFun hc' i).symm
    · change |coeff u p z j| ≤ _
      rw [← hcoords,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hB,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left ((h.2.2 y hy').2 j) hB
  · intro w c d hc hd
    have eq : combine u c = combine u d := by
      ext i
      by_cases hi : i ∈ D.line x
      · exact (hc i hi).symm.trans (hd i hi)
      · have hj j : u j i = 0 := ((h.1 j).1).1 i hi
        simp [combine,hj]
    exact (eq_coeff_of_combine_eq h.2.1 eq).trans (eq_coeff_of_combine_eq (c := d) h.2.1 rfl).symm
def actualFrame (D : Layout X) (ν : Measure Y) {f : Y → X} (hf : Measurable f)
    {u : Y → LabelFrame k} (hu : Measurable u) {p : Y → Pivot k} (hp : Measurable p)
    (hfit : ∀ᵐ y ∂ν, Fits (cubeBall (totalSpace D (f y))) (p y) (u y)) :
    Frame (pullLayout D hf) ν k where
  rows y i j := u y j i
  read z := coeff (u z.1) (p z.1) (pad D (f z.1) z.2)
  rows_meas := measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    (hu.eval (a := j)).eval (a := i)))
  read_meas := by
    apply measurable_coeff
    · intro i j
      exact (Problem.measurable_eval_at (f := fun y => u y j) (fun l => hu.eval.eval (a := l)) (hp.eval (a := i))).comp measurable_fst
    · intro i
      have hm : Measurable (fun z : Y × (ℕ → ℝ) => pad D (f z.1) z.2) :=
        (measurable_pad D).comp ((hf.comp measurable_fst).prodMk measurable_snd)
      exact Problem.measurable_eval_at (f := fun z : Y × (ℕ → ℝ) => pad D (f z.1) z.2)
        (fun j => hm.eval (a := j)) ((hp.eval (a := i)).comp measurable_fst)
  good := hfit.mono fun y hy =>
    let h := good_of_fits D hy
    ⟨fun j => ⟨(h.columns j).1,(h.columns j).2⟩,
      fun w B hB hw => ⟨(h.solve w B hB ⟨hw.1,hw.2⟩).1,(h.solve w B hB ⟨hw.1,hw.2⟩).2⟩,
      fun w _ _ h₁ h₂ => h.unique w h₁ h₂⟩
section Transfer
variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace X] [AddAction Γ X]
  {v : Γ →+ Plane} {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel v μ)
def pullModel [StandardBorelSpace Y] [AddAction Γ Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → X} (hf : MeasurePreserving f ν μ)
    (hj : Measurable (fun q : Γ × Y => q.1 +ᵥ q.2)) (hpres : ∀ t : Γ, MeasurePreserving (t +ᵥ ·) ν ν)
    (heq : ∀ (t : Γ) y, f (t +ᵥ y) = t +ᵥ f y) : OrdinaryModel v ν where
  layout := pullLayout O.layout hf.measurable
  joint := hj
  preserving := hpres
  lineMove := {
    perm := fun t y => O.lineMove.perm t (f y)
    joint := fun i => (O.lineMove.joint i).comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd))
    zero := fun _ _ => O.lineMove.zero ..
    add := fun t s y i => by simp only [heq,O.lineMove.add]
    live := fun t y i => by change _ ∈ O.layout.line (f (t +ᵥ y)) ↔ _; rw [heq]; exact O.lineMove.live .. }
  eventMove := {
    perm := fun t y => O.eventMove.perm t (f y)
    joint := fun i => (O.eventMove.joint i).comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd))
    zero := fun _ _ => O.eventMove.zero ..
    add := fun t s y i => by simp only [heq,O.eventMove.add]
    live := fun t y i => by change _ ∈ O.layout.event (f (t +ᵥ y)) ↔ _; rw [heq]; exact O.eventMove.live .. }
  m_cov t y i hi := by change O.layout.m (f (t +ᵥ y)) _ = _; rw [heq]; exact O.m_cov _ _ _ hi
  b_cov t y i hi := by change O.layout.b (f (t +ᵥ y)) _ = _; rw [heq]; exact O.b_cov _ _ _ hi
  u_cov t y i hi := by change O.layout.u (f (t +ᵥ y)) _ = _; rw [heq]; exact O.u_cov _ _ _ hi
  slot_cov t y i hi := by change O.layout.slot (f (t +ᵥ y)) _ = _; rw [heq]; exact O.slot_cov _ _ _ hi
  pos_cov t y e he := by change O.layout.pos (f (t +ᵥ y)) _ = _; rw [heq]; exact O.pos_cov _ _ _ he
  edge_cov t y e he j := by change O.layout.edge (f (t +ᵥ y)) _ _ = _; rw [heq]; exact O.edge_cov _ _ _ he j
  M := O.M
  Δ := O.Δ
  gap_pos := O.gap_pos
  bound y := O.bound (f y)
  gap y := O.gap (f y)
  simple y := O.simple (f y)
  distinct_sites y := O.distinct_sites (f y)
  types y := O.types (f y)
  meet y := O.meet (f y)
  finite_first n := hf.integrable_comp_of_integrable (O.finite_first n)
  integrable_cell := hf.integrable_comp_of_integrable O.integrable_cell
  positive_cell := by
    let mass := fun x => ((O.layout.cell x).card : ℝ)
    have hsm : AEStronglyMeasurable mass (ν.map f) := hf.map_eq ▸ O.integrable_cell.aestronglyMeasurable
    have h := integral_map hf.measurable.aemeasurable hsm
    rw [hf.map_eq] at h
    exact lt_of_lt_of_eq O.positive_cell h
  cap_liftable := hf.quasiMeasurePreserving.ae O.cap_liftable
theorem exists_named_frame [ErgodicVAdd Γ X μ]
    (hfinite : ∀ᵐ x ∂μ, FiniteDimensional ℝ (activeSpace O.layout x)) :
    ∃ k : ℕ, ∃ ν : Measure (X × LabelFrame k), ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      letI := frameAct O k
      ∃ O' : OrdinaryModel v ν, ∃ F : Frame O'.layout ν k,
        MeasurePreserving Prod.fst ν μ ∧ O'.layout = pullLayout O.layout measurable_fst ∧
        (∀ g z i, O'.lineMove.perm g z i = O.lineMove.perm g z.1 i) ∧
        (∀ z i j, F.rows z i j = z.2 j i) ∧
        ∀ (g : Γ) z i, F.rows (g +ᵥ z) (O'.lineMove.perm g z i) = F.rows z i := by
  obtain ⟨k,ν,p,hν,hfst,hp,hfit,hpres⟩ := bounded_frame O hfinite
  let := frameAct O k
  let := hν
  let O' := pullModel O hfst (frameAct_joint O k) hpres (fun _ _ => rfl)
  let F := actualFrame O.layout ν measurable_fst measurable_snd (hp.comp measurable_fst) hfit
  refine ⟨k,ν,hν,O',F,hfst,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun t z i => ?_⟩
  funext j
  exact congrArg (z.2 j) ((O.lineMove.perm t z.1).symm_apply_apply i)
end Transfer
end FlexNamed3
