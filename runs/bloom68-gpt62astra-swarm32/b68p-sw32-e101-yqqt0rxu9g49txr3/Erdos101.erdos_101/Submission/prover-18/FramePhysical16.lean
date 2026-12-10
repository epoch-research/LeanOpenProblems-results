import Submission.Calibrated1
import Submission.FrameRoster

/-! # Actual intrinsic edge/line frame, on the four unboxed lane spectra
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function Filter
open E101FrameRoster E101FlexProfile E101LaneField1 E101Calibrated1 E101GlobalBands1
namespace FW16.FramePhysical
open Erdos101.Ordinary29

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

def Reads {A : Type*} [MeasurableSpace A] (P : Measure Ω) (names : Ω → Set ℕ)
    (a : Ω → ℕ → A) (ν : Measure A) : Prop :=
  ∀ (q : A → Prop), MeasurableSet {v | q v} →
    ((∀ᵐ v ∂ν, q v) ↔ ∀ᵐ x ∂P, ∀ i ∈ names x, q (a x i))

abbrev atom (D : Layout Ω) (g : Ω → ℕ → Fin k → ℝ) (x : Ω) (i : ℕ) : Atom k := (D.m x i,g x i)
abbrev quartet (D : Layout Ω) (g : Ω → ℕ → Fin k → ℝ) (x : Ω) (e : ℕ) : Fin 4 → Atom k :=
  fun j => atom D g x (D.edge x e j)

abbrev rooted {I J : Type*} (S : Sample I J) : Prop :=
  ∃ e₀ : J, ∀ i, Relation.ReflTransGen (fun a b => ∃ e, a ∈ range (S.edge e) ∧ b ∈ range (S.edge e)) (S.edge e₀ 0) i

private theorem participates {I J : Type*} {S : Sample I J} (h : rooted S) (i : I) : ∃ e j, S.edge e j = i := by
  obtain ⟨e₀,h₀⟩ := h
  cases h₀ i with
  | refl => exact ⟨e₀,0,rfl⟩
  | tail _ hlast => obtain ⟨e,_,j,hj⟩ := hlast; exact ⟨e,j,hj⟩

private def whole {D : Layout Ω} {P : Measure Ω} (F : BoundedFrame3.Frame D P k) : UnitRoster Ω (Atom k) ℕ where
  tag i x := atom D F.rows x i
  cell i := {x | i ∈ D.line x}
  htag i := (D.hm i).prodMk ((measurable_pi_apply i).comp F.rows_meas)
  hcell i := D.hline i

private abbrev trivialWindow (Ω : Type*) (_ : ℕ) : Ω → Ω := id

private theorem mem_full {D : Layout Ω} {P : Measure Ω} (F : BoundedFrame3.Frame D P k) {x : Ω} {a : Atom k} :
    a ∈ (whole F).full (trivialWindow Ω) x ↔ ∃ i ∈ D.line x, atom D F.rows x i = a := by
  exact ⟨fun ⟨_,i,h,ha⟩ => ⟨i,h,ha⟩, fun ⟨i,h,ha⟩ => ⟨0,i,h,ha⟩⟩

private theorem list_fit {I J : Type*} {S : Sample I J} (h : rooted S) (w : I → ℝ)
    (he : ∀ e i j, w (S.edge e i) = w (S.edge e j)) : ∃ a, ∀ i, w i = a := by
  obtain ⟨e₀,h₀⟩ := h
  refine ⟨w (S.edge e₀ 0),fun i => ?_⟩
  induction h₀ i with
  | refl => rfl
  | tail _ hij ih => obtain ⟨e,⟨j,rfl⟩,k,rfl⟩ := hij; exact (he e k j).trans ih

section Ordinary
variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
  {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] {O : OrdinaryModel v P} {F : BoundedFrame3.Frame O.layout P k}
  {ν : Measure (Atom k)} {Λ : Measure (Fin 4 → Atom k)}

private theorem full_cov (hg : RowsCov O F.rows) (t : Γ) (x : Ω) :
    (whole F).full (trivialWindow Ω) (t +ᵥ x) = (whole F).full (trivialWindow Ω) x := by
  ext a
  rw [mem_full,mem_full]
  let p := O.lineMove.perm t x
  have hv (i : ℕ) (hi : i ∈ O.layout.line x) : atom O.layout F.rows (t+ᵥx) (p i) = atom O.layout F.rows x i :=
    Prod.ext (O.m_cov t x i hi) (hg t x i hi)
  constructor
  · rintro ⟨h,hh,ha⟩
    obtain ⟨i,rfl⟩ := p.surjective h
    have hi := (O.lineMove.live t x i).mp hh
    exact ⟨i,hi,(hv i hi).symm.trans ha⟩
  · rintro ⟨i,hi,ha⟩
    exact ⟨p i,(O.lineMove.live t x i).mpr hi,(hv i hi).trans ha⟩

private theorem shared_closed [ErgodicVAdd Γ Ω P] (hg : RowsCov O F.rows)
    (hn : Reads P O.layout.line (atom O.layout F.rows) ν) {Θ Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    (f : Atom k → Y) (hf : Measurable f) (W : Θ → Set Y) (hw : ∀ θ, IsClosed (W θ))
    (hfit : ∀ᵐ x ∂P, ∃ θ, ∀ i ∈ O.layout.line x, f (atom O.layout F.rows x i) ∈ W θ) :
    ∃ θ, ∀ᵐ a ∂ν, f a ∈ W θ := by
  have hfull : ∀ᵐ x ∂P, ∃ θ, ∀ a ∈ (whole F).full (trivialWindow Ω) x, f a ∈ W θ := by
    filter_upwards [hfit] with x hx
    obtain ⟨θ,hθ⟩ := hx
    exact ⟨θ,fun _ ha => by obtain ⟨i,hi,rfl⟩ := (mem_full F).1 ha; exact hθ i hi⟩
  obtain ⟨θ,hθ⟩ := (whole F).exists_common_closed P (trivialWindow Ω) rfl (fun _ => MeasurePreserving.id _) Γ
    (fun t => .of_forall (full_cov hg t)) f hf W hw hfull
  have hm := ((hw θ).measurableSet.preimage hf)
  exact ⟨θ,(hn _ hm).2 (((whole F).ae_law_cell P hm).1 hθ)⟩

structure Side (ν : Measure (Atom k)) (Λ : Measure (Fin 4 → Atom k)) : Prop where
  frame : IntrinsicFrame ν Λ Prod.fst Prod.snd
  affine : ∀ᵐ e ∂Λ, ∃ x y : Fin k→ℝ, ∀ i, (e i).2 = x + (e i).1 • y
  slot : ∀ i, Λ.map (fun e => e i) ≪ ν
  cover : ν ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i))
  inj : ∀ᵐ e ∂Λ, Injective fun i => (e i).1

private def dotForm (c : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ j, a j*c j
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t a := by simp [mul_assoc,Finset.mul_sum]

theorem side_of_reads [ErgodicVAdd Γ Ω P] (hg : RowsCov O F.rows)
    (hn : Reads P O.layout.line (atom O.layout F.rows) ν)
    (he : Reads P O.layout.event (quartet O.layout F.rows) Λ)
    (hconn : ∀ᵐ x ∂P, rooted (O.layout.sample x)) : Side ν Λ := by
  constructor
  · constructor
    · intro f hf hB hA
      obtain ⟨B,hB⟩ := hB
      have hb := (hn _ (measurableSet_le hf.abs measurable_const)).1 hB
      have ha := (he _ (UnitRoster.measurable_affine measurable_fst hf)).1 hA
      apply shared_closed hg hn (fun a => (a.2,f a)) (measurable_snd.prodMk hf)
        (fun L : (Fin k → ℝ) →ₗ[ℝ] ℝ => {y : (Fin k → ℝ) × ℝ | y.2 = L y.1})
        (fun L => isClosed_eq continuous_snd (L.continuous_of_finiteDimensional.comp continuous_fst))
      filter_upwards [hb,ha,F.good] with x hx hfx hvalid
      let w i := f (atom O.layout F.rows x i)
      have had : BoundedFrame3.Admissible O.layout x w (max B 0) :=
        ⟨fun i hi => (hx i hi).trans (le_max_left ..), hfx⟩
      exact ⟨dotForm (F.read (x,w)),(hvalid.solve w _ (le_max_right ..) had).1⟩
    · intro f hf _ hC
      have hm : MeasurableSet {e : Fin 4 → Atom k | ∀ i j, f (e i) = f (e j)} := by
        simp_rw [ofPred_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          measurableSet_eq_fun (hf.comp (measurable_pi_apply i)) (hf.comp (measurable_pi_apply j))
      have ha := (he _ hm).1 hC
      apply shared_closed hg hn f hf (fun d : ℝ => {y | y=d}) (fun _ => isClosed_eq continuous_id continuous_const)
      filter_upwards [hconn,ha] with x hx hfx
      let w (i : O.layout.line x) := f (atom O.layout F.rows x i.1)
      obtain ⟨d,hd⟩ := list_fit hx w (fun e i j => hfx e.1 e.2 i j)
      exact ⟨d,fun i hi => hd ⟨i,hi⟩⟩
  · have hh (c : Fin k) : ∀ᵐ e ∂Λ, ∃ u v : ℝ, ∀ i, (e i).2 c = u + v*(e i).1 := by
      apply (he _ (UnitRoster.measurable_affine measurable_fst ((measurable_pi_apply c).comp measurable_snd))).2
      filter_upwards [F.good] with x hx e hel
      exact (hx.columns c).2 e hel
    filter_upwards [ae_all_iff.2 hh] with e hx
    choose u v huv using hx
    exact ⟨u,v,fun j => funext fun c => by simpa [mul_comm] using huv c j⟩
  · intro j
    apply Measure.AbsolutelyContinuous.mk
    intro B hB hnu
    have ha : ∀ᵐ a ∂ν, a ∉ B := by simpa [ae_iff] using hnu
    have hx := (hn _ hB.compl).mp ha
    have hm : MeasurableSet {w : Fin 4 → Atom k | w j ∉ B} := (hB.preimage (measurable_pi_apply j)).compl
    have hz := (he _ hm).mpr (hx.mono (fun x h e hel => h _ (O.layout.live x e hel j)))
    rw [Measure.map_apply (measurable_pi_apply j) hB]
    change Λ {a | a j ∈ B} = 0
    simpa [ae_iff] using hz
  · apply Measure.AbsolutelyContinuous.mk
    intro B hB hz
    have hsum : ∀ᵐ a ∂Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)), a∉B := by simpa [ae_iff] using hz
    have hed (j : Fin 4) : ∀ᵐ x ∂P, ∀ e ∈ O.layout.event x, (quartet O.layout F.rows x e j) ∉ B :=
      (he _ ((hB.preimage (measurable_pi_apply j)).compl)).mp
        (ae_of_ae_map (measurable_pi_apply j).aemeasurable (Measure.ae_sum_iff.mp hsum j))
    have hh : ∀ᵐ a ∂ν, a∉B := by
      apply (hn _ hB.compl).2
      filter_upwards [ae_all_iff.2 hed,hconn] with x h hx i hi
      obtain ⟨e,j,hj⟩ := participates hx ⟨i,hi⟩
      have eq : O.layout.edge x e.1 j = i := congrArg Subtype.val hj
      rw [← eq]; exact h j e.1 e.2
    simpa [ae_iff] using hh
  · have mono : ∀ᵐ e ∂Λ, StrictMono fun i => (e i).1 := by
      have hm : MeasurableSet {e : Fin 4 → Atom k | StrictMono fun i => (e i).1} := by
        change MeasurableSet {e : Fin 4 → Atom k | ∀ i j : Fin 4, i<j → (e i).1<(e j).1}
        simp_rw [ofPred_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_lt (measurable_fst.comp (measurable_pi_apply i))
            (measurable_fst.comp (measurable_pi_apply j))
      apply (he _ hm).2
      exact .of_forall fun x e hel i j hij => by
        have h := O.gap x _ (O.layout.live x e hel i) _ (O.layout.live x e hel j) (by simpa only [O.types x e hel] using hij)
        exact sub_pos.mp (O.gap_pos.trans_le h)
    exact mono.mono fun _ h => h.injective
end Ordinary
end FW16.FramePhysical
