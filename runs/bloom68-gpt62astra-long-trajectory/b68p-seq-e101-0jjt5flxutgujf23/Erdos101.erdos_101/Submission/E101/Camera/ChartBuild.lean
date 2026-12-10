import Submission.E101.Camera.ChartLaw
import Submission.E101.Camera.ChartSelect
import Submission.E101.Camera.ChartRank

/-! # Assemble the stationary law on the given parent/keep extension -/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop Stationary MeasureTheory Matrix
noncomputable section
variable {k : Subfield ℝ} [Countable k] {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {Z : Ω → Base} {r m : ℕ}

/-- Optional stronger certificate for the construction: recover *exactly*
the inherited scaled columns, and on every shift one actual parent path
multiplier works on the whole chart. The general `Law` hides this gauge. -/
structure FromParent (Z : Ω → Base) (L : Law k μ gap (output ∘ Z) m) : Prop where
  basis : ∃ b : Ω → Fin m → Flag, Measurable b ∧ ∀ᵐ z ∂μ,
    (L.view z).col = raw (Z z) ∘ b z ∧ BasisTest k (raw (Z z)) (b z)
  presents : ∀ᵐ z ∂μ, (L.view z).Presents (raw (Z z))
  path_change : ∀ᵐ z ∂μ, ∀ g : Cell, ∃ a : Flag, Anchor (reroot g (Z z)) a ∧
    Match (L.view z) (L.view (g +ᵥ z)) g (L.lift g z) (multiplier g a (Z z))

/-- Public-field bridge on the original measured extension. No ergodic split
or quotient of the space of local charts. No assumption of an equivariant
basis, an injective real projection, or connectivity after the final cut. -/
theorem exists_law_of_ranked (D : IsDrawing μ gap (output ∘ Z)) (hg : 0 < gap)
    (mZ : Measurable Z) (equiv : ParentFactor Z μ) (good : ∀ᵐ z ∂μ, ParentGood k r gap (Z z)) :
    ∃ m ≤ r, ∃ L : Law k μ gap (output ∘ Z) m, FromParent Z L := by
  classical
  obtain ⟨m,hm,rank⟩ := exists_basis_rank D.erg hg mZ equiv good
  obtain ⟨F,mq,mc,b,mb,cols,hF⟩ := exists_display (k := k) m (fun i => (measurable_raw i).comp mZ)
  have pres : ∀ᵐ z ∂μ, (F z).Presents (raw (Z z)) := rank.mono fun z h => (hF z h).2
  obtain ⟨s,ms,full,inv,hs⟩ := Bundle.exists_invariant_good D.erg (good.and (pres.and (ae_all_iff.mpr equiv)))
  choose T mT hT using fun g => select_match F mq mc g (fun a z => multiplier g a (Z z)) (fun a => (measurable_multiplier g a).comp mZ)
    (fun a z => Anchor (reroot g (Z z)) a) (fun a => ((measurable_anchor a).comp (measurable_reroot g)).comp mZ)
  let U g z := if z ∈ s then T g z else 1
  have path (z : Ω) (hz : z ∈ s) (g : Cell) : ∃ a, Anchor (reroot g (Z z)) a ∧
      Match (F z) (F (g +ᵥ z)) g (U g z) (multiplier g a (Z z)) := by
    obtain ⟨h,p,e⟩ := hs z hz
    obtain ⟨h',p',_⟩ := hs _ ((inv g z).2 hz)
    rw [e g] at h' p'
    rw [show U g z = T g z from if_pos hz]; apply hT
    exact exists_parent_match g p p' h.valid hg h.closed h'.ranked
  let atlas : Atlas k Ω m := {
    view := F
    measurable_q := mq
    measurable_col := mc
    lift := U
    measurable_lift := fun g => by
      let : MeasurableSpace (GLab k m) := ⊤
      exact (mT g).ite ms measurable_const
    zero := fun z => by
      by_cases hz : z ∈ s
      · obtain ⟨a,_,ha⟩ := path z hz 0
        rw [zero_vadd] at ha
        have p := (hs z hz).2.1
        exact ha.unique (Match.id _) p.faithful p.faithful p.span
      · simp [U,hz]
    add := fun g h z => by
      by_cases hz : z ∈ s
      · obtain ⟨a,_,ha⟩ := path z hz (g+h)
        obtain ⟨b,_,hb⟩ := path z hz h
        obtain ⟨c,_,hc⟩ := path _ ((inv h z).2 hz) g
        have comp := hc.comp hb
        rw [← add_vadd] at comp
        have p := (hs z hz).2.1
        exact (ha.unique comp p.faithful (hs _ ((inv (g+h) z).2 hz)).2.1.faithful p.span).trans (map_mul ..)
      · simp [U,hz,mt (inv h z).1 hz] }
  let L : Law k μ gap (output ∘ Z) m := {
    toAtlas := atlas
    drawing := D
    geometry := full.mono fun z hz => geometry_of_parent (hs z hz).1.valid hg (hs z hz).1.closed (hs z hz).2.1
    motion := full.mono fun z hz g => by
      obtain ⟨a,_,ha⟩ := path z hz g
      exact ⟨_,factor_pos (z := parent (Z z).1) (hs z hz).1.valid hg g _,ha⟩ }
  exact ⟨m,hm,L,⟨b,mb,rank.mono fun z h => ⟨cols z,(hF z h).1⟩⟩,pres,full.mono path⟩

end
end E101.Camera
