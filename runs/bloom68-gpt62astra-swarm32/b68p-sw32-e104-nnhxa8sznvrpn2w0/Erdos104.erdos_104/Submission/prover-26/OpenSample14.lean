import Submission.CodeReader14
import Submission.FrontBridge17

/-! # From the quantitative conjecture's failure to a single nonempty retained sample -/
namespace Erdos104.CodeReader
open Stationary Stationary.Palm Stationary.Palm.Rank MeasureTheory Filter PalmTrace RawRank
open scoped ENNReal
set_option maxHeartbeats 600000
set_option autoImplicit false

noncomputable abbrev rawLaw (μ : ProbabilityMeasure Code) := law (μ : Measure Code) marks
abbrev occupied : Set Code := {x | Marked x 0}
def base (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) (N : ℕ) : Set Code :=
  {x | Marked x 0 ∧ RankParallel.Cut N (fun i => (raw T Δ x).rate (0,i))}

variable {μ : ProbabilityMeasure Code} {d k : ℕ} {h : RankLaw μ d k}
    {ν : ProbabilityMeasure MarkState} {T : MarkState ≃ᵐ MarkState} {Δ : MarkState → Grid}

private theorem rawLaw_ae : ae (rawLaw μ) = ae (DiscretePalm.palm (μ : Measure Code) (fun _ : Fin 3 => occupied)) :=
  congrArg ae (mark_law_eq_sum (μ : Measure Code))

private theorem ae_rebase (p : Grid) : ∀ᵐ x ∂(μ : Measure Code), Rebase (raw T Δ (shift p x)) (raw T Δ x) p :=
  ae_of_all _ (rebase T Δ p)

/-- There is positive *area* mass of occupied sites all three of whose actual drift
directions are uniformly separated. No measurable choice of a drawing is made. -/
theorem positive_cut (S : MarkSystem h ν T Δ) : ∃ N : ℕ, 2 ≤ N ∧ 0 < (μ : Measure Code) (base T Δ N) := by
  classical
  let := mark_law_finite μ
  let D := raw T Δ
  let name (x : Code) := if hx : ∃ p : Slot → Hyperreal × Hyperreal, Certified (D x) p 2 then hx.choose else 0
  have hv : ∀ᵐ x ∂(μ : Measure Code), Certified (D x) (name x) 2 := by
    filter_upwards [ae_cert S] with x hc
    obtain ⟨_,q,p,-,hp⟩ := hc
    have he : ∃ p : Slot → Hyperreal × Hyperreal, Certified (D x) p 2 := ⟨p,hp⟩
    simpa only [name,dif_pos he] using he.choose_spec
  have hA : MeasurableSet {x | 0 ∈ (D x).active} := measurable_marks 0
  have hd := ae_drifts_rate_of_trace (μ := (μ : Measure Code)) (D := D) (π := rawLaw μ) (φ := phi Δ) (E := T) (τ := shift) S.raw.preserving (integrable S) (rawLaw_ae (μ := μ)) hA h.stationary ae_rebase (ae_trace S)
  apply RawRank.uniform_cut (μ : Measure Code) D (observable T S.measurable_delta) shift h.stationary
    ae_rebase name hv _ h.marked_pos
  filter_upwards [ae_cert S,hd] with x hc hh h0 j
  obtain ⟨e,he⟩ := hc.1
  exact ⟨_,(hh e he ⟨(0,j),h0⟩).1⟩

/-- All retained clocks, their nonzero transverse drifts, and the exact field-valued
site realization refer to *the same* selected area sample. The positive site is at zero. -/
structure Opened where
  μ : ProbabilityMeasure Code
  T : MarkState ≃ᵐ MarkState
  Δ : MarkState → Grid
  x : Code
  N : ℕ
  hN : 2 ≤ N
  C : MarkClock.Core (rawLaw μ) T (Prod.fst ⁻¹' base T Δ N) SiteCore.rot
  sf : SiteCore.SiteFacts (μ : Measure Code) occupied C
  origin : 0 ∈ PalmShell.sites C shift x ∧ Marked x 0
  e : Equiv.Perm (Live (raw T Δ x))
  q : Grid → Hyperreal × Hyperreal
  p : Slot → Hyperreal × Hyperreal
  draw : RankDiagram.Realizes x q p
  cert : Certified (raw T Δ x) p 2
  facts : PalmShell.Facts (raw T Δ) shift x e (phi Δ) C N
  ctl : OrbitShell.AreaControl shift occupied (rawLaw μ) T (MarkClock.clocks C (phi Δ)) (markWeight Δ) x

theorem exists_opened (h : RankLaw μ d k) : Nonempty Opened := by
  classical
  let := mark_law_finite μ
  obtain ⟨ν,T,Δ,S⟩ := exists_mark_system h
  let D := raw T Δ
  obtain ⟨N,hN,hpos⟩ := positive_cut S
  let B := base T Δ N
  have hA : MeasurableSet occupied := measurable_marks 0
  have hB : MeasurableSet B := hA.inter (RankParallel.measurable_cut
    (fun i => (observable T S.measurable_delta).rate (0,i)) _)
  have hg : SiteCore.UniformWeights (μ : Measure Code) occupied (rawLaw μ) := mark_uniform_weights _
  obtain ⟨C,sf⟩ := hg.exists_site_core T S.raw.preserving hA hB (fun _ hx => hx.1) hpos
  have hall := PalmShell.ae_facts C hN (D := D) (fun x (hx:x∈B) => hx.2) S.raw.preserving
    (integrable S) (rawLaw_ae (μ := μ)) hA h.stationary ae_rebase (ae_trace S)
  have hm (j : Fin 2) : Measurable (phi Δ j) := (measurable_of_countable (f:=fun p=>coord p j)).comp S.measurable_delta
  have hctl := OrbitShell.ae_areaControl hg hA T S.raw.preserving h.stationary (fun u v y => (shift_add u v y).symm)
    (MarkClock.clocks C (phi Δ)) (fun | none => measurable_one.indicator C.marked_meas | some j => hm j)
    (fun | none => (integrable_const (1:ℝ)).indicator C.marked_meas | some j => integrable S j)
    (markWeight Δ) S.measurable_weight MarkSystem.weight_nonneg S.raw_weight_ne_top
  obtain ⟨x,⟨hx,⟨hc,ha⟩⟩,_,horig,hocc⟩ := PalmShell.exists_good_origin (D := D) sf shift_zero
    (fun x (hx : x∈B) => hx.1) (hall.and ((ae_cert S).and hctl))
  obtain ⟨⟨e,he⟩,q,p,hdraw,hcert⟩ := hc
  exact ⟨⟨μ,T,Δ,x,N,hN,C,sf,⟨horig,hocc⟩,e,q,p,hdraw,hcert,hx e he,ha⟩⟩

/-- Literal public entry from the counterexample hypothesis, independent of `Submission.Spec`. -/
theorem opened_of_not_littleO
    (h : ¬(fun n : ℕ => (FiniteInput.Count n : ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^2)) :
    Nonempty Opened := by
  obtain ⟨_,_,hl⟩ := exists_rankLaw_of_not_littleO h
  exact exists_opened hl

end Erdos104.CodeReader
