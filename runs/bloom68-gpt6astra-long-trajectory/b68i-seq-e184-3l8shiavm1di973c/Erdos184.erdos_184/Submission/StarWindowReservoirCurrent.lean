import Submission.StarWindowReservoir
import Submission.StarWindowInducedCurrent

/-!
# Corrected S* current-history reservoir interface

This adapter takes the reference graph, the actual committed graph J, and the
full temporary terminal-plus-shadow mask. It proves the current bulk and
access hypotheses and constructs NEW reservoirs at this fixed history.
There is no protected old partition and no union over possible histories.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReservoir
open StarWindow StarWindowPuncture StarWindowInduced
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All terminal and shadow labels are temporarily excluded from the bulk. -/
def currentBulk (T D : Finset V) : Finset V := Finset.univ \ (T ∪ D)

variable (R J : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel J.Adj]

/-- Physical planning conclusion at the ACTUAL current reference remainder. -/
structure ReferencePartition (T D : Finset V) (d g : ℝ) (U₁ U₂ : Finset V) : Prop where
  partition : CurrentPartition (R \ J) (currentBulk T D) T g U₁ U₂
  minimum₁ : ∀ v : Vertex U₁, d / 8 ≤ ((graph (R \ J) U₁).degree v : ℝ)
  minimum₂ : ∀ v : Vertex U₂, d / 8 ≤ ((graph (R \ J) U₂).degree v : ℝ)
  access₁ : ∀ t ∈ T, (R.degree t : ℝ) / 8 ≤ (degreeWithin (R \ J) U₁ t : ℝ)
  access₂ : ∀ t ∈ T, (R.degree t : ℝ) / 8 ≤ (degreeWithin (R \ J) U₂ t : ℝ)

/-- Full local reservoir planning from the corrected S* graph data and numeric
gates. All reference-degree constants are derived through ACTUAL CURRENT rows.
The theorem applies separately at every fixed legal current history. -/
theorem exists_reference_current_partition (hconn : R.Connected) (T D : Finset V)
    {N d gamma g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hgdegree : g ≤ d / 2) (hggap : g ≤ gamma / 2)
    (hdegree : ∀ v, d ≤ (R.degree v : ℝ)) (hgap : HasGap R gamma)
    (hrow : ∀ v, maskDegree R (T ∪ D) v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ))
    (hmask : ∀ f, smoothedMask R (T ∪ D) f ≤ (1 / 64 : ℝ) * energy R f)
    (hcommitted : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy R f) :
    ∃ U₁ U₂ : Finset V, ReferencePartition R J T D d g U₁ U₂ := by
  letI : Nonempty V := hconn.nonempty
  have hg := hn.g_pos
  have hd : 0 < d := by linarith
  have hgamma : 0 ≤ gamma := by linarith
  have hpositive (v : V) : 0 < R.degree v := by
    have hh := hd.trans_le (hdegree v)
    exact_mod_cast hh
  obtain ⟨v₀, hv₀⟩ := exists_survivor R (T ∪ D) (by norm_num : (1 / 64 : ℝ) < 1)
    hpositive hrow
  have hne : (currentBulk T D).Nonempty :=
    ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  have hUT : Disjoint (currentBulk T D) T := by
    apply Finset.disjoint_left.mpr
    intro v hv ht
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left D ht)
  have hUc : ((currentBulk T D).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ (currentBulk T D)
  have hTc : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ T
  have hcurrent (v : V) : (R.degree v : ℝ) / 2 ≤
      (degreeWithin (R \ J) (currentBulk T D) v : ℝ) :=
    current_access_half R J (T ∪ D) hrow hcommitted v
  have hminimum (v : V) : d / 2 ≤ (degreeWithin (R \ J) (currentBulk T D) v : ℝ) := by
    have ha := hcurrent v
    have hdv := hdegree v
    linarith
  have hbulkGap : HasGap (graph (R \ J) (currentBulk T D)) g := by
    have hc := current_bulk_gap R J hconn (T ∪ D) ⟨v₀, hv₀⟩
      (fun v _ => ne_of_gt (hpositive v)) hgamma hgap hrow hmask hcommitted
    intro f
    exact (mul_le_mul_of_nonneg_right hggap (variance_nonneg _ _)).trans (hc f)
  obtain ⟨U₁, U₂, hp⟩ := exists_current_partition (R \ J) (currentBulk T D) T hne hUT hn
    (hUc.trans horder) (hTc.trans horder) (fun v _ => hgdegree.trans (hminimum v))
    (fun v _ => hgdegree.trans (hminimum v)) hbulkGap
  refine ⟨U₁, U₂, hp, ?_, ?_, ?_, ?_⟩
  · exact hp.bulk_eighth₁ (fun v _ => hminimum v)
  · exact hp.bulk_eighth₂ (fun v _ => hminimum v)
  · exact hp.terminal_eighth₁ (fun v => (R.degree v : ℝ)) (fun v _ => hcurrent v)
  · exact hp.terminal_eighth₂ (fun v => (R.degree v : ℝ)) (fun v _ => hcurrent v)

end StarWindowReservoir
