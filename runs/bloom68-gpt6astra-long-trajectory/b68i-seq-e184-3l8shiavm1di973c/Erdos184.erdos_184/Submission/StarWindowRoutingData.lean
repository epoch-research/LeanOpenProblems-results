import Submission.StarWindowReservoirCurrent
import Submission.StarWindowLocalBridge
import Submission.StarWindowLocalComposite
import Submission.StarWindowSweepSource

/-!
# Original-reference local routing contract

Only graph, mask, energy, and numerical data occur in `LocalData`.
The finite outcome types contain actual subgraphs and actual simple paths.
No reservoir, probability, bridge, or cycle conclusion is an input.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph PhysicalGraph StarWindow StarWindowLocal FiniteLaw

/-- The architecture fixes this length before any HP or bridge draw. -/
def ell (N g d : ℝ) : ℕ := 2 * StarWindowMixing.windowTime N g d + 1

/-- Generic local numerical gates, including the new reservoir sixth moment. -/
structure Numbers (N d gamma g : ℝ) (k : ℕ) : Prop where
  reservoir : StarWindowReservoir.Gates N g
  degree : g ≤ d / 2
  gap : g ≤ gamma / 2
  cap : 32 * N / d ≤ (k : ℝ)
  taboo : (k : ℝ) * (ell N g d + 1) ≤ g / 32768

namespace Numbers
variable {N d gamma g : ℝ} {k : ℕ} (h : Numbers N d gamma g k)
include h
lemma N_pos : 0 < N := h.reservoir.N_pos
lemma g_pos : 0 < g := h.reservoir.g_pos
lemma d_pos : 0 < d := by linarith [h.g_pos, h.degree]
lemma gamma_pos : 0 < gamma := by linarith [h.g_pos, h.gap]
lemma taboo_degree : (k : ℝ) * (ell N g d + 1) ≤ d / 16 := by
  have hg := h.g_pos
  linarith [h.taboo, h.degree]
end Numbers

variable {V A : Type*} [Fintype V] [DecidableEq V]
variable (R J : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel J.Adj]

/-- The column uses each terminal's OWN unchanged-reference degree. -/
def terminalColumn (T : Finset V) (u : V) : ℝ :=
  ∑ t ∈ T, if R.Adj t u then 1 / (R.degree t : ℝ) else 0

/-- Corrected S*: all input fields are local graph/analytic/numerical facts. -/
structure LocalData (T D : Finset V) (N d gamma g : ℝ) (k : ℕ) : Prop where
  numbers : Numbers N d gamma g k
  connected : R.Connected
  order : (Fintype.card V : ℝ) ≤ N
  minimum : ∀ v, d ≤ (R.degree v : ℝ)
  gap : HasGap R gamma
  disjoint : Disjoint T D
  row : ∀ v, maskDegree R (T ∪ D) v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ)
  mask : ∀ f, smoothedMask R (T ∪ D) f ≤ (1 / 64 : ℝ) * energy R f
  column : ∀ u, terminalColumn R T u ≤ (1 / 256 : ℝ)
  committed : ∀ f, energy J f ≤ (1 / 8 : ℝ) * energy R f

/-- Exactly the pre-HP inclusion envelope, in unchanged reference coordinates. -/
def edgeRate (T : Finset V) (N d g : ℝ) (k : ℕ) (a b : V) : ℝ :=
  StarWindowSweep.endpointTariff R T (512 * (k : ℝ) * ell N g d / d ^ 2) a b

lemma edgeRate_nonneg (T : Finset V) (N d g : ℝ) (k : ℕ) (a b : V) :
    0 ≤ edgeRate R T N d g k a b :=
  StarWindowSweep.endpointTariff_nonneg R T (by positivity) a b

variable {R J}
namespace LocalData
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable (h : LocalData R J T D N d gamma g k)
include h
lemma degree_pos (v : V) : 0 < (R.degree v : ℝ) := h.numbers.d_pos.trans_le (h.minimum v)
lemma exists_reservoirs : ∃ U₁ U₂ : Finset V,
    StarWindowReservoir.ReferencePartition R J T D d g U₁ U₂ :=
  StarWindowReservoir.exists_reference_current_partition R J h.connected T D
    h.numbers.reservoir h.order h.numbers.degree h.numbers.gap h.minimum h.gap h.row h.mask h.committed
end LocalData

/-- A genuine injective reference-to-ambient copy; it need not be induced. -/
structure GraphCopy (R : SimpleGraph V) (G : SimpleGraph A) where
  hom : R →g G
  injective : Function.Injective hom

namespace GraphCopy
variable {G : SimpleGraph A} (C : GraphCopy R G)
def embedding : V ↪ A := ⟨C.hom, C.injective⟩
def subgraph : G.Subgraph := (⊤ : R.Subgraph).map C.hom
end GraphCopy

/-- Fixed finite outcome: one actual ambient subgraph and its connector-only
ledger on the ORIGINAL reference labels. Empty material uses `(⊥,⊥)`. -/
abbrev ClosureOutcome (G : SimpleGraph A) (V : Type*) := G.Subgraph × SimpleGraph V

variable [Fintype A] [DecidableEq A] {G : SimpleGraph A} [DecidableRel G.Adj]
variable {I : Type*} [Fintype I]

/-- Physical output specification, not an input routing certificate. -/
structure ClosureValid (C : GraphCopy R G) (P : PathSystem G I) (D : Finset V)
    (o : ClosureOutcome G V) : Prop where
  cycle : Nonempty I → IsCycle o.1.coe
  empty : IsEmpty I → o = (⊥, ⊥)
  exact_edges : ∀ e, e ∈ o.1.edgeSet ↔ (∃ i, e ∈ (P.path i).walk.edges) ∨
    ∃ a b, o.2.Adj a b ∧ e = s(C.hom a, C.hom b)
  unused : o.2 ≤ R \ J
  avoids : ∀ a b, o.2.Adj a b → a ∉ D ∧ b ∉ D
  degree : ∀ a, o.2.degree a ≤ 2

/-- Consumer-facing law: valid actual outcomes and unconditioned pre-HP tariffs. -/
structure LocalLawAPI (C : GraphCopy R G) (P : PathSystem G I) (T D : Finset V)
    (N d g : ℝ) (k : ℕ) where
  law : Distribution (ClosureOutcome G V)
  supported : ∀ o, 0 < law.weight o → ClosureValid (J := J) C P D o
  marginal : ∀ a b, R.Adj a b →
    law.prob (fun o => o.2.Adj a b) ≤ edgeRate R T N d g k a b

/-- Fixed finite FREE alphabet: a family of ACTUAL reference paths. -/
abbrev FreeOutcome (R : SimpleGraph V) := Finset (StarWindowBridge.PathAlphabet R)

/-- Actual path-matching output with no matching-token edge. -/
structure FreeValid (T D : Finset V) (o : FreeOutcome R) : Prop where
  positive : ∀ p ∈ o, p.1 ≠ p.2.1
  disjoint : ∀ p ∈ o, ∀ q ∈ o, p ≠ q → List.Disjoint p.2.2.val.support q.2.2.val.support
  endpoints : ∀ v, (∃ p ∈ o, v = p.1 ∨ v = p.2.1) ↔ v ∈ T
  avoids : ∀ p ∈ o, ∀ v ∈ p.2.2.val.support, v ∉ D
  unused : ∀ p ∈ o, ∀ a b, s(a,b) ∈ p.2.2.val.edges → ¬J.Adj a b

/-- The FREE law uses exactly the same reference edge envelope. -/
structure FreeLawAPI (T D : Finset V) (N d g : ℝ) (k : ℕ) where
  law : Distribution (FreeOutcome R)
  supported : ∀ o, 0 < law.weight o → FreeValid (J := J) T D o
  marginal : ∀ a b, R.Adj a b →
    law.prob (fun o => ∃ p ∈ o, s(a,b) ∈ p.2.2.val.edges) ≤ edgeRate R T N d g k a b

end StarWindowRouting
