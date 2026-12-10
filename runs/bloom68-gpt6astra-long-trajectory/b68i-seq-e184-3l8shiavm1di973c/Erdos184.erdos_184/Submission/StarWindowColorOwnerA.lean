import Submission.StarWindowColorEnumeration
import Submission.StarWindowAtomMixedDebt

/-!
# Owner A: constructed original atoms, returns, and whole-path colors

`OriginalTests` contains only explicit original sample/source tests and numeric
reference-degree gates. It contains NO atoms, paths, return-load conclusions,
occurrence estimates, coloring, or routing existence. From the constructed
original atomization, the theorem constructs the two real return histories,
the complete frozen physical family, and a deterministic proper whole-path
coloring from the actual uniform kernel. The prepared-core wrapper constructs
the original atomization as well. Neither theorem asserts final host assembly
or a `FixedStarPacking`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
open StarWindowAtom StarWindowReturn StarWindowSource
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
variable (G : SimpleGraph V) (A S X : Finset V) (home : V → Option H)

/-- Primitive numerical/finite sample tests, independent of ANY atom pairing,
return history, path list, or color. A reference owner supplies actual degrees
as `dH,dR` and proves the displayed half-degree/anchor tests. -/
structure OriginalTests (p t s d0 h : ℝ) (q : ℕ) (dH dR : V → ℝ) : Prop where
  selected_anchors : S ⊆ A
  anchors_hosted : ∀ v ∈ A, ∃ j, home v = some j
  exceptions_disjoint : Disjoint X A
  p_nonneg : 0 ≤ p
  p_small : p ≤ (2 : ℝ) ^ (-40 : ℤ)
  s_nonneg : 0 ≤ s
  t_nonneg : 0 ≤ t
  d0_pos : 0 < d0
  h_pos : 0 < h
  q_pos : 0 < q
  t_order : ∀ j, t ≤ hostOrder home j
  external_exposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t
  internal_scalar : ∀ v, (selectedCount S (internalRow G home v) : ℝ) ≤ 2 * p * dH v + s
  external_scalar : ∀ v ∉ X, (selectedCount S (externalAnchors G A home v) : ℝ) ≤ 2 * p * q + s
  normal_source : ∀ y ∈ A, normalSelectedLoad G A X S home y ≤ 2 * (p * t) + (t / 32) * s
  exceptional_source : ∀ j y, y ∈ A → home y = some j →
    exceptionalSelectedLoad G A X S home j y ≤ 2 * (p * t) + (t / 32) * s
  reference_degrees : ∀ j v, home v = some j → v ∉ S →
    0 < dR v ∧ dH v ≤ 2 * dR v ∧ d0 / 2 ≤ dR v ∧
      (v ∈ A → h / 4 ≤ dR v) ∧ dR v ≤ hostOrder home j
  source_gate : 2 * s / d0 + 8 * Bret p t s / h ≤ p
  shared_gate : (t + Bret p t s + s) / q ≤ (2 : ℝ) ^ (-18 : ℤ)
  return_union_gate : (A.card : ℝ) * Real.exp (-s) < 1

variable {G A S X home}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}

/-- OUTPUT data: actual original owners, literal returned walks, exact finite
edge ownership, and the constructed colors. No host connectors are included. -/
structure ColoredFamily (B : Atomization G S (retainedCross G S X home)
    (reservationRow G S X home) (spokeClass X home)) (p t s : ℝ) (q : ℕ) where
  size : ℕ
  family : Frozen B.partition home (Fin size)
  geometry : Geometry G A S X home B family
  fresh : family.Fresh
  normal_load : ∀ y ∈ A, (family.returnedCount family.sharedList y : ℝ) ≤ Bret p t s
  exceptional_load : ∀ y ∈ A, (family.returnedCount family.exceptionalList y : ℝ) ≤ Bret p t s
  color : Fin size → Label (hostOrder home) q
  proper : Proper family.paths color
  palette_mem : ∀ i, color i ∈ palette (hostOrder home) q (family.block i)
  original_coverage : ∀ e ∈ originalEdges G S,
    (∃ i, e ∈ (family.paths i).walk.edges) ↔ e ∉ B.partition.omittedEdges (Assembly.omitted G A S X home B)

/-- The complete Owner A/color construction, from primitive scalar tests and
the ORIGINAL partition already constructed by `Prepared.exists_atomization`.
All actual return loads and whole-path conflict bounds are DISCHARGED. -/
theorem exists_colored_family (B : Atomization G S (retainedCross G S X home)
    (reservationRow G S X home) (spokeClass X home))
    {p t s d0 h : ℝ} {q : ℕ} {dH dR : V → ℝ}
    (T : OriginalTests G A S X home p t s d0 h q dH dR) (fallback : V) :
    Nonempty (ColoredFamily (A := A) B p t s q) := by
  have hhost : ∀ v ∈ S, ∃ j, home v = some j := fun v hv => T.anchors_hosted v (T.selected_anchors hv)
  obtain ⟨R, hgeom, hfresh, hN, hX⟩ := Assembly.exists_bounded_physical_run G A S X home B hhost fallback
    T.exceptions_disjoint T.selected_anchors T.anchors_hosted T.p_nonneg T.t_nonneg T.s_nonneg
    T.normal_source T.exceptional_source T.return_union_gate
  let F₀ := R.frozen T.exceptions_disjoint T.selected_anchors
  let F := F₀.enumerate
  have hG : Geometry G A S X home B F := F₀.enumerate_geometry hgeom
  have hF : F.Fresh := F₀.enumerate_fresh hfresh
  have hN' : ∀ y ∈ A, (F.returnedCount F.sharedList y : ℝ) ≤ Bret p t s := by
    intro y hy
    simpa only [F, F₀.enumerate_normalCount] using hN y hy
  have hX' : ∀ y ∈ A, (F.returnedCount F.exceptionalList y : ℝ) ≤ Bret p t s := by
    intro y hy
    simpa only [F, F₀.enumerate_exceptionalCount] using hX y hy
  have hTests : Tests (A := A) F p t s (Bret p t s) d0 h q dH dR := {
    selected_anchors := T.selected_anchors
    selected_hosted := hhost
    p_nonneg := T.p_nonneg
    p_small := T.p_small
    s_nonneg := T.s_nonneg
    t_nonneg := T.t_nonneg
    load_nonneg := Bret_nonneg T.p_nonneg T.t_nonneg T.s_nonneg
    d0_pos := T.d0_pos
    h_pos := T.h_pos
    q_pos := T.q_pos
    t_order := T.t_order
    external_exposure := T.external_exposure
    internal_scalar := T.internal_scalar
    external_scalar := T.external_scalar
    normal_load := hN'
    exceptional_load := hX'
    reference_degrees := T.reference_degrees
    source_gate := T.source_gate
    shared_gate := T.shared_gate }
  obtain ⟨color, hproper, hpal⟩ := exists_lsmw_coloring hG hTests
  refine ⟨⟨_, F, hG, hF, hN', hX', color, hproper, hpal, ?_⟩⟩
  intro e he
  exact (F₀.reindex_edge_coverage (Fintype.equivFin _).symm e).trans
    (R.original_edge_coverage T.exceptions_disjoint T.selected_anchors e he)

namespace ColoredFamily
variable {p t s : ℝ} {q : ℕ} (C : ColoredFamily (A := A) B p t s q)

lemma edge_disjoint : Pairwise fun i j => Disjoint (C.family.paths i).walk.edges.toFinset (C.family.paths j).walk.edges.toFinset :=
  C.family.edge_disjoint C.fresh

lemma path_vertices_le_six (i : Fin C.size) : (C.family.paths i).walk.support.length ≤ 6 :=
  (C.family.extension i).vertices_bound

lemma all_paths_simple (i : Fin C.size) : (C.family.paths i).walk.IsPath := (C.family.paths i).simple

lemma new_edges_avoid_selected (i : Fin C.size) (e : Sym2 V) (he : e ∈ C.family.fresh i) : ∀ v ∈ S, v ∉ e :=
  (C.family.extension i).fresh_avoids_selected e he

lemma new_edges_outside_every_reference (i : Fin C.size) (e : Sym2 V) (he : e ∈ C.family.fresh i) :
    ¬InternalReferenceEdge home e := (C.family.extension i).fresh_outside_references e he
end ColoredFamily
end StarWindowColor

namespace StarWindowAtom.Prepared
open StarWindowColor
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} {h d t q₀ a Flog : ℝ}
variable (Q : StarWindow.FullStarPreparation G Ω P h d t q₀ a Flog)

/-- From actual prepared disjoint cores, an EVEN original graph, and explicit
passing scalar tests, construct ORIGINAL atoms, ALL retained physical returns,
and proper whole-path colors. The old core graph/puncture degree interface is
explicit; final host assembly remains the other owner's task. -/
theorem exists_colored_original_atoms (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) (heven : PhysicalGraph.EvenGraph G)
    (S : Finset V) {p s d0 : ℝ} {q : ℕ} {dH dR : V → ℝ}
    (T : OriginalTests G (anchors G Q) S (exceptions G Q) (home G Q) p t s d0 h q dH dR)
    (hreservation : 0 < (1 - 4 * p) * (h - t) - 2 * s - t)
    (hscalar : ∀ v ∈ S, (selectedCount S (internalRow G (home G Q) v) : ℝ) ≤
      2 * p * (internalRow G (home G Q) v).card + s) (fallback : V) :
    ∃ B : Atomization G S (retainedCross G S (exceptions G Q) (home G Q))
      (reservationRow G S (exceptions G Q) (home G Q)) (spokeClass (exceptions G Q) (home G Q)),
      Nonempty (ColoredFamily (A := anchors G Q) B p t s q) := by
  letI : Nonempty V := ⟨fallback⟩
  have hp : 0 ≤ 1 - 4 * p := by have hp := T.p_small; norm_num at hp; linarith
  obtain ⟨B⟩ := exists_atomization G Q hP hclosed heven S T.selected_anchors hp hreservation hscalar
  exact ⟨B, exists_colored_family B T fallback⟩

/-- The concrete private palette order is the actual retained core order. -/
lemma color_hostOrder (i : cores G Q) : hostOrder (home G Q) i = i.val.card := by
  unfold hostOrder home
  rw [hostVertices_coreHome (cores_disjoint G Q)]

/-- Full SOURCE-private bill for the actual prepared/color construction. -/
theorem color_private_bill (q : ℕ) :
    (∑ i : cores G Q, (privatePalette (hostOrder (home G Q)) q i).card) ≤ 16 * Ω.card := by
  simp only [privatePalette_card, color_hostOrder G Q]
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left 16
  simpa only [Finset.sum_coe_sort] using Q.sum_order
end StarWindowAtom.Prepared
