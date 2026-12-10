import Submission.StarWindowOrientationBalanced
import Submission.StarWindowAtomGeometry
import Submission.StarWindowScalarAdapters

/-!
# Fixed oriented normal rows and actual uniform available kernels

The orientation depends only on original `G`, anchors, and core names, NEVER
on `S`. Normal availability excludes selected labels, earlier OUTGOING spokes,
the other ORIGINAL port, and the first new endpoint. It is proved pointwise
at every history with the original request-count bound. Incoming reverse
collisions are impossible, rather than charged as additional exclusions.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowOrientation StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A : Finset V) (home : V → Option H)

/-- The undirected graph whose orientation is fixed before sampling. -/
def crossAnchorGraph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A ∧ home x ≠ home y
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.2.1, h.2.1, Ne.symm h.2.2.2⟩⟩
  loopless := ⟨by intro x h; exact G.irrefl h.1⟩

/-- All external good-anchor neighbors; also defined for unhosted ports. -/
def externalAnchors (x : V) : Finset V :=
  G.neighborFinset x |>.filter fun y => y ∈ A ∧ home y ≠ home x

def normalRow (x : V) : Finset V := if x ∈ A then
  (fixedOrientation (crossAnchorGraph G A home)).outNeighbors x else externalAnchors G A home x

@[simp] lemma mem_externalAnchors (x y : V) : y ∈ externalAnchors G A home x ↔
    G.Adj x y ∧ y ∈ A ∧ home y ≠ home x := by simp [externalAnchors]

lemma anchor_neighbors {x : V} (hx : x ∈ A) :
    (crossAnchorGraph G A home).neighborFinset x = externalAnchors G A home x := by
  ext y
  rw [mem_neighborFinset, mem_externalAnchors]
  change (G.Adj x y ∧ x ∈ A ∧ y ∈ A ∧ home x ≠ home y) ↔ _
  simp [hx, ne_comm]

lemma normalRow_subset (x : V) : normalRow G A home x ⊆ externalAnchors G A home x := by
  unfold normalRow
  split_ifs with hx
  · rw [← anchor_neighbors G A home hx]
    exact Orientation.out_subset _ _
  · exact Finset.Subset.refl _

lemma normalRow_size (x : V) : (externalAnchors G A home x).card / 2 ≤ (normalRow G A home x).card := by
  unfold normalRow
  split_ifs with hx
  · rw [Orientation.out_card]
    have hb := (fixedOrientation_bounds (crossAnchorGraph G A home) x).1
    have hn := congrArg Finset.card (anchor_neighbors G A home hx)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hn
    simpa only [hn] using hb
  · exact Nat.div_le_self _ _

/-- Every allowed edge is a genuine original cross edge with an anchor target. -/
lemma normalRow_geometry {x y : V} (hy : y ∈ normalRow G A home x) :
    G.Adj x y ∧ y ∈ A ∧ home x ≠ home y := by
  have h := (mem_externalAnchors G A home x y).mp (normalRow_subset G A home x hy)
  exact ⟨h.1, h.2.1, Ne.symm h.2.2⟩

/-- Incoming use NEVER consumes an outgoing candidate. -/
lemma no_reverse_normal {x y : V} (hy : y ∈ normalRow G A home x) :
    x ∉ normalRow G A home y := by
  intro hx
  have hxA := (normalRow_geometry G A home hx).2.1
  have hyA := (normalRow_geometry G A home hy).2.1
  have hxy : (x, y) ∈ (fixedOrientation (crossAnchorGraph G A home)).arcs := by
    simpa [normalRow, hxA, Orientation.outNeighbors] using hy
  have hyx : (y, x) ∈ (fixedOrientation (crossAnchorGraph G A home)).arcs := by
    simpa [normalRow, hyA, Orientation.outNeighbors] using hx
  exact (fixedOrientation (crossAnchorGraph G A home)).asymmetric x y hxy hyx

/-- Actual candidate row after precisely the audited four exclusions. -/
def available (C S used : Finset V) (otherPort : V) (firstEndpoint : Option V) : Finset V :=
  ((C \ S) \ used) \ (insert otherPort firstEndpoint.toFinset)

lemma available_subset (C S used : Finset V) (otherPort : V) (firstEndpoint : Option V) :
    available C S used otherPort firstEndpoint ⊆ C :=
  Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)

@[simp] lemma mem_available (C S used : Finset V) (otherPort : V) (firstEndpoint : Option V) (y : V) :
    y ∈ available C S used otherPort firstEndpoint ↔
      y ∈ C ∧ y ∉ S ∧ y ∉ used ∧ y ≠ otherPort ∧ y ∉ firstEndpoint.toFinset := by
  simp [available, and_assoc]

/-- Cardinality inequality retains the SELECTED intersection, not `|S|`. -/
lemma available_count (C S used : Finset V) (otherPort : V) (firstEndpoint : Option V) :
    C.card ≤ (available C S used otherPort firstEndpoint).card + (C ∩ S).card + used.card + 2 := by
  have h1 := Finset.card_sdiff_add_card_inter C S
  have h2 := Finset.card_sdiff_add_card_inter (C \ S) used
  have h3 := Finset.card_sdiff_add_card_inter ((C \ S) \ used) (insert otherPort firstEndpoint.toFinset)
  have h2' := Finset.card_le_card (Finset.inter_subset_right (s₁ := C \ S) (s₂ := used))
  have h3' := Finset.card_le_card (Finset.inter_subset_right
    (s₁ := (C \ S) \ used) (s₂ := insert otherPort firstEndpoint.toFinset))
  have hex : (insert otherPort firstEndpoint.toFinset).card ≤ 2 := by
    cases firstEndpoint with
    | none => simp
    | some z => simpa only [Option.toFinset_some, Finset.card_singleton] using Finset.card_insert_le otherPort {z}
  change _ ≤ (((C \ S) \ used) \ insert otherPort firstEndpoint.toFinset).card + _ + _ + _
  omega

/-- Exact audited `k/4` availability, valid at EVERY earlier-choice history. -/
lemma normal_availability (S used : Finset V) (x otherPort : V) (firstEndpoint : Option V)
    (hgood : ¬StarWindowBernoulli.bad (externalAnchors G A home x).card
      (StarWindowAtom.selectedCount S (externalAnchors G A home x)))
    (hused : used.card + 1 ≤ StarWindowAtom.selectedCount S (externalAnchors G A home x)) :
    ((externalAnchors G A home x).card : ℝ) / 4 ≤
      (available (normalRow G A home x) S used otherPort firstEndpoint).card := by
  obtain ⟨hk, hr⟩ := (StarWindowBernoulli.good_iff _ _).mp hgood
  have hr' : 16 * StarWindowAtom.selectedCount S (externalAnchors G A home x) ≤
      (externalAnchors G A home x).card := by exact_mod_cast (show
        (16 * StarWindowAtom.selectedCount S (externalAnchors G A home x) : ℝ) ≤
          (externalAnchors G A home x).card by linarith)
  have hsel : ((normalRow G A home x) ∩ S).card ≤
      StarWindowAtom.selectedCount S (externalAnchors G A home x) :=
    Finset.card_le_card (Finset.inter_subset_inter (normalRow_subset G A home x) (Finset.Subset.refl S))
  have hc := available_count (normalRow G A home x) S used otherPort firstEndpoint
  have hn := normalRow_size G A home x
  have hnat : (externalAnchors G A home x).card ≤
      4 * (available (normalRow G A home x) S used otherPort firstEndpoint).card := by omega
  have hreal : ((externalAnchors G A home x).card : ℝ) ≤
      4 * (available (normalRow G A home x) S used otherPort firstEndpoint).card := by exact_mod_cast hnat
  linarith

/-- The actual normalized finite candidate law, not a declared marginal bound. -/
def normalKernel (S used : Finset V) (x otherPort : V) (firstEndpoint : Option V) :
    FiniteLaw.Distribution V := uniformOr (available (normalRow G A home x) S used otherPort firstEndpoint) x

lemma normalKernel_bound (S used : Finset V) (x otherPort y : V) (firstEndpoint : Option V)
    (hgood : ¬StarWindowBernoulli.bad (externalAnchors G A home x).card
      (StarWindowAtom.selectedCount S (externalAnchors G A home x)))
    (hused : used.card + 1 ≤ StarWindowAtom.selectedCount S (externalAnchors G A home x)) :
    (normalKernel G A home S used x otherPort firstEndpoint).weight y ≤
      4 / (externalAnchors G A home x).card := by
  have hk := ((StarWindowBernoulli.good_iff _ _).mp hgood).1
  have hk0 : (0 : ℝ) < (externalAnchors G A home x).card := by exact_mod_cast (by omega : 0 < (externalAnchors G A home x).card)
  have h := uniformOr_weight_le (available (normalRow G A home x) S used otherPort firstEndpoint) x
    (div_pos hk0 (by norm_num : (0 : ℝ) < 4))
    (normal_availability G A home S used x otherPort firstEndpoint hgood hused) y
  simp only [one_div, inv_div] at h
  convert h using 1 <;> congr!

/-- Global edge freshness follows from outgoing freshness, because reverse
normal origins have already been excluded by the fixed orientation. -/
lemma normal_edge_fresh (S used : Finset V) (x otherPort y : V) (firstEndpoint : Option V)
    (hy : y ∈ available (normalRow G A home x) S used otherPort firstEndpoint)
    (past : Finset (V × V))
    (hpast : ∀ d ∈ past, d.2 ∈ normalRow G A home d.1)
    (hout : ∀ d ∈ past, d.1 = x → d.2 ∈ used) :
    ∀ d ∈ past, s(x, y) ≠ s(d.1, d.2) := by
  obtain ⟨hyC, _, hyU, _, _⟩ := (mem_available _ _ _ _ _ _).mp hy
  intro d hd he
  rcases Sym2.eq_iff.mp he with he | he
  · exact hyU (he.2.symm ▸ hout d hd he.1.symm)
  · have hr : x ∈ normalRow G A home y := by simpa only [he.1, he.2] using hpast d hd
    exact no_reverse_normal G A home hyC hr

end StarWindowReturn
