import Submission.StarWindowReturnRows

/-!
# Source-private exceptional return rows

Exceptional origins lie in `X`, disjoint from ALL anchors. A source-host row
has targets in precisely that source host. At least half the original row
remains, so the actual uniform kernel has envelope `2/k`. Other source hosts
have disjoint targets; exceptional and normal edges cannot collide.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A X : Finset V) (home : V → Option H)

def hostAnchors (i : H) : Finset V := A.filter fun y => home y = some i

def exceptionalRow (i : H) (x : V) : Finset V := G.neighborFinset x ∩ hostAnchors A home i

@[simp] lemma mem_exceptionalRow (i : H) (x y : V) : y ∈ exceptionalRow G A home i x ↔
    G.Adj x y ∧ y ∈ A ∧ home y = some i := by simp [exceptionalRow, hostAnchors, and_assoc]

lemma hostAnchors_disjoint {i j : H} (hij : i ≠ j) : Disjoint (hostAnchors A home i) (hostAnchors A home j) := by
  apply Finset.disjoint_left.mpr
  intro y hi hj
  exact hij (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- Other old `X` ports need no extra exclusion: no anchor target is in `X`. -/
lemma exceptional_not_old_port (hXA : Disjoint X A) {i : H} {x y old : V}
    (hy : y ∈ exceptionalRow G A home i x) (hold : old ∈ X) : y ≠ old := by
  intro he
  exact Finset.disjoint_left.mp hXA hold (he ▸ (mem_exceptionalRow G A home i x y).mp hy |>.2.1)

lemma exceptional_cross {i : H} {x y : V} (hx : home x ≠ some i)
    (hy : y ∈ exceptionalRow G A home i x) : home x ≠ home y := by
  rwa [(mem_exceptionalRow G A home i x y).mp hy |>.2.2]

lemma no_reverse_exceptional (hXA : Disjoint X A) {i j : H} {x y : V}
    (hx : x ∈ X) (hy : y ∈ exceptionalRow G A home i x) :
    x ∉ exceptionalRow G A home j y := by
  intro hr
  exact Finset.disjoint_left.mp hXA hx ((mem_exceptionalRow G A home j y x).mp hr).2.1

lemma normal_exceptional_edges_ne (hXA : Disjoint X A) {i : H} {u v x y : V}
    (hu : u ∉ X) (hv : v ∈ normalRow G A home u) (hx : x ∈ X)
    (hy : y ∈ exceptionalRow G A home i x) : s(u, v) ≠ s(x, y) := by
  intro he
  rcases Sym2.eq_iff.mp he with he | he
  · exact hu (he.1.symm ▸ hx)
  · exact Finset.disjoint_left.mp hXA hx (he.2 ▸ (normalRow_geometry G A home hv).2.1)

/-- All actual exceptional exclusions; the previous returned endpoint costs one. -/
def exceptionalAvailable (C S used : Finset V) (firstEndpoint : Option V) : Finset V :=
  ((C \ S) \ used) \ firstEndpoint.toFinset

@[simp] lemma mem_exceptionalAvailable (C S used : Finset V) (firstEndpoint : Option V) (y : V) :
    y ∈ exceptionalAvailable C S used firstEndpoint ↔ y ∈ C ∧ y ∉ S ∧ y ∉ used ∧ y ∉ firstEndpoint.toFinset := by
  simp [exceptionalAvailable, and_assoc]

lemma exceptional_available_count (C S used : Finset V) (firstEndpoint : Option V) :
    C.card ≤ (exceptionalAvailable C S used firstEndpoint).card + (C ∩ S).card + used.card + 1 := by
  have h1 := Finset.card_sdiff_add_card_inter C S
  have h2 := Finset.card_sdiff_add_card_inter (C \ S) used
  have h3 := Finset.card_sdiff_add_card_inter ((C \ S) \ used) firstEndpoint.toFinset
  have h2' := Finset.card_le_card (Finset.inter_subset_right (s₁ := C \ S) (s₂ := used))
  have h3' := Finset.card_le_card (Finset.inter_subset_right
    (s₁ := (C \ S) \ used) (s₂ := firstEndpoint.toFinset))
  have hex : firstEndpoint.toFinset.card ≤ 1 := by cases firstEndpoint <;> simp
  change _ ≤ (((C \ S) \ used) \ firstEndpoint.toFinset).card + _ + _ + _
  omega

lemma exceptional_availability (C S used : Finset V) (firstEndpoint : Option V)
    (hgood : ¬StarWindowBernoulli.bad C.card (StarWindowAtom.selectedCount S C))
    (hused : used.card + 1 ≤ StarWindowAtom.selectedCount S C) :
    (C.card : ℝ) / 2 ≤ (exceptionalAvailable C S used firstEndpoint).card := by
  obtain ⟨_, hr⟩ := (StarWindowBernoulli.good_iff _ _).mp hgood
  have hc := exceptional_available_count C S used firstEndpoint
  have hreal : (C.card : ℝ) ≤ (exceptionalAvailable C S used firstEndpoint).card +
      StarWindowAtom.selectedCount S C + used.card + 1 := by exact_mod_cast hc
  have hu : (used.card : ℝ) + 1 ≤ StarWindowAtom.selectedCount S C := by exact_mod_cast hused
  linarith

def exceptionalKernel (C S used : Finset V) (firstEndpoint : Option V) (fallback : V) :
    FiniteLaw.Distribution V := uniformOr (exceptionalAvailable C S used firstEndpoint) fallback

lemma exceptionalKernel_bound (C S used : Finset V) (firstEndpoint : Option V) (fallback y : V)
    (hgood : ¬StarWindowBernoulli.bad C.card (StarWindowAtom.selectedCount S C))
    (hused : used.card + 1 ≤ StarWindowAtom.selectedCount S C) :
    (exceptionalKernel C S used firstEndpoint fallback).weight y ≤ 2 / C.card := by
  have hk := ((StarWindowBernoulli.good_iff _ _).mp hgood).1
  have hk0 : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  have h := uniformOr_weight_le (exceptionalAvailable C S used firstEndpoint) fallback
    (div_pos hk0 (by norm_num : (0 : ℝ) < 2)) (exceptional_availability C S used firstEndpoint hgood hused) y
  simp only [one_div, inv_div] at h
  convert h using 1 <;> congr!

/-- Freshness is per (original exceptional port, SOURCE host), with disjoint
host targets and the disjointness `X ∩ A = ∅` ruling out reverse collisions. -/
lemma exceptional_edge_fresh (hXA : Disjoint X A) (S used : Finset V)
    {i : H} {x y : V} (hx : x ∈ X) (firstEndpoint : Option V)
    (hy : y ∈ exceptionalAvailable (exceptionalRow G A home i x) S used firstEndpoint)
    (past : Finset (H × V × V))
    (hpast : ∀ d ∈ past, d.2.1 ∈ X ∧ d.2.2 ∈ exceptionalRow G A home d.1 d.2.1)
    (hout : ∀ d ∈ past, d.1 = i → d.2.1 = x → d.2.2 ∈ used) :
    ∀ d ∈ past, s(x, y) ≠ s(d.2.1, d.2.2) := by
  obtain ⟨hyC, _, hyU, _⟩ := (mem_exceptionalAvailable _ _ _ _ _).mp hy
  intro d hd he
  obtain ⟨huX, hvC⟩ := hpast d hd
  have hy' := (mem_exceptionalRow G A home i x y).mp hyC
  have hv' := (mem_exceptionalRow G A home d.1 d.2.1 d.2.2).mp hvC
  rcases Sym2.eq_iff.mp he with he | he
  · have hi : d.1 = i := Option.some.inj (hv'.2.2.symm.trans (he.2 ▸ hy'.2.2))
    exact hyU (he.2.symm ▸ hout d hd hi he.1.symm)
  · exact Finset.disjoint_left.mp hXA hx (he.1.symm ▸ hv'.2.1)

end StarWindowReturn
