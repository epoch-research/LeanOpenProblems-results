import Submission.StarWindowReturnPhysical

/-!
# Actual two-return kernels and their literal supported paths

The second draw sees the first returned endpoint. Support of the constructed
finite joint law gives the required exclusions and a literal simple path of
at most six vertices. No favorable marginals or independence of requests are
assumed. The candidate rows and orientation are frozen before `S` is supplied.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A X S : Finset V) (home : V → Option H)

lemma normalKernel_support (used : Finset V) (x otherPort y : V) (firstEndpoint : Option V)
    (hgood : ¬StarWindowBernoulli.bad (externalAnchors G A home x).card
      (selectedCount S (externalAnchors G A home x)))
    (hused : used.card + 1 ≤ selectedCount S (externalAnchors G A home x))
    (hy : 0 < (normalKernel G A home S used x otherPort firstEndpoint).weight y) :
    y ∈ available (normalRow G A home x) S used otherPort firstEndpoint := by
  have hk := ((StarWindowBernoulli.good_iff _ _).mp hgood).1
  have hk0 : (0 : ℝ) < (externalAnchors G A home x).card := by exact_mod_cast (by omega : 0 < (externalAnchors G A home x).card)
  have hc := normal_availability G A home S used x otherPort firstEndpoint hgood hused
  have hc0 : 0 < (available (normalRow G A home x) S used otherPort firstEndpoint).card := by
    have hc0r : (0 : ℝ) < (available (normalRow G A home x) S used otherPort firstEndpoint).card :=
      (div_pos hk0 (by norm_num)).trans_le hc
    exact_mod_cast hc0r
  apply uniformOr_supported _ x (Finset.card_pos.mp hc0) y
  convert hy using 1 <;> congr!

lemma exceptionalKernel_support (C used : Finset V) (firstEndpoint : Option V) (fallback y : V)
    (hgood : ¬StarWindowBernoulli.bad C.card (selectedCount S C))
    (hused : used.card + 1 ≤ selectedCount S C)
    (hy : 0 < (exceptionalKernel C S used firstEndpoint fallback).weight y) :
    y ∈ exceptionalAvailable C S used firstEndpoint := by
  have hk := ((StarWindowBernoulli.good_iff _ _).mp hgood).1
  have hk0 : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  have hc := exceptional_availability C S used firstEndpoint hgood hused
  have hc0 : 0 < (exceptionalAvailable C S used firstEndpoint).card := by
    have hc0r : (0 : ℝ) < (exceptionalAvailable C S used firstEndpoint).card :=
      (div_pos hk0 (by norm_num)).trans_le hc
    exact_mod_cast hc0r
  apply uniformOr_supported _ fallback (Finset.card_pos.mp hc0) y
  convert hy using 1 <;> congr!

/-- A real finite joint law, with a history-dependent second return. -/
def normalPairKernel (a : Shape V) (usedLeft usedRight : Finset V) : FiniteLaw.Distribution (V × V) :=
  joint (normalKernel G A home S usedLeft a.left a.right none)
    (fun u => normalKernel G A home S usedRight a.right a.left (some u))

/-- Positive support of the actual pair law constructs the full physical path. -/
def normalPairExtension (a : Shape V) (ha : a.Valid G S) (usedLeft usedRight : Finset V)
    (hgoodL : ¬StarWindowBernoulli.bad (externalAnchors G A home a.left).card
      (selectedCount S (externalAnchors G A home a.left)))
    (hgoodR : ¬StarWindowBernoulli.bad (externalAnchors G A home a.right).card
      (selectedCount S (externalAnchors G A home a.right)))
    (husedL : usedLeft.card + 1 ≤ selectedCount S (externalAnchors G A home a.left))
    (husedR : usedRight.card + 1 ≤ selectedCount S (externalAnchors G A home a.right))
    (z : V × V) (hz : 0 < (normalPairKernel G A S home a usedLeft usedRight).weight z) :
    ExtendedAtom (G := G) (S := S) home a := by
  obtain ⟨hu, hv⟩ := (joint_pos_iff _ _ z.1 z.2).mp hz
  have huA := normalKernel_support G A S home usedLeft a.left a.right z.1 none hgoodL husedL hu
  have hvA := normalKernel_support G A S home usedRight a.right a.left z.2 (some z.1) hgoodR husedR hv
  obtain ⟨huC, huS, _, huOther, _⟩ := (mem_available _ _ _ _ _ _).mp huA
  obtain ⟨hvC, hvS, _, hvOther, hvu⟩ := (mem_available _ _ _ _ _ _).mp hvA
  have hug := normalRow_geometry G A home huC
  have hvg := normalRow_geometry G A home hvC
  have huv : z.1 ≠ z.2 := by simpa only [Option.toFinset_some, Finset.mem_singleton, ne_comm] using hvu
  exact doubleExtension home a ha hug.1 hvg.1 huS hvS huOther hvOther huv hug.2.2 hvg.2.2

lemma normalPair_endpoints_anchors (a : Shape V) (usedLeft usedRight : Finset V)
    (hgoodL : ¬StarWindowBernoulli.bad (externalAnchors G A home a.left).card
      (selectedCount S (externalAnchors G A home a.left)))
    (hgoodR : ¬StarWindowBernoulli.bad (externalAnchors G A home a.right).card
      (selectedCount S (externalAnchors G A home a.right)))
    (husedL : usedLeft.card + 1 ≤ selectedCount S (externalAnchors G A home a.left))
    (husedR : usedRight.card + 1 ≤ selectedCount S (externalAnchors G A home a.right))
    (z : V × V) (hz : 0 < (normalPairKernel G A S home a usedLeft usedRight).weight z) :
    z.1 ∈ A ∧ z.2 ∈ A := by
  obtain ⟨hu, hv⟩ := (joint_pos_iff _ _ z.1 z.2).mp hz
  have huA := normalKernel_support G A S home usedLeft a.left a.right z.1 none hgoodL husedL hu
  have hvA := normalKernel_support G A S home usedRight a.right a.left z.2 (some z.1) hgoodR husedR hv
  exact ⟨(normalRow_geometry G A home ((mem_available _ _ _ _ _ _).mp huA).1).2.1,
    (normalRow_geometry G A home ((mem_available _ _ _ _ _ _).mp hvA).1).2.1⟩

/-- Source-private pair kernel, still with the first new endpoint excluded. -/
def exceptionalPairKernel (i : H) (a : Shape V) (usedLeft usedRight : Finset V) : FiniteLaw.Distribution (V × V) :=
  joint (exceptionalKernel (exceptionalRow G A home i a.left) S usedLeft none a.left)
    (fun u => exceptionalKernel (exceptionalRow G A home i a.right) S usedRight (some u) a.right)

def exceptionalPairExtension (hXA : Disjoint X A) (i : H) (a : Shape V) (ha : a.Valid G S)
    (hXL : a.left ∈ X) (hXR : a.right ∈ X)
    (hhomeL : home a.left ≠ some i) (hhomeR : home a.right ≠ some i)
    (usedLeft usedRight : Finset V)
    (hgoodL : ¬StarWindowBernoulli.bad (exceptionalRow G A home i a.left).card
      (selectedCount S (exceptionalRow G A home i a.left)))
    (hgoodR : ¬StarWindowBernoulli.bad (exceptionalRow G A home i a.right).card
      (selectedCount S (exceptionalRow G A home i a.right)))
    (husedL : usedLeft.card + 1 ≤ selectedCount S (exceptionalRow G A home i a.left))
    (husedR : usedRight.card + 1 ≤ selectedCount S (exceptionalRow G A home i a.right))
    (z : V × V) (hz : 0 < (exceptionalPairKernel G A S home i a usedLeft usedRight).weight z) :
    ExtendedAtom (G := G) (S := S) home a := by
  obtain ⟨hu, hv⟩ := (joint_pos_iff _ _ z.1 z.2).mp hz
  have huA := exceptionalKernel_support S (exceptionalRow G A home i a.left) usedLeft none a.left z.1 hgoodL husedL hu
  have hvA := exceptionalKernel_support S (exceptionalRow G A home i a.right) usedRight (some z.1) a.right z.2 hgoodR husedR hv
  obtain ⟨huC, huS, _, _⟩ := (mem_exceptionalAvailable _ _ _ _ _).mp huA
  obtain ⟨hvC, hvS, _, hvu⟩ := (mem_exceptionalAvailable _ _ _ _ _).mp hvA
  have hug := (mem_exceptionalRow G A home i a.left z.1).mp huC
  have hvg := (mem_exceptionalRow G A home i a.right z.2).mp hvC
  have huv : z.1 ≠ z.2 := by simpa only [Option.toFinset_some, Finset.mem_singleton, ne_comm] using hvu
  exact doubleExtension home a ha hug.1 hvg.1 huS hvS
    (exceptional_not_old_port G A X home hXA huC hXR)
    (exceptional_not_old_port G A X home hXA hvC hXL) huv
    (exceptional_cross G A home hhomeL huC) (exceptional_cross G A home hhomeR hvC)

end StarWindowReturn
