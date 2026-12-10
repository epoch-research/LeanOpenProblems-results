import FormalConjecturesUtil

/-!
# Invariants for the Erdős–Szekeres lower construction

All turns in a cup or cap are tested in increasing order of abscissa.
For the polygon bound we use a necessary four-point test, `Admissible`.
It is hereditary and involves only signs, so survives the translations used
in constructing a high join.
-/

open EuclideanGeometry

namespace ES107Lower

noncomputable def turn (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem turn_cycle (a b c : ℝ²) : turn b c a = turn a b c := by unfold turn; ring
theorem turn_rev (a b c : ℝ²) : turn c b a = -turn a b c := by unfold turn; ring
theorem turn_swap (a b c : ℝ²) : turn a c b = -turn a b c := by unfold turn; ring

@[simp] theorem turn_translate (a b c v : ℝ²) : turn (a+v) (b+v) (c+v) = turn a b c := by
  simp only [turn, PiLp.add_apply]; ring

def DistinctX (P : Finset ℝ²) : Prop := (P : Set ℝ²).InjOn (fun a : ℝ² => a 0)

def OrderedTriples (test : ℝ → Prop) (P : Finset ℝ²) : Prop :=
  ∀ ⦃a b c : ℝ²⦄, a ∈ P → b ∈ P → c ∈ P → a 0 < b 0 → b 0 < c 0 → test (turn a b c)

abbrev Cup := OrderedTriples (0 < ·)
abbrev Cap := OrderedTriples (· < 0)

/-- If the first three inequalities hold but the conclusion fails, `b` is in
triangle `acd`. The four arguments here need not be in abscissa order. -/
def Admissible (P : Finset ℝ²) : Prop :=
  ∀ ⦃a b c d : ℝ²⦄, a ∈ P → b ∈ P → c ∈ P → d ∈ P →
    0 < turn a b d → 0 < turn a c d → 0 < turn b c d → 0 < turn a b c

theorem OrderedTriples.mono {test : ℝ → Prop} {P Q : Finset ℝ²} (h : OrderedTriples test P)
    (hQ : Q ⊆ P) : OrderedTriples test Q :=
  fun _ _ _ ha hb hc => h (hQ ha) (hQ hb) (hQ hc)

/-- A cardinality bound on subsets satisfying `test`. -/
def Bound (P : Finset ℝ²) (test : Finset ℝ² → Prop) (k : ℕ) : Prop :=
  ∀ S ⊆ P, test S → S.card ≤ k

theorem Bound.weaken {P : Finset ℝ²} {test : Finset ℝ² → Prop} {j k : ℕ}
    (h : Bound P test j) (hjk : j ≤ k) : Bound P test k :=
  fun S hS ht => (h S hS ht).trans hjk

structure Profile (P : Finset ℝ²) (u v m : ℕ) : Prop where
  distinctX : DistinctX P
  general : OrderedTriples (· ≠ 0) P
  cups : Bound P Cup u
  caps : Bound P Cap v
  polys : Bound P Admissible m

/-- The right side is strictly to the right and high: two vertices on the
left give a positive mixed turn, two on the right give a negative one. -/
structure HighJoin (L R : Finset ℝ²) : Prop where
  lr : ∀ ⦃a b : ℝ²⦄, a ∈ L → b ∈ R → a 0 < b 0
  twoL : ∀ ⦃a b c : ℝ²⦄, a ∈ L → b ∈ L → c ∈ R → a 0 < b 0 → 0 < turn a b c
  twoR : ∀ ⦃a b c : ℝ²⦄, a ∈ L → b ∈ R → c ∈ R → b 0 < c 0 → turn a b c < 0

theorem HighJoin.mono {L R A B : Finset ℝ²} (h : HighJoin L R) (hA : A ⊆ L) (hB : B ⊆ R) :
    HighJoin A B where
  lr _ _ ha hb := h.lr (hA ha) (hB hb)
  twoL _ _ _ ha hb hc := h.twoL (hA ha) (hA hb) (hB hc)
  twoR _ _ _ ha hb hc := h.twoR (hA ha) (hB hb) (hB hc)

theorem HighJoin.disjoint {L R : Finset ℝ²} (h : HighJoin L R) : Disjoint L R :=
  Finset.disjoint_left.mpr fun _ ha hb => lt_irrefl _ (h.lr ha hb)

end ES107Lower
