import Submission.StarWindowOrientationEven

/-!
# A fixed balanced orientation of every finite simple graph

Join one auxiliary vertex to precisely the odd-degree vertices. Handshaking
makes the auxiliary degree even; all other degrees become even. Apply the
proved elementary cycle-deletion constructor, then delete the auxiliary
arcs. At most one incoming/outgoing arc is lost at each original vertex.
There is NO sampling argument or Euler-existence oracle in this theorem.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowOrientation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Add a single actual auxiliary vertex at `none`. -/
def oddAugment (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some v, some w => G.Adj v w
    | none, some w => Odd (G.degree w)
    | some v, none => Odd (G.degree v)
    | none, none => False
  symm := ⟨by intro x y h; cases x <;> cases y; exact h; exact h; exact h; exact h.symm⟩
  loopless := ⟨by intro x h; cases x; exact h; exact G.irrefl h⟩

lemma oddAugment_degree_none (G : SimpleGraph V) :
    (oddAugment G).degree none = (Finset.univ.filter fun v => Odd (G.degree v)).card := by
  have hr : (oddAugment G).neighborFinset none =
      (Finset.univ.filter fun v => Odd (G.degree v)).image some := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> simp [oddAugment]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hr,
    Finset.card_image_of_injective _ (Option.some_injective V)]

lemma oddAugment_degree_some (G : SimpleGraph V) (v : V) :
    (oddAugment G).degree (some v) = G.degree v + if Odd (G.degree v) then 1 else 0 := by
  have hr : (oddAugment G).neighborFinset (some v) =
      (G.neighborFinset v).image some ∪ if Odd (G.degree v) then {none} else ∅ := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> by_cases ho : Odd (G.degree v) <;> simp [oddAugment, ho]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hr]
  by_cases ho : Odd (G.degree v)
  · rw [if_pos ho, Finset.card_union_of_disjoint (by simp),
      Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, if_pos ho]
  · rw [if_neg ho, Finset.union_empty, Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree, if_neg ho, Nat.add_zero]

lemma oddAugment_even (G : SimpleGraph V) : EvenGraph (oddAugment G) := by
  intro x
  cases x with
  | none =>
    rw [oddAugment_degree_none]
    exact G.even_card_odd_degree_vertices
  | some v =>
    rw [oddAugment_degree_some]
    by_cases h : Odd (G.degree v)
    · simpa only [if_pos h] using h.add_one
    · simpa only [if_neg h, Nat.add_zero] using Nat.not_odd_iff_even.mp h

namespace Orientation
variable {G : SimpleGraph V} (O : Orientation (oddAugment G))

/-- Delete only auxiliary arcs; every original edge keeps its chosen direction. -/
def restrict : Orientation G where
  arcs := Finset.univ.filter fun d => (some d.1, some d.2) ∈ O.arcs
  adj_iff := by
    intro v w
    have h := O.adj_iff (some v) (some w)
    simpa only [oddAugment, Finset.mem_filter, Finset.mem_univ, true_and] using h
  asymmetric := by
    intro v w h h'
    exact O.asymmetric (some v) (some w) (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2

/-- Removing `none` from a finite row loses at most one member. -/
lemma option_row_card (a : Finset (Option V)) (b : Finset V)
    (h : ∀ v, some v ∈ a ↔ v ∈ b) : b.card ≤ a.card ∧ a.card ≤ b.card + 1 := by
  have hsub : b.image some ⊆ a := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (h v).mpr hv
  have hsub' : a ⊆ insert none (b.image some) := by
    intro x hx
    cases x with
    | none => simp
    | some v => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, (h v).mp hx, rfl⟩)
  constructor
  · simpa only [Finset.card_image_of_injective _ (Option.some_injective V)] using Finset.card_le_card hsub
  · have hc := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
    simpa only [Finset.card_image_of_injective _ (Option.some_injective V)] using hc

lemma restrict_out_degree (v : V) :
    O.restrict.outDegree v ≤ O.outDegree (some v) ∧
      O.outDegree (some v) ≤ O.restrict.outDegree v + 1 := by
  have h := option_row_card (O.outNeighbors (some v)) (O.restrict.outNeighbors v) (by
    intro w
    simp [Orientation.outNeighbors, restrict])
  simpa only [Orientation.out_card] using h

lemma restrict_in_degree (v : V) :
    O.restrict.inDegree v ≤ O.inDegree (some v) ∧
      O.inDegree (some v) ≤ O.restrict.inDegree v + 1 := by
  have h := option_row_card (O.inNeighbors (some v)) (O.restrict.inNeighbors v) (by
    intro w
    simp [Orientation.inNeighbors, restrict])
  simpa only [Orientation.in_card] using h

/-- Audited floor/ceiling bounds, after deleting the auxiliary edge if present. -/
lemma restrict_balanced_bounds (hO : O.Balanced) (v : V) :
    G.degree v / 2 ≤ O.restrict.outDegree v ∧ O.restrict.outDegree v ≤ (G.degree v + 1) / 2 := by
  have ho := O.restrict_out_degree v
  have hi := O.restrict_in_degree v
  have hb := hO (some v)
  have hs := O.restrict.out_add_in v
  omega
end Orientation

/-- A once-fixed balanced orientation of an arbitrary finite simple graph.
The result is constructed without any probability/sample argument. -/
theorem exists_balanced_orientation (G : SimpleGraph V) :
    ∃ O : Orientation G, ∀ v,
      G.degree v / 2 ≤ O.outDegree v ∧ O.outDegree v ≤ (G.degree v + 1) / 2 := by
  obtain ⟨O, hO⟩ := exists_even_orientation (oddAugment G) (oddAugment_even G)
  exact ⟨O.restrict, O.restrict_balanced_bounds hO⟩

/-- Canonical noncomputable choice made BEFORE the sample is an argument. -/
def fixedOrientation (G : SimpleGraph V) : Orientation G :=
  Classical.choose (exists_balanced_orientation G)

lemma fixedOrientation_bounds (G : SimpleGraph V) (v : V) :
    G.degree v / 2 ≤ (fixedOrientation G).outDegree v ∧
      (fixedOrientation G).outDegree v ≤ (G.degree v + 1) / 2 :=
  Classical.choose_spec (exists_balanced_orientation G) v

end StarWindowOrientation
