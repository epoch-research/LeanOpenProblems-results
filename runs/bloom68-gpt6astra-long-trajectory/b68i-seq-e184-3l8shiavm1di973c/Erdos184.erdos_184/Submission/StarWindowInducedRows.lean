import Submission.StarWindowInducedGeometry
import Submission.StarWindowHalfLaw
import Submission.StarWindowCoreGraph

/-!
# Current rows and original-label injections

All counts here are actual induced degrees or actual terminal-access rows.
Nested subtypes are flattened only by proved graph isomorphisms.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowInduced
open StarWindow StarWindowPuncture StarWindowHalf StarWindowBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma selected_full : selected (full : V → Bool) = Finset.univ := by
  ext v
  simp [full]

lemma selected_complement (x : V → Bool) : selected (complement x) = (selected x)ᶜ := by
  ext v
  cases hx : x v <;> simp [complement, hx]

lemma selected_thin (x y : V → Bool) :
    selected (thin x y) = remaining (selected x) (fun v => y v) := by
  ext v
  simp only [mem_selected, thin, Bool.and_eq_true, Bool.not_eq_true, mem_remaining]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by simpa using hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by simpa using hy⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact current induced degree equals the chosen original current-neighbor row. -/
lemma degree_selected (x : V → Bool) (v : Vertex (selected x)) :
    ((graph G (selected x)).degree v : ℝ) = count (G.neighborFinset v) x := by
  rw [degree_induce_eq_degreeWithin]
  rw [count_eq_card]
  congr 1
  unfold degreeWithin
  congr 1
  ext w
  simp [Finset.mem_inter, mem_selected]

/-- Actual terminal access into the bulk; a terminal need not itself belong to U. -/
def access (U : Finset V) (t : V) : Finset (Vertex U) :=
  Finset.univ.filter (fun v => G.Adj t v)

lemma mem_access (U : Finset V) (t : V) (v : Vertex U) :
    v ∈ access G U t ↔ G.Adj t v := by simp [access]

lemma access_card (U : Finset V) (t : V) :
    (access G U t).card = degreeWithin G U t := by
  unfold degreeWithin
  apply Finset.card_bij (fun (v : Vertex U) _ => (v : V))
  · intro v hv
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_access G U t v).mp hv), v.2⟩
  · intro v _ w _ he
    exact Subtype.ext he
  · intro v hv
    refine ⟨⟨v, (Finset.mem_inter.mp hv).2⟩, ?_, rfl⟩
    exact (mem_access G U t _).mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hv).1)

/-- Original-label image of a set of bulk labels. -/
def labels (U : Finset V) (S : Finset (Vertex U)) : Finset V := S.image Subtype.val

lemma labels_subset (U : Finset V) (S : Finset (Vertex U)) : labels U S ⊆ U := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact w.2

lemma labels_univ (U : Finset V) : labels U Finset.univ = U := by
  ext v
  simp [labels]

lemma labels_union (U : Finset V) (S T : Finset (Vertex U)) :
    labels U (S ∪ T) = labels U S ∪ labels U T := Finset.image_union _ _

lemma labels_disjoint (U : Finset V) {S T : Finset (Vertex U)} (h : Disjoint S T) :
    Disjoint (labels U S) (labels U T) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw
  have hh : b = a := Subtype.ext he
  exact Finset.disjoint_left.mp h ha (hh ▸ hb)

/-- Explicit bijection from a twice-induced label to its original label. -/
def labelsEquiv (U : Finset V) (S : Finset (Vertex U)) : Vertex S ≃ Vertex (labels U S) :=
  Equiv.ofBijective (fun v : Vertex S =>
    (⟨v.1.1, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩ : Vertex (labels U S))) (by
    constructor
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Vertex (labels U S) => z.val) he
    · intro v
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp v.2
      exact ⟨⟨w, hw⟩, Subtype.ext he⟩)

def labelsIso (U : Finset V) (S : Finset (Vertex U)) :
    graph (graph G U) S ≃g graph G (labels U S) where
  toEquiv := labelsEquiv U S
  map_rel_iff' := by intro v w; rfl

/-- A selected-access count is EXACTLY the current ambient graph's access to
that selected original-label set. This is not a stationary-mean estimate. -/
lemma count_access (U : Finset V) (t : V) (x : Vertex U → Bool) :
    count (access G U t) x = (degreeWithin G (labels U (selected x)) t : ℝ) := by
  rw [count_eq_card]
  congr 1
  unfold degreeWithin
  apply Finset.card_bij (fun (v : Vertex U) _ => (v : V))
  · intro v hv
    obtain ⟨ha, hx⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_access G U t v).mp ha),
      Finset.mem_image.mpr ⟨v, (mem_selected x v).mpr hx, rfl⟩⟩
  · intro v _ w _ he
    exact Subtype.ext he
  · intro v hv
    obtain ⟨ha, hm⟩ := Finset.mem_inter.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨w, Finset.mem_filter.mpr ⟨(mem_access G U t w).mpr
      ((G.mem_neighborFinset _ _).mp ha), (mem_selected x w).mp hw⟩, rfl⟩

end StarWindowInduced
