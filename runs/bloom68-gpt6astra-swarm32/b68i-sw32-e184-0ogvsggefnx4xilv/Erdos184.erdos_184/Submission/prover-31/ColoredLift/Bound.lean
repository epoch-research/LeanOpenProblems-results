import Submission.ColoredLift.Dyadic

/-!
# A local colored-lift decomposition theorem

A properly edge-colored simple graph on `k` original vertices has an exact
cycle-and-single-edge decomposition of its incidence lift with at most
`100 * k * (Nat.log 2 (k + 2) + 1)^2` pieces. The number of color vertices is
absent from the bound. The final theorem accepts a color map defined only on
the edge subtype, and includes empty vertex and color types.
-/

namespace ColoredLift

open SimpleGraph

variable {A B : Type*}

/-- The explicit bound for this local supporting theorem. -/
def bound (k : ℕ) : ℕ := 100 * k * (Nat.log 2 (k + 2) + 1) ^ 2

lemma two_log_budget_le_bound (k : ℕ) :
    phaseBudget k * Nat.log 2 k + 6 * k ≤ bound k := by
  let t := Nat.log 2 (k + 2)
  have h₁ : Nat.log 2 k ≤ t := Nat.log_mono_right (by omega)
  have h₂ : Nat.log 2 (2 * k) ≤ t + 1 := by
    calc
      Nat.log 2 (2 * k) ≤ Nat.log 2 ((k + 2) * 2) := Nat.log_mono_right (by omega)
      _ = t + 1 := Nat.log_mul_base (by decide) (by omega)
  have hp : phaseBudget k ≤ (4 * (t + 1) + 10) * k := by
    dsimp only [phaseBudget, cleanupBudget]
    nlinarith [Nat.mul_le_mul_right k h₂]
  calc
    phaseBudget k * Nat.log 2 k + 6 * k ≤ ((4 * (t + 1) + 10) * k) * t + 6 * k :=
      Nat.add_le_add_right (Nat.mul_le_mul hp h₁) _
    _ = k * ((4 * (t + 1) + 10) * t + 6) := by ring
    _ ≤ k * (100 * (t + 1) ^ 2) := Nat.mul_le_mul_left k (by nlinarith)
    _ = bound k := by dsimp [bound, t]; ring

/-- Packaged version of the local bound for a total color map. -/
theorem decomposition_bound [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c) :
    HasDecomposition (graph H c) (bound (Fintype.card A)) :=
  (decomposition_two_logs H c hp).mono (two_log_budget_le_bound _)

open scoped Classical in
/-- Exact finite cycle-and-edge decomposition of the lift of a total proper coloring. -/
theorem exists_decomposition_total [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : Sym2 A → B) (hp : Proper H c) :
    ∃ D : Finset (graph H c).Subgraph,
      (∀ K ∈ D, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (graph H c) D ∧
      D.card ≤ 100 * Fintype.card A * (Nat.log 2 (Fintype.card A + 2) + 1) ^ 2 :=
  decomposition_bound H c hp

/-- Properness for a color map defined only on actual edges: every color class
is a matching, because two incident edges of the same color must coincide. -/
def ProperEdgeColoring (H : SimpleGraph A) (c : H.edgeSet → B) : Prop :=
  ∀ (e f : H.edgeSet) (a : A), a ∈ e.val → a ∈ f.val → c e = c f → e = f

/-- Extend an edge-subtype coloring, assigning an arbitrary unused default off the edge set. -/
noncomputable def extendColor [Nonempty B] (H : SimpleGraph A) (c : H.edgeSet → B) :
    Sym2 A → B := by
  classical
  exact fun e => if he : e ∈ H.edgeSet then c ⟨e, he⟩ else Classical.choice inferInstance

@[simp] lemma extendColor_edge [Nonempty B] (H : SimpleGraph A) (c : H.edgeSet → B)
    (e : H.edgeSet) : extendColor H c e.val = c e := by
  classical
  simp only [extendColor, dif_pos e.property]

lemma extendColor_proper [Nonempty B] {H : SimpleGraph A} {c : H.edgeSet → B}
    (hp : ProperEdgeColoring H c) : Proper H (extendColor H c) := by
  intro e f he hf a hae haf hc
  have hc' : c ⟨e, he⟩ = c ⟨f, hf⟩ := by simpa only [extendColor, dif_pos he, dif_pos hf] using hc
  exact congrArg Subtype.val (hp ⟨e, he⟩ ⟨f, hf⟩ a hae haf hc')

lemma edgeColorGraph_eq_extend [Nonempty B] (H : SimpleGraph A) (c : H.edgeSet → B) :
    edgeColorGraph H c = graph H (extendColor H c) := by
  rw [← edgeColorGraph_eq]
  congr 1
  funext e
  exact (extendColor_edge H c e).symm

lemma edgeColorGraph_eq_bot_of_isEmpty [IsEmpty B] (H : SimpleGraph A)
    (c : H.edgeSet → B) : edgeColorGraph H c = ⊥ := by
  ext (a | b) (a' | b')
  · rfl
  · exact isEmptyElim b'
  · exact isEmptyElim b
  · exact isEmptyElim b

open scoped Classical in
/-- Exact edge doubling for a proper coloring defined on the actual edge subtype. -/
theorem card_edgeColorGraph_edges [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    (edgeColorGraph H c).edgeFinset.card = 2 * H.edgeFinset.card := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    let : IsEmpty H.edgeSet := ⟨fun e => isEmptyElim (c e)⟩
    rw [edgeColorGraph_eq_bot_of_isEmpty]
    simp [edgeFinset_card]
  | inr hB =>
    let : Nonempty B := hB
    rw [edgeColorGraph_eq_extend]
    exact card_graph_edges (extendColor_proper hp)

/-- Main local supporting theorem, packaged for colors on the edge subtype. -/
theorem edgeColoring_decomposition_bound [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    HasDecomposition (edgeColorGraph H c) (bound (Fintype.card A)) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    let : IsEmpty B := hB
    rw [edgeColorGraph_eq_bot_of_isEmpty]
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [IsDecomposition]
  | inr hB =>
    let : Nonempty B := hB
    rw [edgeColorGraph_eq_extend]
    exact decomposition_bound H (extendColor H c) (extendColor_proper hp)

open scoped Classical in
/-- **Local colored-lift theorem.** For any finite disjoint vertex roles `A` and `B`,
properly color the edges of a simple graph on `A` by elements of `B`. The graph
with edges from each original endpoint to its edge color admits an exact finite
cycle-and-single-edge decomposition with the stated bound depending only on `|A|`. -/
theorem exists_decomposition [Fintype A] [Fintype B]
    (H : SimpleGraph A) (c : H.edgeSet → B) (hp : ProperEdgeColoring H c) :
    ∃ D : Finset (edgeColorGraph H c).Subgraph,
      (∀ K ∈ D, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      IsDecomposition (edgeColorGraph H c) D ∧
      D.card ≤ 100 * Fintype.card A * (Nat.log 2 (Fintype.card A + 2) + 1) ^ 2 :=
  edgeColoring_decomposition_bound H c hp

end ColoredLift
