import Submission.StarWindowPunctureGeometry

/-!
# Exact relabeling and nested-induced identities for current reservoirs

A survivor is always a subtype. Equivalences below transport energy, ordinary
variance and degree without adding old isolated labels to a gap assertion.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowInduced
open StarWindow StarWindowPuncture
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma mean_equiv (e : V ≃ W) (f : W → ℝ) :
    setMean Finset.univ (fun v => f (e v)) = setMean Finset.univ f := by
  simp only [setMean, Finset.card_univ, e.sum_comp, Fintype.card_congr e]

lemma variance_equiv (e : V ≃ W) (f : W → ℝ) :
    variance Finset.univ (fun v => f (e v)) = variance Finset.univ f := by
  unfold variance
  rw [mean_equiv e f]
  exact e.sum_comp (fun w => (f w - setMean Finset.univ f) ^ 2)

lemma energy_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (f : W → ℝ) :
    energy G (fun v => f (e v)) = energy H f := by
  unfold energy starEnergy
  congr 1
  calc
    (∑ v, ∑ w, edgeEnergy G (fun v => f (e v)) v w) =
        ∑ v, ∑ w, edgeEnergy H f (e v) (e w) := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      simp only [edgeEnergy]
      simp only [e.map_adj_iff]
    _ = _ := by
      change (∑ v, ∑ w, edgeEnergy H f (e.toEquiv v) (e.toEquiv w)) = _
      simp only [e.toEquiv.sum_comp]
      exact e.toEquiv.sum_comp (fun v => ∑ w, edgeEnergy H f v w)

/-- Transport of the actual absolute gap along a genuine graph isomorphism. -/
lemma gap_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) {g : ℝ}
    (h : HasGap G g) : HasGap H g := by
  intro f
  have hh := h (fun v => f (e v))
  rw [energy_iso e f] at hh
  change g * variance Finset.univ (fun v => f (e.toEquiv v)) ≤ energy H f at hh
  rwa [variance_equiv e.toEquiv f] at hh

abbrev Vertex (U : Finset V) := {v : V // v ∈ U}
abbrev graph (G : SimpleGraph V) (U : Finset V) := G.induce (U : Set V)

/-- Delete precisely the current selected labels, and flatten back to original labels. -/
def remaining (U : Finset V) (x : Vertex U → Bool) : Finset V :=
  U.filter (fun v => ∀ hv : v ∈ U, x ⟨v, hv⟩ = false)

lemma mem_remaining (U : Finset V) (x : Vertex U → Bool) (v : V) :
    v ∈ remaining U x ↔ ∃ hv : v ∈ U, x ⟨v, hv⟩ = false := by
  simp only [remaining, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2 h.1⟩
  · exact fun h => ⟨h.1, fun _ => h.2⟩

lemma remaining_subset (U : Finset V) (x : Vertex U → Bool) : remaining U x ⊆ U :=
  Finset.filter_subset _ _

/-- The explicit subtype injection is bijective onto exactly the remaining labels. -/
def remainingEquiv (U : Finset V) (x : Vertex U → Bool) :
    Survivor (selected x) ≃ Vertex (remaining U x) where
  toFun v := ⟨v.1.1, (mem_remaining U x _).mpr ⟨v.1.2, by
    have hv := v.2
    simpa only [mem_selected, Bool.not_eq_true] using hv⟩⟩
  invFun v := ⟨⟨v.1, (remaining_subset U x) v.2⟩, by
    have hv := (mem_remaining U x v.1).mp v.2
    simpa only [mem_selected, hv.2, Bool.false_eq_true, not_false_eq_true]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- No graph approximation occurs when consecutive survivor subtypes are flattened. -/
def remainingIso (G : SimpleGraph V) (U : Finset V) (x : Vertex U → Bool) :
    survivorGraph (graph G U) (selected x) ≃g graph G (remaining U x) where
  toEquiv := remainingEquiv U x
  map_rel_iff' := by intro v w; rfl

lemma remaining_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : Vertex U → Bool) (v : Survivor (selected x)) :
    (graph G (remaining U x)).degree (remainingEquiv U x v) =
      (survivorGraph (graph G U) (selected x)).degree v :=
  (remainingIso G U x).degree_eq v

lemma remaining_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x : Vertex U → Bool) (f : Vertex (remaining U x) → ℝ) :
    energy (survivorGraph (graph G U) (selected x)) (fun v => f (remainingEquiv U x v)) =
      energy (graph G (remaining U x)) f :=
  energy_iso (remainingIso G U x) f

lemma remaining_variance (U : Finset V) (x : Vertex U → Bool)
    (f : Vertex (remaining U x) → ℝ) :
    variance Finset.univ (fun v => f (remainingEquiv U x v)) = variance Finset.univ f :=
  variance_equiv (remainingEquiv U x) f

/-- Inducing on all current labels is just a relabeling, not a changed reference. -/
def univIso (G : SimpleGraph V) : G ≃g graph G Finset.univ where
  toEquiv :=
    { toFun := fun v => ⟨v, Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := by intro v w; rfl

end StarWindowInduced
