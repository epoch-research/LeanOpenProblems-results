import Submission.Base

/-! # Choosing slow test functions and passing from finite to infinite colourings -/

open Filter SimpleGraph

namespace Erdos74Tools

/-- A divergent upper budget that is at most `k` throughout the prescribed `k`-th range. -/
theorem exists_slow_budget (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  classical
  have h (n : ℕ) : ∃ k, n ≤ max k (B k) := ⟨n, le_max_left ..⟩
  let f := fun n ↦ Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, fun k n hn ↦ Nat.find_min' (h n) (hn.trans (le_max_right ..))⟩
  intro b
  let M := (Finset.range b).sup fun k ↦ max k (B k)
  refine ⟨M+1, fun n hn ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hsmall : max (f n) (B (f n)) ≤ M := Finset.le_sup (f := fun k ↦ max k (B k))
    (Finset.mem_range.mpr hlt)
  exact (Nat.not_succ_le_self M) (hn.trans ((Nat.find_spec (h n)).trans hsmall))

/-- Restrict the local deletion property along a vertex embedding (in particular,
    to a subgraph of a finite induced subgraph). -/
theorem good_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (i : W ↪ V)
    (hi : ∀ {u v}, H.Adj u v → G.Adj (i u) (i v)) {f : ℕ → ℕ}
    (h : ∀ X : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f X.card ∧ ∃ b, Good G X D b)
    (T : Finset W) : ∃ E : Finset (Sym2 W), E.card ≤ f T.card ∧ ∃ c, Good H T E c := by
  classical
  obtain ⟨D,hD,b,hb⟩ := h (T.map i)
  let E := D.preimage i.sym2Map i.sym2Map.injective.injOn
  refine ⟨E, ?_, b ∘ i, ?_⟩
  · exact (Finset.card_le_card_of_injOn i.sym2Map (fun _ he ↦ Finset.mem_preimage.mp he)
      i.sym2Map.injective.injOn).trans (by simpa using hD)
  · intro u hu v hv hadj he
    exact hb _ (Finset.mem_map.mpr ⟨_,hu,rfl⟩) _ (Finset.mem_map.mpr ⟨_,hv,rfl⟩) (hi hadj)
      (fun huv ↦ he (Finset.mem_preimage.mpr huv))

/-- Pass from colourings on arbitrary finite vertex sets to a colouring of the graph. -/
theorem colorable_of_induces {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (h : ∀ X : Finset V, (G.induce (X : Set V)).Colorable n) : G.Colorable n := by
  classical
  let c (X : Finset V) : X → Fin n := (h X).some
  obtain ⟨a, ha⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin n) c
  refine ⟨Coloring.mk a ?_⟩
  intro x y hxy
  let X : Finset V := {x,y}
  have hx : x ∈ X := by simp [X]
  have hy : y ∈ X := by simp [X]
  obtain ⟨t, ht, hat⟩ := ha X
  rw [hat ⟨x,hx⟩, hat ⟨y,hy⟩]
  exact (h t).some.valid hxy

end Erdos74Tools
