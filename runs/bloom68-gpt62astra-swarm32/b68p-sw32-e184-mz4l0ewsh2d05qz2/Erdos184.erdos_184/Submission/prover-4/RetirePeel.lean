import FormalConjecturesUtil

/-! # Lifting local dense-set retirement to an ambient graph

If a subgraph of an induced block pays for all edges inside `X`, the remaining
edges at `X` form a bipartite graph on `X` and its neighbors. This lemma keeps
the full complement graph, so induction can still account for degree loss.
-/

namespace Erdos184Aux
open SimpleGraph
open scoped Classical

universe u

/-- Turn a subgraph covering the `X-X` edges in a local induced core into a
retirement step.  This statement is abstract in the decomposition cost. -/
theorem retire_core_abstract
    (c : {T : Type u} → [Fintype T] → SimpleGraph T → ℕ)
    (hsplit : ∀ {T : Type u} [Fintype T] {K H : SimpleGraph T}, K ≤ H →
      c H ≤ c K + c (H \ K))
    (hmap : ∀ {T P : Type u} [Fintype T] [Fintype P] (K : SimpleGraph T) (f : T ↪ P),
      c (K.map f) = c K)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (X Q B : Finset V)
    (hXQ : X ⊆ Q) (hXB : X ⊆ B)
    (hN : ∀ v ∈ X, ∀ w, G.Adj v w → w ∈ B)
    (J : SimpleGraph (Q : Set V)) (hJ : J ≤ G.induce (Q : Set V))
    (hcovers : ∀ {v w : (Q : Set V)}, v.val ∈ X → w.val ∈ X → G.Adj v.val w.val → J.Adj v w)
    (b : ℕ)
    (hb : ∀ (T : SimpleGraph (B : Set V)) (col : B → Bool),
      (∀ {v w}, T.Adj v w → col v ≠ col w) → c T ≤ b * B.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.support ⊆ ((X : Set V)ᶜ) ∧
      c G ≤ c J + b * B.card + c H := by
  classical
  let K : SimpleGraph V := J.spanningCoe
  have hKG : K ≤ G := (map_le_iff_le_comap _ _ _).mpr hJ
  have hin {v w : V} (hv : v ∈ X) (hw : w ∈ X) (ha : G.Adj v w) : K.Adj v w :=
    ⟨ha.ne, ⟨v, hXQ hv⟩, ⟨w, hXQ hw⟩, hcovers hv hw ha, rfl, rfl⟩
  let T := G \ K
  let L := T.between (X : Set V) ((X : Set V)ᶜ)
  have hLT : L ≤ T := between_le
  have hLB : L.support ⊆ (B : Set V) := by
    intro v ⟨w, hadj⟩
    rcases (between_adj.mp hadj) with ⟨⟨ha, _⟩, h | h⟩
    · exact hXB h.1
    · exact hN w h.2 v ha.symm
  have hcolor {v w : (B : Set V)} (h : (L.induce (B : Set V)).Adj v w) :
      decide (v.val ∈ X) ≠ decide (w.val ∈ X) := by
    have h' : L.Adj v.val w.val := h
    rcases (between_adj.mp h').2 with h' | h'
    · obtain ⟨hv,hw⟩ := h'; simp [show v.val ∈ X from hv, show w.val ∉ X from hw]
    · obtain ⟨hv,hw⟩ := h'; simp [show v.val ∉ X from hv, show w.val ∈ X from hw]
  have heq : (L.induce (B : Set V)).spanningCoe = L := (L.spanningCoe_induce_eq_self _).mpr hLB
  have hcb : c L ≤ b * B.card := calc
    c L = c ((L.induce (B : Set V)).spanningCoe) := congrArg _ heq.symm
    _ = _ := hmap _ _
    _ ≤ _ := hb _ _ (fun h ↦ hcolor h)
  let H := T \ L
  have hHG : H ≤ G := sdiff_le.trans sdiff_le
  have hHsupp : H.support ⊆ ((X : Set V)ᶜ) := by
    intro v ⟨w, ha⟩
    change v ∉ X
    intro hv
    have hat : T.Adj v w := ha.1
    have hw : w ∉ X := fun hw ↦ hat.2 (hin hv hw hat.1)
    exact ha.2 ⟨hat, Or.inl ⟨hv, hw⟩⟩
  refine ⟨H, hHG, hHsupp, ?_⟩
  have hk := hsplit hKG
  have hl := hsplit hLT
  change c G ≤ c K + c T at hk
  change c T ≤ c L + c H at hl
  have hkcost : c K = c J := hmap _ _
  omega

/-- The version which returns the smaller graph on the actual complement, for
vertex-count induction. -/
theorem retire_core_smaller
    (c : {T : Type u} → [Fintype T] → SimpleGraph T → ℕ)
    (hsplit : ∀ {T : Type u} [Fintype T] {K H : SimpleGraph T}, K ≤ H →
      c H ≤ c K + c (H \ K))
    (hmap : ∀ {T P : Type u} [Fintype T] [Fintype P] (K : SimpleGraph T) (f : T ↪ P),
      c (K.map f) = c K)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (X Q B : Finset V)
    (hXQ : X ⊆ Q) (hXB : X ⊆ B)
    (hN : ∀ v ∈ X, ∀ w, G.Adj v w → w ∈ B)
    (J : SimpleGraph (Q : Set V)) (hJ : J ≤ G.induce (Q : Set V))
    (hcovers : ∀ {v w : (Q : Set V)}, v.val ∈ X → w.val ∈ X → G.Adj v.val w.val → J.Adj v w)
    (b : ℕ)
    (hb : ∀ (T : SimpleGraph (B : Set V)) (col : B → Bool),
      (∀ {v w}, T.Adj v w → col v ≠ col w) → c T ≤ b * B.card) :
    ∃ H : SimpleGraph ((X : Set V)ᶜ : Set V), H ≤ G.induce ((X : Set V)ᶜ) ∧
      c G ≤ c H + c J + b * B.card := by
  classical
  obtain ⟨H, hHG, hs, h⟩ := retire_core_abstract c hsplit hmap G X Q B hXQ hXB hN J hJ hcovers b hb
  refine ⟨H.induce ((X : Set V)ᶜ), fun _ _ ha ↦ hHG ha, ?_⟩
  have heq := (H.spanningCoe_induce_eq_self ((X : Set V)ᶜ)).mpr hs
  have e : c (H.induce ((X : Set V)ᶜ)) = c H := (hmap _ _).symm.trans (congrArg _ heq)
  rw [e]
  omega

end Erdos184Aux
