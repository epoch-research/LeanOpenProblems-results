import FormalConjecturesUtil

namespace E74

open SimpleGraph
universe u v
variable {V : Type u} {W : Type v}

/-- Ordered monochromatic edges. Counting both orientations avoids quotient bookkeeping. -/
def defects (G : SimpleGraph V) (p : V → Bool) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ p e.1 = p e.2}

noncomputable def cost (G : SimpleGraph V) (p : V → Bool) : ℕ :=
  (defects G p).ncard

noncomputable def beta (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (cost G))

lemma beta_le_cost (G : SimpleGraph V) (p : V → Bool) : beta G ≤ cost G p :=
  Nat.sInf_le ⟨p, rfl⟩

lemma exists_optimal (G : SimpleGraph V) : ∃ p : V → Bool, cost G p = beta G :=
  Nat.sInf_mem (Set.range_nonempty (cost G))

/-- The bipartite part of a graph associated with a binary assignment. -/
def goodGraph (G : SimpleGraph V) (p : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ p x ≠ p y
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.irrefl h.1⟩

@[simp] lemma goodGraph_adj (G : SimpleGraph V) (p : V → Bool) (x y : V) :
    (goodGraph G p).Adj x y ↔ G.Adj x y ∧ p x ≠ p y := Iff.rfl

lemma cost_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (p : V → Bool) :
    cost G p ≤ cost H p :=
  Set.ncard_le_ncard (fun _ he => ⟨h he.1, he.2⟩)

lemma beta_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : beta G ≤ beta H := by
  obtain ⟨p, hp⟩ := exists_optimal H
  exact (beta_le_cost G p).trans ((cost_mono h p).trans_eq hp)

lemma cost_pull_le [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f)
    (hG : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) (p : W → Bool) :
    cost G (p ∘ f) ≤ cost H p := by
  let F : V × V → W × W := fun e => (f e.1, f e.2)
  have hF : Function.Injective F := fun a b hab => Prod.ext
    (hf (congrArg Prod.fst hab)) (hf (congrArg Prod.snd hab))
  rw [cost, ← Set.ncard_image_of_injective (defects G (p ∘ f)) hF]
  exact Set.ncard_le_ncard (by rintro e ⟨a, ha, rfl⟩; exact ⟨hG ha.1, ha.2⟩)

lemma beta_map_le [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f)
    (hG : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) : beta G ≤ beta H := by
  obtain ⟨p, hp⟩ := exists_optimal H
  exact (beta_le_cost G (p ∘ f)).trans ((cost_pull_le G H f hf hG p).trans_eq hp)

lemma beta_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    beta (G.induce S) ≤ beta G :=
  beta_map_le _ _ Subtype.val Subtype.val_injective (fun {_ _} h => h)

lemma beta_eq_zero_colorable [Finite V] (G : SimpleGraph V) (h : beta G = 0) :
    G.Colorable 3 := by
  obtain ⟨p, hp⟩ := exists_optimal G
  have hz : defects G p = ∅ := (Set.ncard_eq_zero).mp (hp.trans h)
  refine ⟨Coloring.mk (fun x => if p x then (1 : Fin 3) else 0) ?_⟩
  intro x y hxy he
  have hpne : p x ≠ p y := by
    intro heq
    have : (x,y) ∈ defects G p := ⟨hxy, heq⟩
    simpa [hz] using this
  cases hx : p x <;> cases hy : p y <;> simp_all

/-- An induced finite witness for a cut-budget lower bound. -/
def Witness (G : SimpleGraph V) (k N : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ N ∧ k ≤ beta (G.induce (S : Set V))

lemma Witness.mono {G : SimpleGraph V} {k N N' : ℕ}
    (h : Witness G k N) (hN : N ≤ N') : Witness G k N' := by
  obtain ⟨S, hS, hk⟩ := h
  exact ⟨S, hS.trans hN, hk⟩

end E74
