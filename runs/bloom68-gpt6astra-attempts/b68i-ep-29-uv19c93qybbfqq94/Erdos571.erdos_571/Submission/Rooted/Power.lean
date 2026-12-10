import Submission.Rooted.Basic

/-! # Clean rooted powers

Roots are shared, while both nonroots and edge labels carry a copy index.  Root
independence is exactly what ensures that edge labels in different copies do not
collapse to the same simple edge.
-/

namespace Erdos571.Rooted.Graph

open Function Finset

variable (F : Graph) (t : ℕ)

/-- Insert one original vertex in the specified copy. -/
def copyVertex (i : Fin t) : F.Vertex → F.Root ⊕ (Fin t × F.Nonroot)
  | .inl r => .inl r
  | .inr n => .inr (i, n)

/-- Forget the copy index; roots were shared to begin with. -/
def forgetCopy : F.Root ⊕ (Fin t × F.Nonroot) → F.Vertex
  | .inl r => .inl r
  | .inr (_, n) => .inr n

@[simp] theorem forget_copy (i : Fin t) (v : F.Vertex) :
    F.forgetCopy t (F.copyVertex t i v) = v := by cases v <;> rfl

theorem copyVertex_injective (i : Fin t) : Injective (F.copyVertex t i) :=
  Function.LeftInverse.injective (F.forget_copy t i)

/-- The incidence presentation of the clean power. -/
def powerEnds : Incidence (F.Root ⊕ (Fin t × F.Nonroot)) (Fin t × F.Edge) where
  left e := F.copyVertex t e.1 (F.ends.left e.2)
  right e := F.copyVertex t e.1 (F.ends.right e.2)
  ne e h := F.ends.ne e.2 (F.copyVertex_injective t e.1 h)
  unique := by
    rintro ⟨i, e⟩ ⟨j, f⟩ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · have he : F.ends.left e = F.ends.left f := by
        simpa using congrArg (F.forgetCopy t) h₁
      have hf : F.ends.right e = F.ends.right f := by
        simpa using congrArg (F.forgetCopy t) h₂
      have hef := F.ends.unique e f (Or.inl ⟨he, hf⟩)
      subst f
      have hij : i = j := by
        rcases F.independent e with ⟨n, hn⟩ | ⟨n, hn⟩
        · simpa [hn, copyVertex] using congrArg (fun x => x) h₁
        · simpa [hn, copyVertex] using congrArg (fun x => x) h₂
      subst j
      rfl
    · have he : F.ends.left e = F.ends.right f := by
        simpa using congrArg (F.forgetCopy t) h₁
      have hf : F.ends.right e = F.ends.left f := by
        simpa using congrArg (F.forgetCopy t) h₂
      have hef := F.ends.unique e f (Or.inr ⟨he, hf⟩)
      subst f
      exact (F.ends.ne e he).elim

/-- The clean rooted power `F^t`.  It is defined even for `t = 0`. -/
def power : Graph where
  Root := F.Root
  Nonroot := Fin t × F.Nonroot
  Edge := Fin t × F.Edge
  rootFintype := inferInstance
  nonrootFintype := inferInstance
  edgeFintype := inferInstance
  ends := F.powerEnds t
  independent := by
    rintro ⟨i, e⟩
    rcases F.independent e with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact Or.inl ⟨(i, n), by simp [powerEnds, hn, copyVertex]⟩
    · exact Or.inr ⟨(i, n), by simp [powerEnds, hn, copyVertex]⟩

@[simp] theorem power_a : (F.power t).a = t * F.a := by
  change Fintype.card (Fin t × F.Nonroot) = t * Fintype.card F.Nonroot
  rw [Fintype.card_prod, Fintype.card_fin]

@[simp] theorem power_b : (F.power t).b = t * F.b := by
  change Fintype.card (Fin t × F.Edge) = t * Fintype.card F.Edge
  rw [Fintype.card_prod, Fintype.card_fin]

@[simp] theorem power_r : (F.power t).r = F.r := rfl

@[simp] theorem card_power_vertex : Fintype.card (F.power t).Vertex = F.r + t * F.a := by
  rw [card_vertex, power_a, power_r]

/-- The inclusion of an individual rooted copy in the clean power. -/
def copyHom (i : Fin t) : F.toSimpleGraph →g (F.power t).toSimpleGraph where
  toFun := F.copyVertex t i
  map_rel' := by
    rintro u v ⟨e, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · exact ⟨(i, e), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, e), Or.inr ⟨rfl, rfl⟩⟩

/-- Copy-forgetting is a graph homomorphism, although not an embedding. -/
def forgetHom : (F.power t).toSimpleGraph →g F.toSimpleGraph where
  toFun := F.forgetCopy t
  map_rel' := by
    rintro u v ⟨⟨i, e⟩, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · simpa [power, powerEnds] using F.ends.left_adj_right e
    · simpa [power, powerEnds] using (F.ends.left_adj_right e).symm

/-- Every copy preserves the specified side-colouring. -/
def powerColoring (c : F.Bicoloring) : (F.power t).Bicoloring where
  side := c.side ∘ F.forgetCopy t
  proper := by
    rintro ⟨i, e⟩
    simpa [power, powerEnds] using c.proper e

theorem power_bipartite (h : F.toSimpleGraph.IsBipartite) :
    (F.power t).toSimpleGraph.IsBipartite := by
  obtain ⟨c⟩ := h
  exact ⟨c.comp (F.forgetHom t)⟩

/-- Shared nonempty roots join the copies of a connected graph. -/
theorem power_connected (ht : 0 < t) (hr : Nonempty F.Root)
    (hF : F.toSimpleGraph.Connected) : (F.power t).toSimpleGraph.Connected := by
  obtain ⟨r⟩ := hr
  let i₀ : Fin t := ⟨0, ht⟩
  have reach (v : (F.power t).Vertex) :
      (F.power t).toSimpleGraph.Reachable v (.inl r) := by
    cases v with
    | inl s =>
      exact (hF (.inl s) (.inl r)).map (F.copyHom t i₀)
    | inr p =>
      exact (hF (.inr p.2) (.inl r)).map (F.copyHom t p.1)
  exact { preconnected := fun u v => (reach u).trans (reach v).symm
          nonempty := ⟨.inl r⟩ }

theorem power_admissible (h : F.Admissible) (ht : 0 < t) : (F.power t).Admissible where
  roots_nonempty := h.roots_nonempty
  nonroots_nonempty := by
    obtain ⟨n⟩ := h.nonroots_nonempty
    exact ⟨(⟨0, ht⟩, n)⟩
  connected := F.power_connected t ht h.roots_nonempty h.connected
  bipartite := F.power_bipartite t h.bipartite

/-- A finite bipartite power can always be relabeled onto `Fin`, with the exact
vertex count and an isomorphism rather than merely an unspecified containment. -/
theorem finite_bipartite_power (h : F.toSimpleGraph.IsBipartite) :
    ∃ G : SimpleGraph (Fin (F.r + t * F.a)), G.IsBipartite ∧
      Nonempty ((F.power t).toSimpleGraph ≃g G) := by
  let e := (Fintype.equivFin (F.power t).Vertex).trans (finCongr (F.card_power_vertex t))
  exact ⟨(F.power t).toSimpleGraph.map e, (F.power_bipartite t h).map e.toEmbedding,
    ⟨SimpleGraph.Iso.map e _⟩⟩

end Erdos571.Rooted.Graph
