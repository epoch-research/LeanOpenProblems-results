import Submission.Rooted.Balance

/-!
# The path-copy transfer into a two-apex augmentation

`Incidence.augmented m c` is A_(m+1): subdivide every core edge and attach every
original core vertex to the apex of its original side.  Unlike Ψ this includes
old roots among the attached vertices and always retains both apices.

The explicit embedding `psiPowerCopy` proves Ψ_(m+1)(F)^t ⊑ A_(m+1)(F^t).
It preserves the original copy index on old nonroots and every internal path
vertex, while identifying the retained Ψ-apices with the corresponding two
augmentation apices.  No connectedness or positivity is needed for the inclusion.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Rooted

open Function SimpleGraph

namespace Incidence

variable {V E : Type*} (I : Incidence V E) (m : ℕ) (c : V → Bool)

abbrev AugVertex := (SubVertex (V := V) (E := E) m) ⊕ Bool
abbrev AugEdge := SubEdge (E := E) m ⊕ V

/-- A_(m+1): subdivide all core edges, and attach all original vertices to the
two apices according to the original side-colouring. -/
def augmented : Incidence (AugVertex (V := V) (E := E) m) (AugEdge (V := V) (E := E) m) where
  left
    | .inl p => .inl ((I.subdivide m).left p)
    | .inr v => .inr (c v)
  right
    | .inl p => .inl ((I.subdivide m).right p)
    | .inr v => .inl (.inl v)
  ne := by
    rintro (p | v)
    · exact fun h => (I.subdivide m).ne p (Sum.inl.inj h)
    · simp
  unique := by
    rintro (p | v) (q | w) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact congrArg Sum.inl ((I.subdivide m).unique p q (Or.inl ⟨Sum.inl.inj h₁, Sum.inl.inj h₂⟩))
    · exact congrArg Sum.inl ((I.subdivide m).unique p q (Or.inr ⟨Sum.inl.inj h₁, Sum.inl.inj h₂⟩))
    · simp at h₁
    · simp at h₂
    · simp at h₁
    · simp at h₁
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inl.inj h₂))
    · simp at h₁

/-- The subdivided core is contained in its augmentation. -/
def augmentedCoreHom : (I.subdivide m).graph →g (I.augmented m c).graph where
  toFun := Sum.inl
  map_rel' := by
    rintro u v ⟨p, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · exact ⟨.inl p, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inl p, Or.inr ⟨rfl, rfl⟩⟩

/-- Every original core vertex, including every old root, has its apex edge. -/
theorem augmented_apex_adj (v : V) :
    (I.augmented m c).graph.Adj (.inr (c v)) (.inl (.inl v)) :=
  (I.augmented m c).left_adj_right (.inr v)

/-- Colouring the augmentation by chain parity, with each apex opposite its core side. -/
def augmentedSide : AugVertex (V := V) (E := E) m → Bool
  | .inl v => I.subColor m c v
  | .inr s => !(if m % 2 = 0 then s else false)

theorem augmented_bipartite (hc : ∀ e, c (I.left e) ≠ c (I.right e)) :
    (I.augmented m c).graph.IsBipartite := by
  apply (I.augmented m c).bipartite (I.augmentedSide m c)
  rintro (p | v)
  · exact I.subColor_proper m c hc p
  · change (!(if m % 2 = 0 then c v else false)) ≠ (if m % 2 = 0 then c v else false)
    cases (if m % 2 = 0 then c v else false) <;> decide

/-- Both apices have a neighbor when both original sides are used. -/
theorem augmented_connected (h : I.graph.Connected) (hc : Function.Surjective c) :
    (I.augmented m c).graph.Connected := by
  have hsub := I.subdivide_connected m h
  obtain ⟨v⟩ := h.nonempty
  have reach (w : SubVertex (V := V) (E := E) m) :
      (I.augmented m c).graph.Reachable (.inl (.inl v)) (.inl w) :=
    (hsub (.inl v) w).map (I.augmentedCoreHom m c)
  have allreach (w : AugVertex (V := V) (E := E) m) :
      (I.augmented m c).graph.Reachable (.inl (.inl v)) w := by
    cases w with
    | inl w => exact reach w
    | inr s =>
      obtain ⟨u, hu⟩ := hc s
      exact (reach (.inl u)).trans (by
        rw [← hu]
        exact (I.augmented_apex_adj m c u).symm.reachable)
  exact { preconnected := fun u w => (allreach u).symm.trans (allreach w)
          nonempty := ⟨.inl (.inl v)⟩ }

end Incidence

namespace Graph

variable (F : Graph) (c : F.Bicoloring) (m t : ℕ)

abbrev augmentedGraph : SimpleGraph (Incidence.AugVertex (V := F.Vertex) (E := F.Edge) m) :=
  (F.ends.augmented m c.side).graph

/-- Vertex-level path-copy transfer. -/
def psiPowerInto : ((F.psi c m).power t).Vertex ↪
    Incidence.AugVertex (V := (F.power t).Vertex) (E := (F.power t).Edge) m where
  toFun
    | .inl (.inl r) => .inl (.inl (.inl r))
    | .inl (.inr s) => .inr s.val
    | .inr (i, .inl n) => .inl (.inl (.inr (i, n)))
    | .inr (i, .inr (e, j)) => .inl (.inr ((i, e), j))
  inj' := by
    rintro ((r | s) | ⟨i, n | ⟨e, j⟩⟩) ((r' | s') | ⟨i', n' | ⟨e', j'⟩⟩) h <;>
      simp_all only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        Prod.mk.injEq, Subtype.val_inj]
    · have hi : i = i' := congrArg Prod.fst h
      have hn : n = n' := congrArg Prod.snd h
      subst i'; subst n'; rfl
    · have hi : i = i' := congrArg Prod.fst h.1
      have he : e = e' := congrArg Prod.snd h.1
      subst i'; subst e'
      simp_all

/-- Edge-level transfer: each apex edge goes to an apex edge; every position on
a core chain keeps its position and receives the same copy index as its edge. -/
def psiPowerEdgeInto : ((F.psi c m).power t).Edge →
    Incidence.AugEdge (V := (F.power t).Vertex) (E := (F.power t).Edge) m
  | (i, .inl n) => .inr (.inr (i, n))
  | (i, .inr (e, j)) => .inl ((i, e), j)

theorem psiPowerInto_left (p : ((F.psi c m).power t).Edge) :
    F.psiPowerInto c m t (((F.psi c m).power t).ends.left p) =
      ((F.power t).ends.augmented m (F.powerColoring t c).side).left (F.psiPowerEdgeInto c m t p) := by
  rcases p with ⟨i, n | ⟨e, j⟩⟩
  · rfl
  · change F.psiPowerInto c m t ((F.psi c m).copyVertex t i
        (F.subIntoPsi c m (F.ends.chainLeft m e j))) =
      Sum.inl ((F.power t).ends.chainLeft m (i, e) j)
    by_cases hj : j.val = 0
    · rw [Incidence.chainLeft, dif_pos hj, Incidence.chainLeft, dif_pos hj]
      cases h : F.ends.left e <;> simp [power, powerEnds, h, copyVertex, psiPowerInto, subIntoPsi]
    · rw [Incidence.chainLeft, dif_neg hj, Incidence.chainLeft, dif_neg hj]
      rfl

theorem psiPowerInto_right (p : ((F.psi c m).power t).Edge) :
    F.psiPowerInto c m t (((F.psi c m).power t).ends.right p) =
      ((F.power t).ends.augmented m (F.powerColoring t c).side).right (F.psiPowerEdgeInto c m t p) := by
  rcases p with ⟨i, n | ⟨e, j⟩⟩
  · rfl
  · change F.psiPowerInto c m t ((F.psi c m).copyVertex t i
        (F.subIntoPsi c m (F.ends.chainRight m e j))) =
      Sum.inl ((F.power t).ends.chainRight m (i, e) j)
    by_cases hj : j.val = m
    · rw [Incidence.chainRight, dif_pos hj, Incidence.chainRight, dif_pos hj]
      cases h : F.ends.right e <;> simp [power, powerEnds, h, copyVertex, psiPowerInto, subIntoPsi]
    · rw [Incidence.chainRight, dif_neg hj, Incidence.chainRight, dif_neg hj]
      rfl

/-- The promised explicit copy Ψ_(m+1)(F)^t → A_(m+1)(F^t). -/
def psiPowerCopy : ((F.psi c m).power t).toSimpleGraph.Copy
    ((F.power t).augmentedGraph (F.powerColoring t c) m) where
  toHom := {
    toFun := F.psiPowerInto c m t
    map_rel' := by
      rintro u v ⟨p, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
      · exact ⟨F.psiPowerEdgeInto c m t p, Or.inl ⟨F.psiPowerInto_left c m t p,
          F.psiPowerInto_right c m t p⟩⟩
      · exact ⟨F.psiPowerEdgeInto c m t p, Or.inr ⟨F.psiPowerInto_right c m t p,
          F.psiPowerInto_left c m t p⟩⟩ }
  injective' := (F.psiPowerInto c m t).injective

theorem psi_power_isContained_augmented : ((F.psi c m).power t).toSimpleGraph ⊑
    (F.power t).augmentedGraph (F.powerColoring t c) m := ⟨F.psiPowerCopy c m t⟩

/-- Ready-to-use transitivity interface for an upper-bound embedding construction. -/
theorem psi_power_isContained_of_augmented {W : Type*} (G : SimpleGraph W)
    (h : (F.power t).augmentedGraph (F.powerColoring t c) m ⊑ G) :
    ((F.psi c m).power t).toSimpleGraph ⊑ G :=
  (F.psi_power_isContained_augmented c m t).trans h

end Graph
end Erdos571.Rooted
