import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic

/-! # The two-anchor extension of a bipartite graph and its edge links -/

namespace Erdos571

open SimpleGraph Finset Function

variable {V W : Type*}

/-- Add two anchor vertices to `F`. The anchor of color `b` is joined to all old
vertices not colored `b`. Set `anchorEdge := false` to omit the anchor-anchor edge. -/
def densify (F : SimpleGraph V) (χ : V → Bool) (anchorEdge : Bool := true) :
    SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl v, .inl w => F.Adj v w
    | .inl v, .inr b => χ v ≠ b
    | .inr b, .inl v => b ≠ χ v
    | .inr b, .inr c => anchorEdge = true ∧ b ≠ c
  symm := ⟨by
    rintro (v|b) (w|c) h
    · exact h.symm
    · exact Ne.symm h
    · exact Ne.symm h
    · exact ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨by rintro (v|b) h; exacts [F.irrefl h, h.2 rfl]⟩

/-- The chosen bipartition extends using each anchor's own label as its color. -/
lemma densify_proper (F : SimpleGraph V) (χ : V → Bool) (a : Bool)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) :
    ∀ ⦃z z'⦄, (densify F χ a).Adj z z' → Sum.elim χ id z ≠ Sum.elim χ id z' := by
  rintro (v|b) (w|c) h
  exacts [hχ h, h, h, h.2]

lemma densify_isBipartite (F : SimpleGraph V) (χ : V → Bool) (a : Bool)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) : (densify F χ a).IsBipartite :=
  ⟨.mk (finTwoEquiv.symm ∘ Sum.elim χ id) (fun h ↦
    finTwoEquiv.symm.injective.ne (densify_proper F χ a hχ h))⟩

/-- With the anchor edge included the extension is always connected, even if a
color class is empty. -/
lemma densify_connected (F : SimpleGraph V) (χ : V → Bool) : (densify F χ true).Connected := by
  apply ((densify F χ true).connected_iff_exists_forall_reachable).mpr
  let H := densify F χ true
  have h : H.Adj (.inr false) (.inr true) := ⟨rfl, by decide⟩
  refine ⟨.inr false, ?_⟩
  rintro (v|b)
  · cases hv : χ v with
    | false => exact h.reachable.trans (show H.Adj (.inr true) (.inl v) from by
        change true ≠ χ v; simp [hv]).reachable
    | true => exact (show H.Adj (.inr false) (.inl v) from by change false ≠ χ v; simp [hv]).reachable
  · cases b
    exacts [.rfl, h.reachable]

private lemma bool_eq_of_ne {a b c : Bool} (h : a ≠ c) (h' : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Any two proper two-colorings of a connected graph agree up to a single
permutation of the two colors. No assumption that either class has size > 0. -/
lemma exists_equiv_bool_coloring (F : SimpleGraph V) (hF : F.Connected) (χ σ : V → Bool)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) (hσ : ∀ ⦃v w⦄, F.Adj v w → σ v ≠ σ w) :
    ∃ e : Equiv.Perm Bool, ∀ v, σ v = e (χ v) := by
  obtain ⟨o⟩ := hF.nonempty
  let e := Equiv.swap (χ o) (σ o)
  have agree {u v : V} (p : F.Walk u v) : σ u = e (χ u) → σ v = e (χ v) := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro he
      apply ih
      exact bool_eq_of_ne (hσ h).symm (he ▸ e.injective.ne (hχ h).symm)
  refine ⟨e, fun v ↦ ?_⟩
  obtain ⟨p⟩ := hF o v
  exact agree p (by simp [e])

section Link

variable [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Vertices in either endpoint neighborhood, with both anchors excluded. -/
def edgeLinkVerts (x y : W) : Finset W :=
  (G.neighborFinset x ∪ G.neighborFinset y).filter (fun v ↦ v ≠ x ∧ v ≠ y)

@[simp] lemma mem_edgeLinkVerts {x y v : W} :
    v ∈ edgeLinkVerts G x y ↔ (G.Adj x v ∨ G.Adj y v) ∧ v ≠ x ∧ v ≠ y := by
  simp [edgeLinkVerts]

lemma card_edgeLinkVerts_le (x y : W) : #(edgeLinkVerts G x y) ≤ 2 * G.maxDegree := calc
  _ ≤ _ := card_filter_le _ _
  _ ≤ _ := card_union_le _ _
  _ = G.degree x + G.degree y := by simp
  _ ≤ _ := by have := G.degree_le_maxDegree x; have := G.degree_le_maxDegree y; omega

/-- The graph induced on the two endpoint neighborhoods after deleting the anchors.
In a two-colored host, for an anchor edge this is bipartite between its two links. -/
abbrev edgeLink (x y : W) := G.induce (edgeLinkVerts G x y : Set W)

/-- A copy in the link of an oriented edge extends to a copy with the anchors at
its endpoints. The original copy need not preserve the *chosen* order of the sides. -/
theorem densify_isContained_of_edgeLink (F : SimpleGraph V) (χ : V → Bool) (a : Bool)
    (hF : F.Connected) (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w)
    (φ : W → Bool) (hφ : ∀ ⦃v w⦄, G.Adj v w → φ v ≠ φ w) {x y : W} (hxy : G.Adj x y)
    (hc : F ⊑ edgeLink G x y) : densify F χ a ⊑ G := by
  obtain ⟨f⟩ := hc
  let old (v : V) : W := f v
  have hm (v) := (mem_edgeLinkVerts G).mp (f v).property
  have ho {v w} (h : F.Adj v w) : G.Adj (old v) (old w) := f.toHom.map_adj h
  obtain ⟨e, he⟩ := exists_equiv_bool_coloring F hF χ (φ ∘ old) hχ (fun {_ _} h ↦ hφ (ho h))
  let anchor (b : Bool) := if b = φ x then x else y
  have ha (b : Bool) : φ (anchor b) = b := by
    by_cases hb : b = φ x
    · simp [anchor, hb]
    · simpa [anchor, hb] using bool_eq_of_ne (hφ hxy).symm hb
  have hai : Injective anchor := fun b c h ↦ (ha b).symm.trans ((congrArg φ h).trans (ha c))
  have apart (v : V) (b : Bool) : old v ≠ anchor b := by
    dsimp only [old, anchor]; split; exacts [(hm v).2.1, (hm v).2.2]
  have touch (v : V) (b : Bool) (hne : χ v ≠ b) : G.Adj (old v) (anchor (e b)) := by
    have hb : φ (old v) ≠ e b := by rw [show φ (old v) = e (χ v) from he v]; exact e.injective.ne hne
    rcases (hm v).1 with hv | hv
    · have hg : e b = φ x := bool_eq_of_ne hb.symm (hφ hv)
      simpa [anchor, hg] using hv.symm
    · have hg : e b = φ y := bool_eq_of_ne hb.symm (hφ hv)
      simpa [anchor, hg, (hφ hxy).symm] using hv.symm
  have aa {b c} (hne : b ≠ c) : G.Adj (anchor b) (anchor c) := by
    have hn := hai.ne hne
    by_cases hb : b = φ x <;> by_cases hc : c = φ x <;>
      simp only [anchor, hb, hc, ↓reduceIte] at hn ⊢ <;>
      first | exact hxy | exact hxy.symm | exact (hn rfl).elim
  refine ⟨⟨⟨Sum.elim old (anchor ∘ e), ?_⟩, ?_⟩⟩
  · rintro (v|b) (w|c) h
    exacts [ho h, touch v c h, (touch w b (Ne.symm h)).symm, aa (e.injective.ne h.2)]
  · have hi : Injective old := Subtype.val_injective.comp f.injective
    exact hi.sumElim (hai.comp e.injective) (fun v b ↦ apart v (e b))

end Link
end Erdos571
