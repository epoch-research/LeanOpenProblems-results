import Submission.RootedConstruction
import Submission.Upper.Paths

/-! # Injective copies from anchored path systems

The internal vertices of different replacement paths must be disjoint, and must
avoid **all** branch vertices and both anchors. Extra host edges are harmless.
-/

open SimpleGraph Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored

open Paths

variable {V W : Type*} {J : SimpleGraph V} {c : J.Coloring (Fin 2)}
    {G : SimpleGraph W} {m : ℕ}

/-- Concrete data for an ordinary copy of the two-anchor subdivision. -/
structure Model (J : SimpleGraph V) (c : J.Coloring (Fin 2))
    (G : SimpleGraph W) (m : ℕ) where
  branch : V → W
  branch_injective : Function.Injective branch
  anchor : Fin 2 → W
  anchor_injective : Function.Injective anchor
  branch_ne_anchor : ∀ v a, branch v ≠ anchor a
  path : OrientedEdge J c → Path G ((m - 1) + 1)
  start_eq : ∀ e, (path e).start = branch e.val.1
  finish_eq : ∀ e, (path e).finish = branch e.val.2
  internal_not_branch : ∀ e v, branch v ∉ (path e).internal
  internal_not_anchor : ∀ e a, anchor a ∉ (path e).internal
  internal_disjoint : ∀ e f, e ≠ f → Disjoint (path e).internal (path f).internal
  spoke : ∀ v, G.Adj (branch v) (anchor (c v))

namespace Model

variable (D : Model J c G m)

def vertex : BmVertex J c m → W
  | .inl v => D.branch v
  | .inr (.inl (e, j)) => D.path e ⟨j.val + 1, by omega⟩
  | .inr (.inr a) => D.anchor a

@[simp] theorem vertex_old (v : V) : D.vertex (oldVertex v) = D.branch v := rfl
@[simp] theorem vertex_anchor (a : Fin 2) : D.vertex (anchorVertex a) = D.anchor a := rfl
@[simp] theorem vertex_inner (e : OrientedEdge J c) (j : Fin (m - 1)) :
    D.vertex (innerVertex e j) = D.path e ⟨j.val + 1, by omega⟩ := rfl

theorem inner_mem (e : OrientedEdge J c) (j : Fin (m - 1)) :
    D.vertex (innerVertex e j) ∈ (D.path e).internal :=
  (Path.mem_internal _ _).mpr ⟨⟨j.val + 1, by omega⟩, by simp, by dsimp; omega, rfl⟩

@[simp] theorem vertex_path (e : OrientedEdge J c) (i : Fin ((m - 1) + 2)) :
    D.vertex (pathVertex e i) = D.path e i := by
  unfold pathVertex
  split_ifs with h₀ h₁
  · have hi : i = 0 := Fin.ext h₀
    simpa [hi, Path.start] using (D.start_eq e).symm
  · have hi : i = Fin.last ((m - 1) + 1) := Fin.ext h₁
    simpa [hi, Path.finish] using (D.finish_eq e).symm
  · simp only [vertex_inner]
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem vertex_injective : Function.Injective D.vertex := by
  rintro (v | (⟨e, i⟩ | a)) (w | (⟨f, j⟩ | b)) h
  · exact congrArg Sum.inl (D.branch_injective h)
  · exact False.elim (D.internal_not_branch f v (by simpa only [← h, vertex_old] using D.inner_mem f j))
  · exact False.elim (D.branch_ne_anchor v b h)
  · exact False.elim (D.internal_not_branch e w (by simpa only [h, vertex_old] using D.inner_mem e i))
  · have hef : e = f := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.internal_disjoint e f hn)
        (D.inner_mem e i) (h.symm ▸ D.inner_mem f j)
    subst f
    have hij : i = j := by
      have hh := congrArg Fin.val ((D.path e).injective h)
      apply Fin.ext
      dsimp at hh
      omega
    subst j
    rfl
  · exact False.elim (D.internal_not_anchor e b (by simpa only [h, vertex_anchor] using D.inner_mem e i))
  · exact False.elim (D.branch_ne_anchor w a h.symm)
  · exact False.elim (D.internal_not_anchor f a (by simpa only [← h, vertex_anchor] using D.inner_mem f j))
  · exact congrArg (Sum.inr ∘ Sum.inr) (D.anchor_injective h)

variable [Fintype V]

/-- All edges of `Bm` are accounted for by consecutive path edges and spokes. -/
def copy : SimpleGraph.Copy (Bm J c m) G where
  injective' := D.vertex_injective
  toHom := { toFun := D.vertex
             map_rel' := by
                intro x y h
                rcases (Bm_adj_iff x y).mp h with ⟨e, i, h | h⟩ | ⟨v, h | h⟩
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [D.vertex_path] using (D.path e).consecutive i
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [D.vertex_path] using ((D.path e).consecutive i).symm
                · rcases h with ⟨rfl, rfl⟩
                  exact D.spoke v
                · rcases h with ⟨rfl, rfl⟩
                  exact (D.spoke v).symm }

include D in
theorem isContained : Bm J c m ⊑ G := ⟨D.copy⟩

end Model

section Functorial

variable {U : Type*} [Fintype V] [Fintype U]
    {H : SimpleGraph U} {d : H.Coloring (Fin 2)}

/-- A colour-preserving old copy maps oriented edges injectively. -/
def edgeMap (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v)
    (e : OrientedEdge J c) : OrientedEdge H d :=
  ⟨(f e.val.1, f e.val.2), f.toHom.map_adj e.property.1,
    (hc _).trans e.property.2.1, (hc _).trans e.property.2.2⟩

theorem edgeMap_injective (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v) :
    Function.Injective (edgeMap f hc) := by
  intro e e' h
  apply Subtype.ext
  apply Prod.ext
  · exact f.injective (congrArg (fun q : OrientedEdge H d => q.val.1) h)
  · exact f.injective (congrArg (fun q : OrientedEdge H d => q.val.2) h)

def mapVertex (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v) (m : ℕ) :
    BmVertex J c m → BmVertex H d m
  | .inl v => oldVertex (f v)
  | .inr (.inl (e, i)) => innerVertex (edgeMap f hc e) i
  | .inr (.inr a) => anchorVertex a

theorem mapVertex_injective (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v) (m : ℕ) :
    Function.Injective (mapVertex f hc m) := by
  rintro (v | (⟨e, i⟩ | a)) (w | (⟨e', j⟩ | b)) h
  <;> simp only [mapVertex, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
    Sum.inr_ne_inl, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (f.injective h)
  · obtain ⟨he, rfl⟩ := h
    have he' := edgeMap_injective f hc he
    subst e'
    rfl
  · subst b
    rfl

@[simp] theorem mapVertex_path (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v)
    (e : OrientedEdge J c) (i : Fin ((m - 1) + 2)) :
    mapVertex f hc m (pathVertex e i) = pathVertex (edgeMap f hc e) i := by
  unfold pathVertex
  split_ifs <;> rfl

/-- Functoriality for old copies preserving the specified bipartitions. -/
def mapCopy (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v) (m : ℕ) :
    SimpleGraph.Copy (Bm J c m) (Bm H d m) where
  injective' := mapVertex_injective f hc m
  toHom := { toFun := mapVertex f hc m
             map_rel' := by
                intro x y h
                rcases (Bm_adj_iff x y).mp h with ⟨e, i, h | h⟩ | ⟨v, h | h⟩
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [mapVertex_path] using Bm_path_adj (edgeMap f hc e) i
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [mapVertex_path] using (Bm_path_adj (edgeMap f hc e) i).symm
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [mapVertex, hc] using (Bm_spoke_adj (G := H) (c := d) (m := m) (f v))
                · rcases h with ⟨rfl, rfl⟩
                  simpa only [mapVertex, hc] using (Bm_spoke_adj (G := H) (c := d) (m := m) (f v)).symm }

theorem map_isContained (f : SimpleGraph.Copy J H) (hc : ∀ v, d (f v) = c v) (m : ℕ) :
    Bm J c m ⊑ Bm H d m := ⟨mapCopy f hc m⟩

end Functorial

end Erdos571Proof.Anchored
