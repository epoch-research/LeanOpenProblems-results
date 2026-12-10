import Submission.AnchoredPaths18
import Submission.DisjointSupportSelection21

/-!
# Lifting support-disjoint auxiliary edges to anchored subdivisions

All copies here are ordinary injective edge-preserving `SimpleGraph.Copy`s,
not induced copies. There are `k` internal vertices per edge, for every `k : ℕ`.
The core construction needs no finiteness assumptions.

`EdgePaths` records oriented auxiliary-edge paths and their separation data.
`copyOfAlignedPaths` lifts a bipartition-preserving copy. Connectedness and
uniqueness of Boolean colorings then allow an arbitrary copy: in the opposite
orientation, every path is reversed by `Fin.rev` and the two anchors are swapped.

Mathlib's `IsBipartiteWith L R` need not cover isolated vertices. Accordingly,
the generic pool theorem requires coverage of the copied vertices; corollaries
use either coverage of all auxiliary vertices or a nontrivial connected source.
-/

open Function SimpleGraph
open Erdos571.AnchoredPaths (Edge internalPosition)

namespace Erdos571.AuxiliaryPathLift21

variable {A B U V P : Type*}

/-- An oriented path for every auxiliary edge, with globally distinct interiors.
The endpoints are encoded as an unordered edge, so no arbitrary orientation of
`Sym2` is assumed. The two anchors and all branch vertices avoid the interiors. -/
structure EdgePaths (H : SimpleGraph U) (G : SimpleGraph V) (k : ℕ)
    (j : U ↪ V) (x y : V) where
  left : H.edgeSet → U
  right : H.edgeSet → U
  path : H.edgeSet → Fin (k + 2) → V
  edge_eq : ∀ e, e.val = s(left e, right e)
  start : ∀ e, path e 0 = j (left e)
  finish : ∀ e, path e (Fin.last (k + 1)) = j (right e)
  step : ∀ e (i : Fin (k + 1)), G.Adj (path e i.castSucc) (path e i.succ)
  internal_injective : Injective (fun z : H.edgeSet × Fin k => path z.1 (internalPosition z.2))
  old_mid : ∀ u e i, j u ≠ path e (internalPosition i)
  old_anchor : ∀ u, j u ≠ x ∧ j u ≠ y
  mid_anchor : ∀ e i, path e (internalPosition i) ≠ x ∧ path e (internalPosition i) ≠ y

@[simp] theorem rev_internalPosition {k : ℕ} (i : Fin k) :
    (internalPosition i).rev = internalPosition i.rev := by
  simp only [internalPosition, Fin.rev_castSucc, Fin.rev_succ, Fin.castSucc_succ]

namespace EdgePaths

variable {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ} {j : U ↪ V} {x y : V}

/-- Reverse all witness paths and exchange the two anchors. Works also at `k = 0`. -/
def reverse (q : EdgePaths H G k j x y) : EdgePaths H G k j y x where
  left := q.right
  right := q.left
  path e i := q.path e i.rev
  edge_eq e := (q.edge_eq e).trans Sym2.eq_swap
  start e := by simpa only [Fin.rev_zero] using q.finish e
  finish e := by simpa only [Fin.rev_last] using q.start e
  step e i := by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (q.step e i.rev).symm
  internal_injective := by
    rintro ⟨e, i⟩ ⟨d, l⟩ h
    simp only [rev_internalPosition] at h
    have heq : (e, i.rev) = (d, l.rev) := q.internal_injective h
    have he := congrArg Prod.fst heq
    have hi := congrArg Prod.snd heq
    exact Prod.ext he (Fin.rev_injective hi)
  old_mid u e i := by simpa only [rev_internalPosition] using q.old_mid u e i.rev
  old_anchor u := (q.old_anchor u).symm
  mid_anchor e i := by
    simpa only [rev_internalPosition] using (q.mid_anchor e i.rev).symm

/-- Global injectivity comes from within-path injectivity and pairwise disjoint
finite supports. The witness map need not be injective as an extra hypothesis;
the selected-support extraction theorem supplies an embedding in any case. -/
def ofDisjointSupports
    (witness : H.edgeSet → P) (left right : P → U) (support : P → Finset V)
    (path : P → Fin (k + 2) → V)
    (hedge : ∀ e, e.val = s(left (witness e), right (witness e)))
    (hstart : ∀ e, path (witness e) 0 = j (left (witness e)))
    (hend : ∀ e, path (witness e) (Fin.last (k + 1)) = j (right (witness e)))
    (hstep : ∀ e (i : Fin (k + 1)),
      G.Adj (path (witness e) i.castSucc) (path (witness e) i.succ))
    (hinj : ∀ e, Injective (fun i : Fin k => path (witness e) (internalPosition i)))
    (hmem : ∀ e i, path (witness e) (internalPosition i) ∈ support (witness e))
    (hdisjoint : ∀ e d, e ≠ d → Disjoint (support (witness e)) (support (witness d)))
    (h_old_mid : ∀ u e i, j u ≠ path (witness e) (internalPosition i))
    (h_old_anchor : ∀ u, j u ≠ x ∧ j u ≠ y)
    (h_mid_anchor : ∀ e i,
      path (witness e) (internalPosition i) ≠ x ∧ path (witness e) (internalPosition i) ≠ y) :
    EdgePaths H G k j x y where
  left e := left (witness e)
  right e := right (witness e)
  path e := path (witness e)
  edge_eq := hedge
  start := hstart
  finish := hend
  step := hstep
  internal_injective := by
    classical
    rintro ⟨e, i⟩ ⟨d, l⟩ h
    change path (witness e) (internalPosition i) = path (witness d) (internalPosition l) at h
    by_cases hed : e = d
    · subst d
      exact Prod.ext rfl (hinj e h)
    · exact False.elim ((Finset.disjoint_left.mp (hdisjoint e d hed)) (hmem e i)
        (h.symm ▸ hmem d l))
  old_mid := h_old_mid
  old_anchor := h_old_anchor
  mid_anchor := h_mid_anchor

end EdgePaths

/-- Boolean colorings of a connected graph agree everywhere or are complementary.
Proof copied from prover5's standalone `AnchoredSubdivision5.lean`. -/
theorem bicolorings_eq_or_complement {α : Type*} {F : SimpleGraph α} (hF : F.Connected)
    (c d : F.Coloring Bool) :
    (∀ a, c a = d a) ∨ (∀ a, c a = !(d a)) := by
  have hwalk {u v : α} (p : F.Walk u v) : (c u = d u) ↔ (c v = d v) := by
    induction p with
    | nil => rfl
    | @cons u v w huv p ih =>
      have hstep : (c u = d u) ↔ (c v = d v) := by
        have hc := c.valid huv
        have hd := d.valid huv
        cases hcu : c u <;> cases hcv : c v <;>
          cases hdu : d u <;> cases hdv : d v <;> simp_all
      exact hstep.trans ih
  obtain ⟨u⟩ := hF.nonempty
  have heq (v : α) : (c u = d u) ↔ (c v = d v) := by
    obtain ⟨p⟩ := hF.preconnected u v
    exact hwalk p
  by_cases hcu : c u = d u
  · exact Or.inl (fun v => (heq v).mp hcu)
  · exact Or.inr (fun v => Bool.eq_not_iff.mpr (fun hv => hcu ((heq v).mpr hv)))

/-- A copy of a connected genuinely bipartite graph respects the specified
bipartitions, or reverses them everywhere. Only its image must be in the pools. -/
theorem copy_respects_bipartition_or_swap
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {L R : Set U}
    (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R) (f : Copy F H)
    (hpool : ∀ v, f v ∈ L ∨ f v ∈ R) :
    ((∀ a, f (.inl a) ∈ L) ∧ (∀ b, f (.inr b) ∈ R)) ∨
      ((∀ a, f (.inl a) ∈ R) ∧ (∀ b, f (.inr b) ∈ L)) := by
  classical
  let c : F.Coloring Bool :=
    ⟨Sum.elim (fun _ => false) (fun _ => true), by
      intro u v huv
      rcases u with a | b <;> rcases v with a' | b'
      · exact (hA a a' huv).elim
      · simp
      · simp
      · exact (hB b b' huv).elim⟩
  let d : F.Coloring Bool :=
    ⟨fun v => if f v ∈ L then false else true, by
      intro u v huv
      have hh := hH.mem_of_adj (f.toHom.map_rel huv)
      simp only [Copy.toHom_apply] at hh
      rcases hh with h | h
      · have hv : f v ∉ L := fun hv => Set.disjoint_left.mp hH.disjoint hv h.2
        simp [h.1, hv]
      · have hu : f u ∉ L := fun hu => Set.disjoint_left.mp hH.disjoint hu h.1
        simp [hu, h.2]⟩
  have hdL (v : A ⊕ B) : d v = false ↔ f v ∈ L := by simp [d]
  have hdR (v : A ⊕ B) : d v = true ↔ f v ∈ R := by
    change (if f v ∈ L then false else true) = true ↔ f v ∈ R
    simp only [ite_eq_right_iff, Bool.false_eq_true, imp_false]
    constructor
    · intro h
      exact (hpool v).resolve_left h
    · intro hR hL
      exact Set.disjoint_left.mp hH.disjoint hL hR
  rcases bicolorings_eq_or_complement hF c d with h | h
  · refine Or.inl ⟨?_, ?_⟩
    · intro a
      apply (hdL (.inl a)).mp
      exact (h (.inl a)).symm
    · intro b
      apply (hdR (.inr b)).mp
      exact (h (.inr b)).symm
  · refine Or.inr ⟨?_, ?_⟩
    · intro a
      apply (hdR (.inl a)).mp
      have ha := h (.inl a)
      change false = !(d (.inl a)) at ha
      cases hd : d (.inl a) with
      | false => simp only [hd, Bool.not_false, Bool.false_eq_true] at ha
      | true => rfl
    · intro b
      apply (hdL (.inr b)).mp
      have hb := h (.inr b)
      change true = !(d (.inr b)) at hb
      cases hd : d (.inr b) with
      | false => rfl
      | true => simp only [hd, Bool.not_true, Bool.true_eq_false] at hb

/-- Lift a bipartition-preserving auxiliary copy using the oriented edge paths.
Connectedness is not needed for this aligned version. -/
def copyOfAlignedPaths
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V} {L R : Set U}
    (q : EdgePaths H G k j x y) (hLR : Disjoint L R)
    (hroles : ∀ e, q.left e ∈ L ∧ q.right e ∈ R)
    (f : Copy F H) (hA : ∀ a, f (.inl a) ∈ L) (hB : ∀ b, f (.inr b) ∈ R)
    (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y) :
    Copy (AnchoredPaths.graph F k) G := by
  let edges : Edge F ↪ H.edgeSet := (AnchoredPaths.edgeEmbedding F).trans f.mapEdgeSet
  have hends (e : Edge F) :
      q.left (edges e) = f (.inl e.val.1) ∧ q.right (edges e) = f (.inr e.val.2) := by
    have he := q.edge_eq (edges e)
    change s(f (.inl e.val.1), f (.inr e.val.2)) = s(q.left (edges e), q.right (edges e)) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨h.1.symm, h.2.symm⟩
    · have hh : f (.inl e.val.1) ∈ R := h.1.symm ▸ (hroles (edges e)).2
      exact (Set.disjoint_left.mp hLR (hA e.val.1) hh).elim
  refine AnchoredPaths.copyOfPaths F k G (f.toEmbedding.trans j)
    (fun e => q.path (edges e)) x y hxy ?_
    (fun v e i => q.old_mid (f v) (edges e) i) (fun v => q.old_anchor (f v))
    (fun e i => q.mid_anchor (edges e) i)
    (fun a => hx (f (.inl a)) (hA a)) (fun b => hy (f (.inr b)) (hB b)) ?_ ?_
    (fun e => q.step (edges e))
  · rintro ⟨e, i⟩ ⟨d, l⟩ h
    have heq : (edges e, i) = (edges d, l) := q.internal_injective h
    exact Prod.ext (edges.injective (congrArg (fun z : H.edgeSet × Fin k => z.1) heq))
      (congrArg (fun z : H.edgeSet × Fin k => z.2) heq)
  · intro e
    exact (q.start (edges e)).trans (congrArg j (hends e).1)
  · intro e
    exact (q.finish (edges e)).trans (congrArg j (hends e).2)

/-- Lift any auxiliary copy whose image lies in the two pools. In the complementary
case all paths are reversed and the anchors are exchanged simultaneously. -/
theorem isContained_of_copy
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V} {L R : Set U}
    (q : EdgePaths H G k j x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R)
    (hroles : ∀ e, q.left e ∈ L ∧ q.right e ∈ R)
    (f : Copy F H) (hpool : ∀ v, f v ∈ L ∨ f v ∈ R)
    (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y) :
    AnchoredPaths.graph F k ⊑ G := by
  rcases copy_respects_bipartition_or_swap hF hA hB hH f hpool with h | h
  · exact ⟨copyOfAlignedPaths q hH.disjoint hroles f h.1 h.2 hxy hx hy⟩
  · exact ⟨copyOfAlignedPaths q.reverse hH.disjoint.symm
      (fun e => (hroles e).symm) f h.1 h.2 hxy.symm hy hx⟩

/-- Generic all-length lift when the pools cover the auxiliary vertex type.
Neither the source, the auxiliary graph, nor the host needs to be finite. -/
theorem isContained_of_auxiliary
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V} {L R : Set U}
    (q : EdgePaths H G k j x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R)
    (hroles : ∀ e, q.left e ∈ L ∧ q.right e ∈ R)
    (hcover : ∀ u, u ∈ L ∨ u ∈ R) (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (hFH : F ⊑ H) : AnchoredPaths.graph F k ⊑ G := by
  obtain ⟨f⟩ := hFH
  exact isContained_of_copy q hF hA hB hH hroles f (fun v => hcover (f v)) hxy hx hy

/-- A connected nontrivial source has no isolated vertices, so its copies
lie in the pools even if the auxiliary graph has additional isolated vertices. -/
theorem isContained_of_auxiliary_of_nontrivial
    [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V} {L R : Set U}
    (q : EdgePaths H G k j x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R)
    (hroles : ∀ e, q.left e ∈ L ∧ q.right e ∈ R)
    (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (hFH : F ⊑ H) : AnchoredPaths.graph F k ⊑ G := by
  obtain ⟨f⟩ := hFH
  apply isContained_of_copy q hF hA hB hH hroles f _ hxy hx hy
  intro v
  have hv : v ∈ F.support := by rw [hF.preconnected.support_eq_univ]; trivial
  obtain ⟨w, hvw⟩ := hv
  rcases hH.mem_of_adj (f.toHom.map_rel hvw) with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Coloring formulation of the all-length lift. A Boolean coloring partitions
all vertices, so there is no nontriviality hypothesis on the connected source. -/
theorem isContained_of_colored_auxiliary
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V}
    (q : EdgePaths H G k j x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (c : H.Coloring Bool)
    (hroles : ∀ e, c (q.left e) = false ∧ c (q.right e) = true)
    (hxy : x ≠ y) (hanchor : ∀ u, G.Adj (j u) (cond (c u) y x))
    (hFH : F ⊑ H) : AnchoredPaths.graph F k ⊑ G := by
  have hH : H.IsBipartiteWith {u | c u = false} {u | c u = true} := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro u hu hv
      exact Bool.false_ne_true (hu.symm.trans hv)
    · intro u v huv
      have hc := c.valid huv
      cases hu : c u <;> cases hv : c v <;> simp_all
  apply isContained_of_auxiliary q hF hA hB hH hroles _ hxy _ _ hFH
  · intro u
    cases h : c u <;> simp [h]
  · intro u hu
    change c u = false at hu
    simpa only [hu, Bool.cond_false] using hanchor u
  · intro u hu
    change c u = true at hu
    simpa only [hu, Bool.cond_true] using hanchor u

/-- Direct interface for a selected support-disjoint witness family on an auxiliary
graph. This has no finiteness hypotheses and only requires injectivity on the
internal positions of each individual path. The witness map supplied by the
selection theorem is an embedding, but the lift does not need that extra fact. -/
theorem isContained_of_disjoint_supports
    [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} {j : U ↪ V} {x y : V} {L R : Set U}
    (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R)
    (witness : H.edgeSet → P) (left right : P → U) (support : P → Finset V)
    (path : P → Fin (k + 2) → V)
    (hroles : ∀ e, left (witness e) ∈ L ∧ right (witness e) ∈ R)
    (hedge : ∀ e, e.val = s(left (witness e), right (witness e)))
    (hstart : ∀ e, path (witness e) 0 = j (left (witness e)))
    (hend : ∀ e, path (witness e) (Fin.last (k + 1)) = j (right (witness e)))
    (hstep : ∀ e (i : Fin (k + 1)),
      G.Adj (path (witness e) i.castSucc) (path (witness e) i.succ))
    (hinj : ∀ e, Injective (fun i : Fin k => path (witness e) (internalPosition i)))
    (hmem : ∀ e i, path (witness e) (internalPosition i) ∈ support (witness e))
    (hdisjoint : ∀ e d, e ≠ d → Disjoint (support (witness e)) (support (witness d)))
    (h_old_mid : ∀ u e i, j u ≠ path (witness e) (internalPosition i))
    (h_old_anchor : ∀ u, j u ≠ x ∧ j u ≠ y)
    (h_mid_anchor : ∀ e i,
      path (witness e) (internalPosition i) ≠ x ∧ path (witness e) (internalPosition i) ≠ y)
    (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (hFH : F ⊑ H) : AnchoredPaths.graph F k ⊑ G := by
  exact isContained_of_auxiliary_of_nontrivial
    (EdgePaths.ofDisjointSupports witness left right support path hedge hstart hend hstep hinj hmem
      hdisjoint h_old_mid h_old_anchor h_mid_anchor)
    hF hA hB hH hroles hxy hx hy hFH

/-- A finite family of candidate witness paths, before disjoint-support selection.
No pairwise disjointness or distinct endpoint pairs are required here. Only the
internal positions need to be injective within each path. This record packages
exactly the path-side hypotheses needed by the selection/lifting assembly. -/
structure SupportedFamily (P : Type*) (G : SimpleGraph V) (k : ℕ)
    (j : U ↪ V) (L R : Set U) (x y : V) where
  family : Finset P
  left : P → U
  right : P → U
  support : P → Finset V
  path : P → Fin (k + 2) → V
  roles : ∀ p ∈ family, left p ∈ L ∧ right p ∈ R
  start : ∀ p ∈ family, path p 0 = j (left p)
  finish : ∀ p ∈ family, path p (Fin.last (k + 1)) = j (right p)
  step : ∀ p ∈ family, ∀ i : Fin (k + 1), G.Adj (path p i.castSucc) (path p i.succ)
  internal_injective : ∀ p ∈ family, Injective (fun i : Fin k => path p (internalPosition i))
  mem_support : ∀ p ∈ family, ∀ i, path p (internalPosition i) ∈ support p
  old_mid : ∀ p ∈ family, ∀ u i, j u ≠ path p (internalPosition i)
  old_anchor : ∀ u, j u ≠ x ∧ j u ≠ y
  mid_anchor : ∀ p ∈ family, ∀ i, path p (internalPosition i) ≠ x ∧ path p (internalPosition i) ≠ y

namespace SupportedFamily

variable {G : SimpleGraph V} {k : ℕ} {j : U ↪ V} {L R : Set U} {x y : V}

/-- Turn the output of `exists_graph_with_disjoint_supports` into edge-path data.
The membership and endpoint equality hypothesis has exactly the shape returned
by that extraction theorem. -/
def edgePaths (q : SupportedFamily P G k j L R x y) {H : SimpleGraph U}
    (witness : H.edgeSet → P)
    (hselected : ∀ e, witness e ∈ q.family ∧
      e.val = s(q.left (witness e), q.right (witness e)))
    (hdisjoint : ∀ e d, e ≠ d →
      Disjoint (q.support (witness e)) (q.support (witness d))) :
    EdgePaths H G k j x y :=
  EdgePaths.ofDisjointSupports witness q.left q.right q.support q.path
    (fun e => (hselected e).2)
    (fun e => q.start (witness e) (hselected e).1)
    (fun e => q.finish (witness e) (hselected e).1)
    (fun e => q.step (witness e) (hselected e).1)
    (fun e => q.internal_injective (witness e) (hselected e).1)
    (fun e => q.mem_support (witness e) (hselected e).1) hdisjoint
    (fun u e i => q.old_mid (witness e) (hselected e).1 u i) q.old_anchor
    (fun e => q.mid_anchor (witness e) (hselected e).1)

/-- A selected auxiliary graph containing a connected nontrivial bipartite
source forces the corresponding anchored subdivision in the host. -/
theorem isContained_of_selected [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)} {H : SimpleGraph U}
    (q : SupportedFamily P G k j L R x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hH : H.IsBipartiteWith L R) (witness : H.edgeSet ↪ P)
    (hselected : ∀ e, witness e ∈ q.family ∧
      e.val = s(q.left (witness e), q.right (witness e)))
    (hdisjoint : ∀ e d, e ≠ d →
      Disjoint (q.support (witness e)) (q.support (witness d)))
    (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (hFH : F ⊑ H) : AnchoredPaths.graph F k ⊑ G := by
  exact isContained_of_auxiliary_of_nontrivial (q.edgePaths witness hselected hdisjoint)
    hF hA hB hH (fun e => q.roles (witness e) (hselected e).1) hxy hx hy hFH

open scoped Classical in
/-- Selection plus lifting: either the anchored subdivision occurs, or the original
family has size at most `(r * M + C) * ex(|U|, F)`. Only `U` needs to be finite.
Here `r` bounds support sizes, `M` bounds vertex incidences, and `C` bounds
ordered endpoint-pair fibers. No path-count estimate is assumed implicitly. -/
theorem isContained_or_card_le [Fintype U] [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)}
    (q : SupportedFamily P G k j L R x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hLR : Disjoint L R) (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (r M C : ℕ)
    (hrank : ∀ p ∈ q.family, (q.support p).card ≤ r)
    (hvertex : ∀ v, (q.family.filter fun p => v ∈ q.support p).card ≤ M)
    (hedge : ∀ e : U × U,
      (q.family.filter fun p => (q.left p, q.right p) = e).card ≤ C) :
    AnchoredPaths.graph F k ⊑ G ∨
      q.family.card ≤ (r * M + C) * extremalNumber (Fintype.card U) F := by
  classical
  obtain ⟨H, witness, hH, hselected, hdisjoint, hcard⟩ :=
    DisjointSupportSelection21.exists_graph_with_disjoint_supports
      q.family q.left q.right q.support L R hLR q.roles r M C hrank hvertex hedge
  by_cases hFH : F ⊑ H
  · exact Or.inl (q.isContained_of_selected hF hA hB hH witness hselected hdisjoint hxy hx hy hFH)
  · exact Or.inr (hcard.trans
      (Nat.mul_le_mul_left (r * M + C) (card_edgeFinset_le_extremalNumber hFH)))

open scoped Classical in
/-- The strict original-family threshold forces a host copy. This is solely
assembly of the support-selection loss and the ordinary extremal-number API. -/
theorem isContained_of_card_gt [Fintype U] [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)}
    (q : SupportedFamily P G k j L R x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hLR : Disjoint L R) (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (r M C : ℕ)
    (hrank : ∀ p ∈ q.family, (q.support p).card ≤ r)
    (hvertex : ∀ v, (q.family.filter fun p => v ∈ q.support p).card ≤ M)
    (hedge : ∀ e : U × U,
      (q.family.filter fun p => (q.left p, q.right p) = e).card ≤ C)
    (hcard : (r * M + C) * extremalNumber (Fintype.card U) F < q.family.card) :
    AnchoredPaths.graph F k ⊑ G := by
  exact (q.isContained_or_card_le hF hA hB hLR hxy hx hy r M C hrank hvertex hedge).resolve_right
    (not_le_of_gt hcard)

open scoped Classical in
/-- An anchored-subdivision-free host bounds every supported witness family by
the selection loss times the source's extremal number. -/
theorem card_le_of_free [Fintype U] [Nontrivial (A ⊕ B)]
    {F : SimpleGraph (A ⊕ B)}
    (q : SupportedFamily P G k j L R x y) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hLR : Disjoint L R) (hxy : x ≠ y)
    (hx : ∀ u ∈ L, G.Adj (j u) x) (hy : ∀ u ∈ R, G.Adj (j u) y)
    (r M C : ℕ)
    (hrank : ∀ p ∈ q.family, (q.support p).card ≤ r)
    (hvertex : ∀ v, (q.family.filter fun p => v ∈ q.support p).card ≤ M)
    (hedge : ∀ e : U × U,
      (q.family.filter fun p => (q.left p, q.right p) = e).card ≤ C)
    (hfree : (AnchoredPaths.graph F k).Free G) :
    q.family.card ≤ (r * M + C) * extremalNumber (Fintype.card U) F := by
  exact (q.isContained_or_card_le hF hA hB hLR hxy hx hy r M C hrank hvertex hedge).resolve_left hfree

end SupportedFamily

end Erdos571.AuxiliaryPathLift21
