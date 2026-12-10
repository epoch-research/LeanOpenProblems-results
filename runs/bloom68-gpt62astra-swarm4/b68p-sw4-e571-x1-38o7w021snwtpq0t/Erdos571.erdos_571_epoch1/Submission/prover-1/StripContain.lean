import Submission.SpineStrip
import Submission.LinkSystem
import Submission.AnchorLinkSystem
import Submission.AllRatPatterns

/-!
# Reading an anchored caterpillar power from a strip

Use the first `n+1` arm-bearing rows for the spine. A terminal is placed in a
fixed slot of its parent's row, independent of the layer. Restricting the strip's
link system to the selected spine and arm links gives the whole anchored power.
-/

namespace Erdos571.Spine.Strip

open SimpleGraph Erdos571.SP Erdos571.Pattern

variable {V R E : Type*} {G : SimpleGraph V} {m n r c t : ℕ}

/-- The anchors are row hubs, their copies are layer vertices, and the naked
terminals are shared across all layers. -/
private def catNodes (parent : R → Fin (n+1)) (hrows : n+1 ≤ r) (slot : R ↪ Fin c) :
    LinkVertex R (Fin (n+1)) t ↪ Node r c t where
  toFun
    | .inl (.inl x) => .tip ((parent x).castLE hrows) (slot x)
    | .inl (.inr u) => .hub (u.castLE hrows).castSucc
    | .inr (l, u) => .main (u.castLE hrows).castSucc l
  inj' := by
    rintro ((x | u) | ⟨l, u⟩) ((y | v) | ⟨j, v⟩) eq <;> simp_all

/-- Before applying the edge names `lab`, the link choices have two disjoint
forms. In each form the original edge and the layer can be recovered. -/
private def catLinks (parent : R → Fin (n+1)) (hrows : n+1 ≤ r) (slot : R ↪ Fin c) :
    Fin t × (Fin n ⊕ R) ↪ Link r c t where
  toFun
    | (l, .inl i) => .spine (i.castSucc.castLE hrows) l
    | (l, .inr x) => .arm ((parent x).castLE hrows) (slot x) l
  inj' := by
    rintro ⟨l, i | x⟩ ⟨j, i' | y⟩ eq <;> simp_all

/-- A strip with `n+1` arm-bearing rows and enough slots in each row contains
any such uniformly subdivided, anchored caterpillar power. -/
theorem contains_caterpillar [Fintype R] (P : Strip G (m+1) r c t)
    (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1))
    (hrows : n+1 ≤ r) (htips : Fintype.card R ≤ c) :
    ((caterpillar lab parent).anchored m).power t ⊑ G := by
  classical
  let slot : R ↪ Fin c := (Fintype.equivFin R).toEmbedding.trans (Fin.castLEEmb htips)
  let nodes := catNodes (t := t) parent hrows slot
  let links : Fin t × E ↪ Link r c t :=
    ((Equiv.refl (Fin t)).prodCongr lab.symm).toEmbedding.trans (catLinks parent hrows slot)
  let J := caterpillar lab parent
  have ends (a : Fin t × E) (b : Bool) :
      (if b then (links a).dst else (links a).src) = nodes (J.linkEnd a b) := by
    obtain ⟨l, e⟩ := a
    obtain ⟨i | x, rfl⟩ := lab.surjective e <;> cases b <;>
      simp [J, linkEnd, linkShadow, links, nodes, catNodes, catLinks, Link.src, Link.dst]
  apply J.anchoredPower_of_linkSystem (nodes.trans P.g) (fun l u => P.adj _ _)
  exact {
    path := fun a => P.paths.path (links a)
    start := fun a => (P.paths.start _).trans (congrArg P.g (ends a false))
    finish := fun a => (P.paths.finish _).trans (congrArg P.g (ends a true))
    fresh := fun a w => P.paths.fresh (links a) (nodes w)
    sep := fun {_ _} h => P.paths.sep (links.injective.ne h) }

end Erdos571.Spine.Strip
