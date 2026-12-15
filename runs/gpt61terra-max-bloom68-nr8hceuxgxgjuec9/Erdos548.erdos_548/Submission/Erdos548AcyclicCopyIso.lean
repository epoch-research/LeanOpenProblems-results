import Mathlib

/-! A connected copy into an acyclic graph is induced.  A surjective such
copy is consequently a graph isomorphism. -/
open SimpleGraph
open scoped Classical
namespace Erdos548AcyclicCopyIso
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

/-- A connected subgraph of a forest cannot omit an edge between its own
vertices: otherwise its internal path and that edge form two forest paths. -/
theorem connected_copy_to_acyclic_is_induced {V W : Type}
    (S : SimpleGraph V) (T : SimpleGraph W) (hS : S.Connected) (hT : T.IsAcyclic)
    (f : S.Copy T) (x y : V) : T.Adj (f x) (f y) ↔ S.Adj x y := by
  constructor
  · intro hxy
    obtain ⟨p,hp⟩ := hS.exists_isPath x y
    have hp' : (p.map f.toHom).IsPath := hp.map f.injective
    have heq : p.map f.toHom = hxy.toWalk := congrArg Subtype.val
      ((hT.subsingleton_path (f x) (f y)).elim ⟨p.map f.toHom,hp'⟩
        ⟨hxy.toWalk,Walk.IsPath.of_adj hxy⟩)
    have hlen := congrArg (fun q : T.Walk (f x) (f y) => q.length) heq
    have hlen' : p.length = 1 := by simpa using hlen
    exact Walk.adj_of_length_eq_one hlen'
  · exact f.toHom.map_rel

/-- A vertex-surjective copy from a connected graph into a forest is an
isomorphism. No finiteness assumption is needed. -/
noncomputable def copyIsoOfSurjective {V W : Type}
    (S : SimpleGraph V) (T : SimpleGraph W) (hS : S.Connected) (hT : T.IsAcyclic)
    (f : S.Copy T) (hsurj : Function.Surjective f) : S ≃g T where
  toEquiv := Equiv.ofBijective f ⟨f.injective,hsurj⟩
  map_rel_iff' := by
    intro x y
    exact connected_copy_to_acyclic_is_induced S T hS hT f x y

#print axioms connected_copy_to_acyclic_is_induced
#print axioms copyIsoOfSurjective
end Erdos548AcyclicCopyIso
