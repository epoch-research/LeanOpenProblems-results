import Submission.PortBase
import Submission.ShortPath

/-! # Certificates for induction on subtrees of anchored subdivisions -/
namespace Erdos571.Port
open SimpleGraph Finset

variable {X : Type*}

/-- A piece whose vertices are consecutively ordered along a link and whose only roots are its ends.
Extra ambient edges inside the piece are harmless for the path count. -/
structure PathCert (T : SimpleGraph X) (Q : Part X) (j : ℕ) where
  seq : Fin (j+1) ≃ Q.verts
  edge : ∀ i : Fin j, T.Adj (seq i.castSucc).val (seq i.succ).val
  ends : ∀ i, (seq i).val ∈ Q.roots ↔ i=0 ∨ i=Fin.last j

/-- Strip the movable port leaves from the kernel to get the fixed scaffold. -/
noncomputable def Join.scaffold {T : SimpleGraph X} {s : X → Bool} {B K : Part X} {a : ℕ}
    (D : Join T s B K a) : Part X := open Classical in
  ⟨K.verts \ univ.map D.port, K.roots⟩

/-- Static certificate allowing the branch induction to join at a kernel rather than a short path. -/
structure CutCert (T : SimpleGraph X) (s : X → Bool) (region : Part X → Prop) (B K : Part X) where
  ports : ℕ
  glue : Join T s B K ports
  core_conn : (Shape K T).Connected
  fixed_conn : (Shape glue.scaffold T).Connected
  smaller : ∀ i, (glue.arm i).verts.card < B.verts.card
  arms : ∀ i, region (glue.arm i)

/-- Combinatorial certificate for a family of ordinary region subpatterns. -/
structure System (T : SimpleGraph X) (s : X → Bool) (k : ℕ) (region : Part X → Prop) where
  proper : ∀ ⦃x y⦄, T.Adj x y → s x ≠ s y
  tree : ∀ B, region B → (Shape B T).IsTree
  noiso : ∀ B, region B → ∀ x ∈ B.verts, ∃ y ∈ B.verts, T.Adj x y
  expose : open Classical in ∀ B, region B → ∀ M : Finset X,
    B.verts ∩ B.roots ⊂ M → M ⊂ B.verts →
    ∃ Q : Part X, Q.verts ⊆ B.verts ∧ Q.verts.Nonempty ∧ (∀ x ∈ Q.verts, x ∈ M ↔ x ∈ Q.roots) ∧
      ((∃ j, 2 ≤ j ∧ j ≤ k ∧ Nonempty (PathCert T Q j)) ∨ Nonempty (CutCert T s region B Q))

end Erdos571.Port
