import Submission.E571.ConstructPatch

/-! Reading an ordinary subgraph copy off the disjoint maps in a layout. -/
namespace E571.Construct
open Function SimpleGraph

variable {V : Type} {G : SimpleGraph V} {P : Pattern} {k : ℕ}

lemma layMap_node (L : Layout P k G) (e : P.E) (i : Fin (k+1)) :
    layMap P k L.old L.pin L.path (node P k e i) = (L.path e).v i := by
  unfold node
  split_ifs with h₀ h₁
  · obtain rfl : i = 0 := Fin.ext h₀
    exact (L.src e).symm
  · obtain rfl : i = Fin.last k := Fin.ext h₁
    exact (L.dst e).symm
  · change (L.path e).v ⟨i.val-1+1,_⟩ = _
    apply congrArg; apply Fin.ext; dsimp; omega

/-- The replacement path of an old edge in the constructed graph itself is simple. -/
def replacementPath (P : Pattern) (k : ℕ) (e : P.E) : PathN (patch P k).graph k where
  v := node P k e
  inj := node_injective P k e
  adj j := patch_adj_raw P k (.inr (e,j))

/-- In the canonical layout, the joint map on old vertices, pins, and interiors is the identity. -/
def patchLayout (P : Pattern) {k : ℕ} (hk : 1 ≤ k) : Layout P k (patch P k).graph where
  old := old
  pin := pin P k
  path := replacementPath P k
  src := node_zero P k
  dst := node_last P hk
  spoke u := patch_adj_raw P k (.inl u)
  inj := by
    have h (x : P.PatchV k) : layMap P k old (pin P k) (replacementPath P k) x = x := by
      rcases x with u|(s|⟨e,j⟩)
      · rfl
      · rfl
      · exact node_middle P k e j
    intro x y hxy
    exact (h x).symm.trans (hxy.trans (h y))

/-- A layout realizes every named spoke and every consecutive segment of every path. -/
def layoutCopy (L : Layout P k G) : (patch P k).graph.Copy G where
  toHom := {
    toFun := layMap P k L.old L.pin L.path
    map_rel' := by
      have edge (z : PatchE P k) : G.Adj (layMap P k L.old L.pin L.path (left P k z))
          (layMap P k L.old L.pin L.path (right P k z)) := by
        rcases z with u|⟨e,j⟩
        · exact L.spoke u
        · simp only [left,right,layMap_node]; exact (L.path e).adj j
      intro u v h
      rcases (patch_adj P k).1 h with ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact edge z
      · exact (edge z).symm }
  injective' := L.inj

end E571.Construct
