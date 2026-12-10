import Submission.Erdos595.Rows
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort

/-! Actual graph, rather than a system only of marked triangles. Serializing
sources makes every clique of size three or more peel off its least branch. -/
namespace CorrelatedRows595
open Set Function SimpleGraph
universe u
noncomputable section
variable {T P J A C : Type u} [LinearOrder J] [LinearOrder A]

abbrev Vertex (J A T : Type u) := (Lex (J → A)) ×ₗ T
abbrev branch (x : Vertex J A T) : J → A := ofLex (ofLex x).1
abbrev tag (x : Vertex J A T) : T := (ofLex x).2
abbrev vert (b : J → A) (t : T) : Vertex J A T := toLex (toLex b,t)

def Arc (M : Menu T P) (row : J → P) (x y : Vertex J A T) : Prop :=
  ∃ i, FS (branch x) (branch y) i ∧ M.root (row i) = tag x ∧ tag y ∈ M.heads (row i)

def graph (M : Menu T P) (row : J → P) : SimpleGraph (Vertex J A T) where
  Adj x y := Arc M row x y ∨ Arc M row y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_,sp,_⟩|⟨_,sp,_⟩ <;> exact sp.2.false⟩

variable {M : Menu T P} {row : J → P} {x y z : Vertex J A T}
private theorem tag_ne (edge : Arc M row x y) : tag x ≠ tag y := by
  obtain ⟨i,_,root,mem⟩ := edge
  intro eq
  exact M.avoidsSelf (row i) (root.trans eq ▸ mem)

private theorem arc_lt [WellFoundedLT J] [LinearOrder T] (edge : Arc M row x y) : x < y := by
  obtain ⟨i,sp,_⟩ := edge
  exact Prod.Lex.lt_iff.mpr (Or.inl ⟨i,sp⟩)

private theorem join_min {p q r : J → A} {i j : J} (left : FS p q i) (right : FS q r j) :
    FS p r (min i j) := by
  refine ⟨fun k hk => (left.1 _ (lt_of_lt_of_le hk (min_le_left ..))).trans
    (right.1 _ (lt_of_lt_of_le hk (min_le_right ..))), ?_⟩
  rcases lt_trichotomy i j with lt|rfl|gt
  · rw [min_eq_left lt.le, ← right.1 _ lt]; exact left.2
  · rw [min_self]; exact left.2.trans right.2
  · rw [min_eq_right gt.le, left.1 _ gt]; exact right.2

/-- The third tag of an ordered triangle must be in the row of its first edge. -/
private theorem also_head {i : J} (sp : FS (branch x) (branch y) i)
    (root : M.root (row i) = tag x) (head : tag y ∈ M.heads (row i))
    (xz : Arc M row x z) (yz : Arc M row y z) : tag z ∈ M.heads (row i) := by
  obtain ⟨j,rj,ry,_⟩ := yz
  obtain ⟨k,rk,rx,hz⟩ := xz
  have eq := (diffOfFS rk).unique (diffOfFS (join_min sp rj))
  rcases lt_or_ge i j with lt|le
  · rw [min_eq_left lt.le] at eq
    exact eq ▸ hz
  · rw [min_eq_right le] at eq
    subst k
    exact (tag_ne (show Arc M row x y from ⟨i,sp,root,head⟩) (rx.symm.trans ry)).elim

/-- Includes all four-clique shapes, even ties of consecutive split levels. -/
theorem graph_safe [WellFoundedLT J] [LinearOrder T] (M : Menu T P) (row : J → P) :
    (graph (A := A) M row).CliqueFree 4 := by
  classical
  intro s hs
  let v := s.orderEmbOfFin hs.2
  have edge (i j : Fin 4) (hlt : i < j) : Arc M row (v i) (v j) := by
    rcases hs.1 (s.orderEmbOfFin_mem hs.2 i) (s.orderEmbOfFin_mem hs.2 j) (v.strictMono hlt).ne with e|e
    · exact e
    · exact ((v.strictMono hlt).not_gt (arc_lt e)).elim
  obtain ⟨i,spi,ri,h1⟩ := edge 0 1 (by decide)
  obtain ⟨j,spj,rj,h2⟩ := edge 1 2 (by decide)
  have ha := also_head spi ri h1 (edge 0 2 (by decide)) (edge 1 2 (by decide))
  have hb := also_head spi ri h1 (edge 0 3 (by decide)) (edge 1 3 (by decide))
  have hc := also_head spj rj h2 (edge 1 3 (by decide)) (edge 2 3 (by decide))
  have nested := M.guard (row i) (row j) (rj ▸ h1)
  exact tag_ne (edge 2 3 (by decide)) (nested ⟨ha,h2⟩ ⟨hb,hc⟩)

end
end CorrelatedRows595
