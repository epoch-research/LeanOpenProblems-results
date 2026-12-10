import Submission.E101.Extract.JensenDyadic
import Submission.E101.Geometry.RankLocalBasic

/-!
# Dyadic squares with half-open bills and closed rank vertices

`lev` is the *absolute* exponent (larger is coarser), `a` the quotient
address on the Jensen board. A `Partition` covers unit cells exactly once.
The one-sided clipping in `halo` is inactive inside the quarter top.
-/
namespace E101.RankTree
open Finset RankBill RankLocal

abbrev Addr := ℕ × ℕ

structure Node where
  lev : ℕ
  a : Addr
  deriving DecidableEq, Inhabited, Repr

namespace Node

def side (S : Node) : ℕ := 2 ^ S.lev
def x (S : Node) := S.a.1 * S.side
def y (S : Node) := S.a.2 * S.side
def rect (S : Node) := Rect.square S.x S.y S.side
abbrev cells (S : Node) := S.rect.cells

theorem side_pos (S : Node) : 0 < S.side := Nat.two_pow_pos _
theorem cells_eq (S : Node) : S.cells = Jensen.tile S.lev S.a := rfl
@[simp] theorem card_cells (S : Node) : S.cells.card = S.side^2 := Jensen.tile_card ..
theorem mem_cells {S : Node} {p : Addr} : p ∈ S.cells ↔ Jensen.address S.lev p = S.a := Jensen.mem_tile

theorem corner_mem (S : Node) : (S.x,S.y) ∈ S.cells := by
  have := S.side_pos; simp only [Rect.mem_cells,rect,Rect.square]; omega

/-- Recover endpoint containment from a statement about half-open atoms. -/
theorem fits_of_cells {S : Node} {R : Rect} (h : S.cells ⊆ R.cells) : Fits S.rect R := by
  have := S.side_pos
  have lo := Rect.mem_cells.mp (h S.corner_mem)
  have ht : (S.x+S.side-1,S.y+S.side-1) ∈ S.cells := by
    simp only [Rect.mem_cells,rect,Rect.square]; omega
  have hi := Rect.mem_cells.mp (h ht)
  constructor <;> dsimp only [rect,Rect.square] <;> omega

/-- Intersecting dyadic squares nest, including on quotient-address boundaries. -/
theorem subset_of_overlap {T M : Node} (hl : T.lev ≤ M.lev) (h : ¬ Disjoint T.cells M.cells) :
    T.cells ⊆ M.cells := by
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hl
  intro z hz; apply mem_cells.mpr
  rw [← mem_cells.mp hp',hn,Jensen.address_add,Jensen.address_add,mem_cells.mp hp,mem_cells.mp hz]

theorem eq_of_overlap {T M : Node} (hl : T.lev = M.lev) (h : ¬ Disjoint T.cells M.cells) : T = M := by
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp h
  have ha := (mem_cells.mp hp).symm.trans (hl.symm ▸ mem_cells.mp hp')
  cases T; cases M; congr

/-- `m` side-lengths on each side of the square. -/
def halo (S : Node) (m : ℕ) : Rect :=
  ⟨S.x-m*S.side,S.x+S.side+m*S.side,S.y-m*S.side,S.y+S.side+m*S.side⟩

theorem halo_mono {T M : Node} (h : T.cells ⊆ M.cells) (m : ℕ) : (T.halo m).cells ⊆ (M.halo m).cells := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits_of_cells h
  dsimp only [rect,Rect.square] at h₁ h₂ h₃ h₄
  have hm := Nat.mul_le_mul_left m (show T.side ≤ M.side by omega)
  apply Rect.cells_subset <;> dsimp only [halo] <;> omega

theorem card_halo_le (S : Node) (m : ℕ) : (S.halo m).cells.card ≤ (2*m+1)^2 * S.side^2 := by
  rw [Rect.card_cells]
  dsimp only [halo]
  calc
    _ ≤ (S.side+2*(m*S.side))*(S.side+2*(m*S.side)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Designated quarter of `H`: address `(1,1)` in its 4-by-4 array. -/
def quarter (l : ℕ) (a : Addr) : Node := ⟨l,(4*a.1+1,4*a.2+1)⟩

theorem quarter_margin (l : ℕ) (a : Addr) : ((quarter l a).halo 1).cells ⊆ (mk (l+2) a).cells := by
  apply Rect.cells_subset <;>
    simp [quarter,rect,Rect.square,halo,x,y,side,pow_add,add_mul] <;> ring_nf <;> omega

def Child (C S : Node) : Prop := C.lev+1 = S.lev ∧ C.a ∈ Jensen.tile 1 S.a

theorem Child.sub {C S : Node} (h : Child C S) : C.cells ⊆ S.cells := by
  intro z hz; apply mem_cells.mpr
  rw [← h.1,Jensen.address_add,mem_cells.mp hz,Jensen.mem_tile.mp h.2]

end Node

/-- A partition of rank cells, not the false assertion that *closed* squares
are disjoint on their shared edges. -/
structure Partition (F : Finset Node) (Q : Node) : Prop where
  disjoint : (F : Set Node).PairwiseDisjoint Node.cells
  cover : F.biUnion Node.cells = Q.cells

namespace Partition
variable {F : Finset Node} {Q : Node}

theorem subset (h : Partition F Q) {S} (hs : S ∈ F) : S.cells ⊆ Q.cells :=
  h.cover ▸ subset_biUnion_of_mem Node.cells hs

theorem area (h : Partition F Q) : ∑ S ∈ F, S.side^2 = Q.side^2 := by
  simp only [← Node.card_cells, ← card_biUnion h.disjoint, h.cover]

end Partition
end E101.RankTree
