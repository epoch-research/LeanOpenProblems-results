import Submission.Common

/-! # Terminal sets and reversal of a two-hub web -/
namespace Erdos571.Work
open SimpleGraph Finset Function
variable {U : Type} {G : SimpleGraph U} {k : ℕ}

/-- Use a chain from its other end. -/
def Chain.reverse {x y : U} (c : Chain G k x y) : Chain G k y x where
  pt i := c.pt i.rev
  first := by simpa only [Fin.rev_zero] using c.last
  last := by simpa only [Fin.rev_last] using c.first
  adj i := by simpa only [Fin.rev_castSucc, Fin.rev_succ] using (c.adj i.rev).symm

@[simp] theorem Chain.reverse_mid {x y : U} (c : Chain G k x y) (m : Fin k) :
    c.reverse.mid m = c.mid m.rev := by simp only [Chain.reverse,Chain.mid,Fin.rev_succ,Fin.rev_castSucc]; rfl

namespace Web
variable (w : Web G k)

/-- The two disjoint sets of terminals occurring in pairs. -/
noncomputable def side (b : Bool) : Finset U := by
  classical exact if b then w.pairs.image Prod.snd else w.pairs.image Prod.fst

@[simp] theorem mem_side_false {z : U} : z ∈ w.side false ↔ ∃ y, (z,y) ∈ w.pairs := by
  classical
  simp only [side,Bool.false_eq_true,↓reduceIte,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,he⟩; change x = z at he; subst x; exact ⟨y,h⟩
  · exact fun ⟨y,h⟩ => ⟨(z,y),h,rfl⟩

@[simp] theorem mem_side_true {z : U} : z ∈ w.side true ↔ ∃ x, (x,z) ∈ w.pairs := by
  classical
  simp only [side,↓reduceIte,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,he⟩; change y = z at he; subst y; exact ⟨x,h⟩
  · exact fun ⟨x,h⟩ => ⟨(x,z),h,rfl⟩

theorem sides_disjoint : Disjoint (w.side false) (w.side true) := by
  apply Finset.disjoint_left.mpr; intro z hz hz'
  obtain ⟨y,hy⟩ := w.mem_side_false.mp hz; obtain ⟨x,hx⟩ := w.mem_side_true.mp hz'
  exact w.separate (z,y) hy (x,z) hx rfl

noncomputable def terminals : Finset U := by classical exact w.side false ∪ w.side true

theorem mem_terminals {z : U} : z ∈ w.terminals ↔ z ∈ w.side false ∨ z ∈ w.side true := by
  classical exact mem_union

theorem side_subset_terminals (b : Bool) : w.side b ⊆ w.terminals := by
  cases b <;> intro z h <;> exact w.mem_terminals.mpr (by tauto)

def atHub (b : Bool) : U := if b then w.v else w.u

theorem atHub_injective : Injective w.atHub := by
  intro b c; cases b <;> cases c <;> simp [atHub,w.uv,w.uv.symm]

theorem adj_of_mem_side {b : Bool} {z : U} (h : z ∈ w.side b) : G.Adj (w.atHub b) z := by
  cases b
  · obtain ⟨y,hy⟩ := w.mem_side_false.mp h; exact w.leftNbr (z,y) hy
  · obtain ⟨x,hx⟩ := w.mem_side_true.mp h; exact w.rightNbr (x,z) hx

theorem terminal_ne_hub {z : U} (hz : z ∈ w.terminals) (b : Bool) : z ≠ w.atHub b := by
  rcases w.mem_terminals.mp hz with h | h
  · obtain ⟨y,hy⟩ := w.mem_side_false.mp h
    cases b
    · exact (w.leftNbr (z,y) hy).ne.symm
    · exact w.leftNotV (z,y) hy
  · obtain ⟨x,hx⟩ := w.mem_side_true.mp h
    cases b
    · exact w.rightNotU (x,z) hx
    · exact (w.rightNbr (x,z) hx).ne.symm

theorem mid_ne_hub (p : ↥w.pairs) (m : Fin k) (b : Bool) : (w.paths p).mid m ≠ w.atHub b := by
  cases b
  · exact (w.midOff p m).1
  · exact (w.midOff p m).2.1

theorem mid_ne_terminal (p : ↥w.pairs) (m : Fin k) {z : U} (hz : z ∈ w.terminals) :
    (w.paths p).mid m ≠ z := by
  rcases w.mem_terminals.mp hz with h | h
  · obtain ⟨y,hy⟩ := w.mem_side_false.mp h; exact ((w.midOff p m).2.2 (z,y) hy).1
  · obtain ⟨x,hx⟩ := w.mem_side_true.mp h; exact ((w.midOff p m).2.2 (x,z) hx).2

private def flippedPairs := w.pairs.map (Equiv.prodComm U U).toEmbedding

private lemma mem_flippedPairs {p : U × U} : p ∈ w.flippedPairs ↔ p.swap ∈ w.pairs := mem_map_equiv

private abbrev originalPair (p : ↥w.flippedPairs) : ↥w.pairs := ⟨p.val.swap, w.mem_flippedPairs.mp p.prop⟩

private lemma originalPair_inj : Injective w.originalPair :=
  fun _ _ h => Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))

/-- Interchange both hubs and all terminal pairs; reverse all representative chains. -/
def flip : Web G k where
  u := w.v
  v := w.u
  uv := w.uv.symm
  pairs := w.flippedPairs
  leftNbr p hp := w.rightNbr p.swap (w.mem_flippedPairs.mp hp)
  rightNbr p hp := w.leftNbr p.swap (w.mem_flippedPairs.mp hp)
  leftNotV p hp := w.rightNotU p.swap (w.mem_flippedPairs.mp hp)
  rightNotU p hp := w.leftNotV p.swap (w.mem_flippedPairs.mp hp)
  separate p hp q hq := (w.separate q.swap (w.mem_flippedPairs.mp hq) p.swap (w.mem_flippedPairs.mp hp)).symm
  paths p := (w.paths (w.originalPair p)).reverse
  privateMid := by
    rintro ⟨p,m⟩ ⟨q,n⟩ h
    have he : (w.originalPair p, m.rev) = (w.originalPair q, n.rev) :=
      w.privateMid (by simpa only [Chain.reverse_mid] using h)
    exact Prod.ext (w.originalPair_inj (congrArg Prod.fst he)) (Fin.rev_inj.mp (congrArg Prod.snd he))
  midOff p m := by
    simp only [Chain.reverse_mid]
    obtain ⟨hu,hv,h⟩ := w.midOff (w.originalPair p) m.rev
    exact ⟨hv,hu,fun q hq => (h q.swap (w.mem_flippedPairs.mp hq)).symm⟩

@[simp] theorem mem_flip_pairs {p : U × U} : p ∈ w.flip.pairs ↔ p.swap ∈ w.pairs := w.mem_flippedPairs
@[simp] theorem side_flip (b : Bool) : w.flip.side b = w.side (!b) := by
  ext z; cases b <;> simp
@[simp] theorem terminals_flip : w.flip.terminals = w.terminals := by
  ext z; simp only [mem_terminals,side_flip,Bool.not_true,Bool.not_false,or_comm]

end Web
end Erdos571.Work
