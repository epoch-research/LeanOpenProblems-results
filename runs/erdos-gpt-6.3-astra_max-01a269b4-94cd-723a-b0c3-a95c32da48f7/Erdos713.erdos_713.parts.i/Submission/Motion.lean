import Submission.Canvas
import Submission.Knows

/-! Rank transport along one projection, in either direction. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {x c y u v : V}

/-- Traversal of an arrow, ignoring orientation. -/
def Move (F : Canvas V) (x c y : V) : Prop := F.a x c y ∨ F.a y c x

namespace Move
lemma symm (h : Move F x c y) : Move F y c x := Or.symm h

lemma data (h : Move F x c y) : ArrowData F.d x c y := by
  rcases h with h|h
  · exact F.one h
  have m := F.one h
  exact ⟨m.dy,m.dc,m.dx,by dcalc [m.dxy],m.dyc,m.dxc,by dcalc [m.rank]⟩

lemma jump (h : Move F x c y) : Knows F.d {x,c} {y} := ⟨by dcalc [h.data.dxc,h.data.rank]⟩

lemma go (h : Move F x c y) {A : Finset V} (hx : Knows F.d A {x})
    (hc : Knows F.d A {c}) : Knows F.d A {y} := (hx.pair F.D hc).trans F.D h.jump

lemma rect (h : Move F x c y) (g : Move F u c v) : Knows F.d {x,u,c} {x,y,u,v} := by
  have hx : Knows F.d {x,u,c} {x} := Knows.sub (by dsub)
  have hu : Knows F.d {x,u,c} {u} := Knows.sub (by dsub)
  have hc : Knows F.d {x,u,c} {c} := Knows.sub (by dsub)
  exact hx.cons F.D ((h.go hx hc).cons F.D (hu.pair F.D (g.go hu hc)))

lemma swap (h : Move F x c y) (u : V) : F.d {x,u,c} = F.d {y,u,c} := by
  dcalc [h.jump.covered F.D (show {x,c} ⊆ ({x,u,c} : Finset V) by dsub),
    h.symm.jump.covered F.D (show {y,c} ⊆ ({y,u,c} : Finset V) by dsub)]

lemma mix (h : Move F x c y) (g : Move F u c v) (hi : 4 ≤ F.d {x,u,c}) :
    F.d {x,y,u,v} = 4 := by
  have hx : F.d {x,u,c} = 4 := by dcalc [hi,F.D.add1 x {u,c},h.data.dx,g.data.dxc]
  have hy : F.d {y,u,c} = 4 := (h.swap u).symm.trans hx
  have hz : F.d {u,x,c} = 4 := by dcalc [hx]
  have ht : F.d {u,y,c} = 4 := by dcalc [hy]
  have hv : F.d {v,x,c} = 4 := (g.swap x).symm.trans hz
  have hw : F.d {v,y,c} = 4 := (g.swap y).symm.trans ht
  rcases h with h|h <;> rcases g with g|g
  · exact F.two h g hx
  · dcalc [F.two h g (by dcalc [hv])]
  · dcalc [F.two h g hy]
  · dcalc [F.two h g (by dcalc [hw])]

lemma decode (h : Move F x c y) (g : Move F u c v) (hi : 4 ≤ F.d {x,u,c}) :
    Knows F.d {x,y,u,v} {c} := by
  refine ⟨?_⟩
  dcalc [hi,h.mix g hi,(h.rect g).eq,F.D.add1 x {u,c},h.data.dx,g.data.dxc]

lemma decode_pos (h : Move F x c y) (g : Move F u c v) (hi : 4 ≤ F.d {x,y,u,v}) :
    Knows F.d {x,y,u,v} {c} := h.decode g (hi.trans ((h.rect g).le F.D))

end Move

/-- A length-two path through an intermediate position. -/
structure Fork (F : Canvas V) (x a u b z : V) : Prop where
  left : F.a x a u
  right : F.a z b u

namespace Fork
variable {a b z h w : V}
lemma map (p : Fork F x a u b z) {f : V → V} (hf : Maps F.a f) :
    Fork F (f x) (f a) (f u) (f b) (f z) := ⟨hf p.left,hf p.right⟩

lemma know (p : Fork F x a u b z) : Knows F.d {x,a,b} {x,u,z} := by
  have l : Move F x a u := .inl p.left
  have r : Move F u b z := .inr p.right
  have hx : Knows F.d {x,a,b} {x} := Knows.sub (by dsub)
  have hu := l.go hx (Knows.sub (by dsub))
  exact hx.cons F.D (hu.pair F.D (r.go hu (Knows.sub (by dsub))))

/-- Six positions in two simultaneous forks recover both labels. -/
lemma twice (p : Fork F x a u b z) (q : Fork F h a v b w) (hp : F.d {x,h,a,b} = 6) :
    F.d {x,u,z,h,v,w} = 6 := by
  have D := F.D
  have l : Move F x a u := .inl p.left
  have r : Move F u b z := .inr p.right
  have l' : Move F h a v := .inl q.left
  have r' : Move F v b w := .inr q.right
  have hu : Knows F.d {x,h,a,b} {u} := l.jump.up D (by dsub)
  have hv : Knows F.d {x,h,a,b} {v} := l'.jump.up D (by dsub)
  have hx : Knows F.d {u,v,a,b} {x} := l.symm.jump.up D (by dsub)
  have hh : Knows F.d {u,v,a,b} {h} := l'.symm.jump.up D (by dsub)
  have hq : F.d {u,v,a,b} = 6 := by dcalc [(hx.pair D hh).eq,(hu.pair D hv).eq,hp]
  have ha : Knows F.d {x,u,z,h,v,w} {a} := (l.decode l'
    (by dcalc [hp,D.add1 b {x,h,a},r.data.dc])).up D (by dsub)
  have hb : Knows F.d {x,u,z,h,v,w} {b} := (r.decode r'
    (by dcalc [hq,D.add1 a {u,v,b},l.data.dc])).up D (by dsub)
  have h₁ := (p.know.up D (show {x,a,b} ⊆ ({x,h,a,b} : Finset V) by dsub)).union D
    (q.know.up D (by dsub))
  dcalc [hp,h₁.eq,(ha.pair D hb).eq]
end Fork
end EP713
