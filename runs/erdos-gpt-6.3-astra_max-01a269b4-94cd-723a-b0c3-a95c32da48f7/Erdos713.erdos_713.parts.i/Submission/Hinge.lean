import Submission.Stroke

/-! Two forks sharing their labels, joined by a third fork across opposite corners. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type}

/-- Copy one arrow over its midpoint. The new start contributes one dimension,
while the new label contributes two. -/
private lemma hinge_start (F : Canvas V) :
    ∃ x a u b z, Fork F x a u b z ∧ F.d {x,u,z} = 3 ∧ F.d {x,a,b} = 5 := by
  obtain ⟨x,a,u,h⟩ := F.start
  obtain ⟨f,hf,hm⟩ := F.copy {u} {x,a,u}
  have r : F.a (f x) (f a) u := by
    simpa only [hf.fix u (mem_singleton_self _)] using hm h
  have m := F.one h
  refine ⟨x,a,u,f a,f x,⟨h,r⟩,?_,?_⟩
  · dcalc [hf.middle F.D (C := {x,u}) {x} (by dsub) (by dsub),m.dxy,m.dy]
  · have l : Move F x a u := .inl h
    dcalc [hf.fresh1 a,m.dyc,m.dy,m.rank,
      l.jump.covered F.D (show {x,a} ⊆ ({x,a,f a} : Finset V) by dsub)]

/-- With both ends fixed, the copied midpoint is independent of the original fork. -/
private lemma hinge_corner (F : Canvas V) :
    ∃ x a u b z α w β, Fork F x a u b z ∧ Fork F x α w β z ∧
      F.d {x,a,b} = 5 ∧ F.d {x,a,b,w} = 6 := by
  obtain ⟨x,a,u,b,z,p,h3,h5⟩ := hinge_start F
  have hxz : F.d {x,z} = 2 := by
    dcalc [h3,F.D.add1 u {x,z},(F.one p.left).dy,
      F.D.add1 x {z},(F.one p.left).dx,(F.one p.right).dx]
  obtain ⟨f,hf,hm⟩ := F.copy {x,z} {x,a,u,b,z}
  have k : Fork F x (f a) (f u) (f b) z := by
    simpa only [hf.fix x (by simp),hf.fix z (by simp)] using p.map hm
  refine ⟨x,a,u,b,z,f a,f u,f b,p,k,h5,?_⟩
  dcalc [hf.fresh1 u,hxz,h3,p.know.eq,h5,
    p.know.covered F.D (show {x,a,b} ⊆ ({x,a,b,f u} : Finset V) by dsub)]

/-- Copy the two forks together over the old labels and the new midpoint. -/
private lemma hinge_pair {F : Canvas V} {x a u b z α w β : V}
    (p : Fork F x a u b z) (k : Fork F x α w β z) (h6 : F.d {x,a,b,w} = 6) :
    ∃ o v y γ, Fork F o a v b y ∧ F.a y γ w ∧ F.d {x,o,a,b,w} = 7 := by
  have h5 : F.d {a,b,w} = 5 := by
    dcalc [h6,F.D.add1 x {a,b,w},(F.one p.left).dx,F.D.add1 w {a,b},
      (F.one k.left).dy,F.D.add1 a {b},(F.one p.left).dc,(F.one p.right).dc]
  obtain ⟨f,hf,hm⟩ := F.copy {a,b,w} {x,u,z,α,β}
  have q : Fork F (f x) a (f u) b (f z) := by
    simpa only [hf.fix a (by simp),hf.fix b (by simp)] using p.map hm
  have r : F.a (f z) (f β) w := by
    simpa only [hf.fix w (by simp)] using hm k.right
  refine ⟨f x,f u,f z,f β,q,r,?_⟩
  dcalc [hf.middle F.D (C := {x,a,b,w}) {x} (by dsub) (by dsub),h5,h6]

/-- Independence of the midpoint from the starts and labels passes to all
six positions, which these starts and labels determine in rank. -/
private lemma hinge_rank {F : Canvas V} {x a u b z o v y w : V}
    (p : Fork F x a u b z) (q : Fork F o a v b y) (hw : F.d {w} = 1)
    (h5 : F.d {x,a,b} = 5) (h7 : F.d {x,o,a,b,w} = 7) :
    F.d {x,u,z,o,v,y,w} = 7 := by
  have h6 : F.d {x,o,a,b} = 6 := by
    dcalc [h7,F.D.add1 w {x,o,a,b},hw,F.D.add1 o {x,a,b},(F.one q.left).dx,h5]
  have h := p.know.both F.D q.know
  have hi := h.add F.D (C := {w}) (by dcalc [h6,h7,hw])
  dcalc [hi,p.twice q h6,hw]

/-- Resample an arrow's label with both ends fixed. It adds one dimension
relative to any specified set containing those ends. -/
private lemma hinge_label {F : Canvas V} {x a w : V} (h : F.a x a w)
    (S : Finset V) (hs : {x,w} ⊆ S) :
    ∃ c, F.a x c w ∧ F.d (insert c S) = F.d S + 1 := by
  obtain ⟨f,hf,hm⟩ := F.copy {x,w} S
  refine ⟨f a,?_,?_⟩
  · simpa only [hf.fix x (by simp),hf.fix w (by simp)] using hm h
  · have e := hf.fresh1 a
    rw [union_eq_right.mpr hs] at e
    dcalc [e,(F.one h).rank,(F.one h).dxy]

theorem hinge (F : Canvas V) : ∃ x u z o v y w a b c e, Hinged F x u z o v y w a b c e := by
  obtain ⟨x,a,u,b,z,α,w,β,p,k,h5,h6⟩ := hinge_corner F
  obtain ⟨o,v,y,γ,q,r,h7⟩ := hinge_pair p k h6
  have hpts := hinge_rank p q (F.one k.left).dy h5 h7
  obtain ⟨c,hc,dc⟩ := hinge_label k.left {x,u,z,o,v,y,w} (by dsub)
  obtain ⟨e,he,de⟩ := hinge_label r {c,x,u,z,o,v,y,w} (by dsub)
  refine ⟨x,u,z,o,v,y,w,a,b,c,e,p,q,⟨hc,he⟩,?_⟩
  dcalc [hpts,dc,de]

end EP713
