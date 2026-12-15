import Submission.Stroke

/-! Crossing the two halves of a hinged configuration with those of a copy. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {x u z o v y w a b c e : V}

/-- Copy over the outer points and the joint labels. Only `x` is needed for
freshness, as together with the labels it determines `w` and `y` in rank. -/
private lemma cross_ranks (H : Hinged F x u z o v y w a b c e) {f : V → V}
    (hf : CopyOver F.G F.d {c,e,o,z,u,v} {x} f)
    (q : Fork F (f x) c (f w) e (f y)) :
    F.d {x,w,y,f x,f w,f y} = 6 ∧ F.d {x,w,y,f x,f w,f y,o,z,u,v} = 10 := by
  have D := F.D
  have hx := (F.one H.joint.left).dx
  have hs : F.d {o,z,u,v} ≤ 4 := by
    dcalc [D.sub {o,v} {z,u},(F.one H.second.left).dxy,(F.one H.first.right).dxy]
  have hc : F.d {c,e} ≤ 4 := by
    dcalc [D.add1 c {e},(F.one H.joint.left).dc,(F.one H.joint.right).dc]
  have hb : F.d {c,e,o,z,u,v} ≤ 8 := by dcalc [D.sub {c,e} {o,z,u,v},hc,hs]
  obtain ⟨_,h8,h9⟩ := D.saturated hx.le hb
    (by dcalc [H.rank,H.joint.know.cost D {c,e,o,z,u,v}])
  have h10 : F.d {x,f x,c,e,o,z,u,v} = 10 := by dcalc [hf.fresh1 x,h9,h8,hx]
  have hd : F.d {x,f x,c,e} ≤ 6 := by
    dcalc [D.add1 x {f x,c,e},D.add1 (f x) {c,e},hx,(F.one q.left).dx,hc]
  obtain ⟨h6,h4,hi⟩ := D.saturated hd hs (by dcalc [h10])
  -- The six joint positions attain the same rank as their starts and labels,
  -- and inherit independence from the four outer positions.
  have hp := H.joint.twice q h6
  have hk := H.joint.know.both D q.know
  have hi' := hk.add D (C := {o,z,u,v}) (by dcalc [hi])
  exact ⟨hp,by dcalc [hi',hp,h4]⟩

/-- The six joint positions and `z` have rank seven, so resampling the
remaining three outer positions over them raises the rank from ten to thirteen. -/
private lemma cross_final (H : Hinged F x u z o v y w a b c e) {x' w' y' : V} {g : V → V}
    (hg : CopyOver F.G F.d {x,w,y,x',w',y',z} {o,u,v} g)
    (h6 : F.d {x,w,y,x',w',y'} = 6) (h10 : F.d {x,w,y,x',w',y',o,z,u,v} = 10) :
    F.d {g o,g v,y,w,x,u,z,g u,x',w',y',v,o} = 13 := by
  have h7 : F.d {x,w,y,x',w',y',z} = 7 := by
    dcalc [h10,h6,F.D.add1 z {x,w,y,x',w',y'},(F.one H.first.right).dx,
      F.D.sub {o,u,v} {x,w,y,x',w',y',z},F.D.add1 u {o,v},
      (F.one H.first.left).dy,(F.one H.second.left).dxy]
  dcalc [hg.fresh {o,u,v},h10,h7]

theorem Hinged.puzzle (H : Hinged F x u z o v y w a b c e) : Puzzle F := by
  obtain ⟨f,hf,hm⟩ := F.copy {c,e,o,z,u,v} {x}
  have q : Fork F (f x) c (f w) e (f y) := by
    simpa only [hf.fix c (by simp),hf.fix e (by simp)] using H.joint.map hm
  have i : Fork F (f x) (f a) u (f b) z := by
    simpa only [hf.fix u (by simp),hf.fix z (by simp)] using H.first.map hm
  have j : Fork F o (f a) v (f b) (f y) := by
    simpa only [hf.fix o (by simp),hf.fix v (by simp)] using H.second.map hm
  obtain ⟨h6,h10⟩ := cross_ranks H hf q
  -- Use the copied left halves with the old right halves for P, and the
  -- opposite pairing for R. Only the P forks undergo the second copy.
  have p : Fork F (f x) (f a) u b z := ⟨i.left,H.first.right⟩
  have p' : Fork F o (f a) v b y := ⟨j.left,H.second.right⟩
  obtain ⟨g,hg,gn⟩ := F.copy {x,w,y,f x,f w,f y,z} {o,u,v}
  refine ⟨g o,g v,y,w,x,u,z,g u,f x,f w,f y,v,o,g (f a),g b,c,e,a,f b,
    ?_,H.joint,⟨H.first.left,i.right⟩,?_,q,⟨H.second.left,j.right⟩,cross_final H hg h6 h10⟩
  · simpa only [hg.fix y (by simp)] using p'.map gn
  · simpa only [hg.fix (f x) (by simp),hg.fix z (by simp)] using p.map gn

end EP713
