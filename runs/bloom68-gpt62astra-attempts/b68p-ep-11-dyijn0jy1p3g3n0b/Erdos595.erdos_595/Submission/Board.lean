import Submission.Focus

/-!
# The two splitting coordinates

A state `u` consists of a level and an inner path. An edge out of `u` can use
any licensed fan `S`: its targets have higher levels, and the inner paths of
targets at different levels split at the level of `u`. A vertex also carries
an outer path. Its first disagreement with the outer path at the other end
must be exactly the coordinate `(u,S)`. Coordinates are ordered by level
first. Thus in a clique the edges out of its least vertex all use one fan.

For the arrow, apply `path_array` to the table of actual edge colors on all
pairs of states. This makes the color from `(u,S)` to a member `v` independent
of the fan later chosen at `v`. Record at `u,v` the set of colors available
over all such `S`. By `focus` there is one licensed fan where this set agrees
on spokes and forward base edges. Two of its uncountably many spokes have the
same actual color. Membership in the equal set on the base edge supplies its
fan, closing a triangle in that color.
-/

namespace E595
noncomputable section
open SimpleGraph

structure Payload where
  src : Inner
  fan : Set State

instance : LinearOrder Payload := (exists_wellFoundedLT Payload).choose
instance : WellFoundedLT Payload := (exists_wellFoundedLT Payload).choose_spec

abbrev Coord := D ×ₗ Payload

def coord (u : State) (S : Set State) : Coord := toLex (u.1, ⟨u.2,S⟩)

theorem coord_lt {u v : State} {S T : Set State} (h : u.1 < v.1) : coord u S < coord v T :=
  Prod.Lex.left _ _ h

abbrev Table := State → State → ℕ
abbrev Outer := Paths Coord (Fin 1) Table

structure Vertex where
  state : State
  path : Outer

def Jump (a b : Vertex) : Prop := ∃ S : Set State,
  Licensed a.state S ∧ b.state ∈ S ∧ Split (coord a.state S) a.path b.path

namespace Jump
variable {a b c : Vertex}

def fan (h : Jump a b) : Set State := h.choose

theorem lic (h : Jump a b) : Licensed a.state h.fan := h.choose_spec.1
theorem mem (h : Jump a b) : b.state ∈ h.fan := h.choose_spec.2.1
theorem split (h : Jump a b) : Split (coord a.state h.fan) a.path b.path := h.choose_spec.2.2
theorem lt (h : Jump a b) : a.state.1 < b.state.1 := h.lic.1 _ h.mem

/-- From the first vertex of an increasing triangle both edges use one fan. -/
theorem fan_eq (ab : Jump a b) (ac : Jump a c) (bc : Jump b c) : ab.fan = ac.fan :=
  congrArg (fun k : Coord => (ofLex k).2.fan)
    ((ab.split.extend (coord_lt ab.lt) bc.split).unique ac.split)

end Jump

def board : SimpleGraph Vertex where
  Adj a b := Jump a b ∨ Jump b a
  symm.symm _ _ := Or.symm
  loopless.irrefl a h := (lt_irrefl a.state.1) (h.elim id id).lt

private theorem no_chain {a b c d : Vertex} (ab : Jump a b) (ac : Jump a c) (ad : Jump a d)
    (bc : Jump b c) (bd : Jump b d) (cd : Jump c d) : False := by
  have hc : c.state ∈ ab.fan := ab.fan_eq ac bc ▸ ac.mem
  have hd : d.state ∈ ab.fan := ab.fan_eq ad bd ▸ ad.mem
  have hd' : d.state ∈ bc.fan := bc.fan_eq bd cd ▸ bd.mem
  have h := ab.lic.2 _ hc _ hd cd.lt
  have h' := bc.lic.2 _ bc.mem _ hd' cd.lt
  exact ab.lt.ne (h.unique h')

/-- In a four-clique the last two inner paths would have to split at both
of the first two levels. -/
theorem board_free : board.CliqueFree 4 := by
  classical
  by_contra hn
  let e := topEmbeddingOfNotCliqueFree hn
  have adj {i j : Fin 4} (h : i ≠ j) : board.Adj (e i) (e j) := e.map_rel_iff.mpr h
  let age (i : Fin 4) := (e i).state.1
  have inj : Function.Injective age := by
    intro i j h
    by_contra hn'
    rcases adj hn' with f|f
    · exact f.lt.ne h
    · exact f.lt.ne h.symm
  let emb : Fin 4 ↪ D := ⟨age,inj⟩
  let s := Finset.univ.map emb
  let o := s.orderIsoOfFin (show s.card = 4 by simp [s])
  have H (i : Fin 4) : ∃ j, age j = (o i).val := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (o i).property
    exact ⟨j,hj⟩
  choose idx hidx using H
  have ord : StrictMono (fun i => age (idx i)) := by
    intro i j hij
    simp only [hidx]
    exact o.strictMono hij
  have up {i j : Fin 4} (h : i < j) : Jump (e (idx i)) (e (idx j)) := by
    have hab := ord h
    exact (adj (fun h' => hab.ne (congrArg age h'))).resolve_right fun rev => hab.asymm rev.lt
  exact no_chain (up (by decide : (0 : Fin 4) < 1)) (up (by decide : (0 : Fin 4) < 2))
    (up (by decide : (0 : Fin 4) < 3)) (up (by decide : (1 : Fin 4) < 2))
    (up (by decide : (1 : Fin 4) < 3)) (up (by decide : (2 : Fin 4) < 3))

/-- The double splitting construction works for arbitrary labels. We do not
need symmetry or any condition on labels of nonedges. -/
theorem board_arrow (c : Vertex → Vertex → ℕ) : ∃ x y z : Vertex,
    Jump x y ∧ Jump x z ∧ Jump y z ∧ c x y = c x z ∧ c x z = c y z := by
  let tab (x y : Outer) : Table := fun u v => c ⟨u,x⟩ ⟨v,y⟩
  obtain ⟨x,m,H⟩ := path_array tab
  let pos (u : State) (S : Set State) : Coord ×ₗ Fin 1 := toLex (coord u S,0)
  let atFan (u : State) (S : Set State) : Vertex := ⟨u,x (pos u S)⟩
  let n (u : State) (S : Set State) (v : State) := m (pos u S) u v
  have step {u v : State} {S T : Set State} (hs : Licensed u S) (hv : v ∈ S) :
      Jump (atFan u S) (atFan v T) ∧ c (atFan u S) (atFan v T) = n u S v := by
    have hp : pos u S < pos v T := Prod.Lex.left _ _ (coord_lt (hs.1 v hv))
    obtain ⟨hf,hm⟩ := H _ _ hp
    exact ⟨⟨S,hs,hv,hf⟩, congrFun (congrFun hm u) v⟩
  let F (u v : State) : Set ℕ := {j | ∃ S, Licensed u S ∧ v ∈ S ∧ n u S v = j}
  obtain ⟨u,v,hs,_,hF⟩ := focus F
  let S := Set.range v
  have hv (a : Name) : v a ∈ S := ⟨a,rfl⟩
  obtain ⟨a,b,hab,he⟩ := repeat_color fun a => n u S (v a)
  have hn : n u S (v a) ∈ F u (v a) := ⟨S,hs,hv _,rfl⟩
  rw [hF a b hab] at hn
  obtain ⟨T,hT,hb,hj⟩ := hn
  let E : Set State := ∅
  have h₀₁ := step (T := T) hs (hv a)
  have h₀₂ := step (T := E) hs (hv b)
  have h₁₂ := step (T := E) hT hb
  exact ⟨_,_,_,h₀₁.1,h₀₂.1,h₁₂.1,h₀₁.2.trans (he.trans h₀₂.2.symm),
    h₀₂.2.trans (he.symm.trans (hj.symm.trans h₁₂.2.symm))⟩

end
end E595
