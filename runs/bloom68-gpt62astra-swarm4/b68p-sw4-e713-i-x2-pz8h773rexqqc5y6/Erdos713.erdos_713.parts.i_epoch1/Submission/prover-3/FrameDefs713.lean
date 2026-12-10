import FormalConjecturesUtil

/-!
# Ordered clean Fano frames in an ordinary simple graph

The only parameters counted are the four original corners `(a,b,c,d)`.
All ten other labels are functions of those corners. No bipartition of the
host and no global codegree bound are used.
-/

namespace Erdos713.FrameInter

open scoped Classical
noncomputable section

abbrev Quad (V : Type*) := V × V × V × V

variable {V : Type*} (G : SimpleGraph V)

/-- The pair has exactly one common neighbor (not just a chosen witness). -/
def uc (x y : V) : Prop := (G.commonNeighbors x y).ncard = 1

/-- A total choice of join/intersection, with no `Inhabited V` requirement.
At every use on a clean frame the common neighbor is unique. -/
def join (x y : V) : V :=
  if h : (G.commonNeighbors x y).Nonempty then h.choose else x

variable {G}

theorem uc.join_adj {x y : V} (h : uc G x y) :
    G.Adj x (join G x y) ∧ G.Adj y (join G x y) := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
  have hn : (G.commonNeighbors x y).Nonempty := ha ▸ Set.singleton_nonempty a
  rw [join, dif_pos hn]
  exact G.mem_commonNeighbors.mp hn.choose_spec

theorem uc.eq_of_adj {x y a b : V} (h : uc G x y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxb : G.Adj x b) (hyb : G.Adj y b) : a = b := by
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h
  have ha := G.mem_commonNeighbors.mpr ⟨hxa, hya⟩
  have hb := G.mem_commonNeighbors.mpr ⟨hxb, hyb⟩
  rw [hc, Set.mem_singleton_iff] at ha hb
  exact ha.trans hb.symm

theorem uc.join_eq {x y a : V} (h : uc G x y) (hxa : G.Adj x a) (hya : G.Adj y a) :
    join G x y = a := h.eq_of_adj h.join_adj.1 h.join_adj.2 hxa hya

/-- Six side lines, three diagonal points, and their common line. -/
structure Labels (V : Type*) where
  ab : V
  cd : V
  ac : V
  bd : V
  ad : V
  bc : V
  X : V
  Y : V
  Z : V
  l : V

variable (G)

/-- All additional roles are fixed functions of the ordered tuple. -/
def labels (q : Quad V) : Labels V :=
  let ab := join G q.1 q.2.1
  let cd := join G q.2.2.1 q.2.2.2
  let ac := join G q.1 q.2.2.1
  let bd := join G q.2.1 q.2.2.2
  let ad := join G q.1 q.2.2.2
  let bc := join G q.2.1 q.2.2.1
  let X := join G ab cd
  let Y := join G ac bd
  let Z := join G ad bc
  ⟨ab, cd, ac, bd, ad, bc, X, Y, Z, join G X Y⟩

/-- List in the fixed order `a,b,c,d,ab,cd,ac,bd,ad,bc,X,Y,Z,l`. -/
def frameVertices (q : Quad V) : List V :=
  let B := labels G q
  [q.1, q.2.1, q.2.2.1, q.2.2.2, B.ab, B.cd, B.ac, B.bd, B.ad, B.bc, B.X, B.Y, B.Z, B.l]

/-- At an original corner, each two of its three lines meet uniquely, and its
line in each diagonal direction is unique. Incidences will follow from joins. -/
structure CleanCorner (X Y Z p r c s : V) : Prop where
  rc : uc G r c
  rs : uc G r s
  cs : uc G c s
  px : uc G p X
  py : uc G p Y
  pz : uc G p Z

/-- Clean copies of the **unsplit** frame; their exit line is shared by all
three diagonal points. No nonincidences are prescribed. -/
structure CleanFrame (q : Quad V) : Prop where
  distinct : (frameVertices G q).Nodup
  sides : uc G q.1 q.2.1 ∧ uc G q.2.2.1 q.2.2.2 ∧
    uc G q.1 q.2.2.1 ∧ uc G q.2.1 q.2.2.2 ∧ uc G q.1 q.2.2.2 ∧ uc G q.2.1 q.2.2.1
  opposites : let B := labels G q; uc G B.ab B.cd ∧ uc G B.ac B.bd ∧ uc G B.ad B.bc
  rootXY : uc G (labels G q).X (labels G q).Y
  rootZ : G.Adj (labels G q).Z (labels G q).l
  atA : let B := labels G q; CleanCorner G B.X B.Y B.Z q.1 B.ab B.ac B.ad
  atB : let B := labels G q; CleanCorner G B.X B.Y B.Z q.2.1 B.ab B.bd B.bc
  atC : let B := labels G q; CleanCorner G B.X B.Y B.Z q.2.2.1 B.cd B.ac B.bc
  atD : let B := labels G q; CleanCorner G B.X B.Y B.Z q.2.2.2 B.cd B.bd B.ad

/-- Only the four ordered original corners are counted. -/
def cleanFrames [Fintype V] : Finset (Quad V) := Finset.univ.filter (CleanFrame G)

@[simp] theorem mem_cleanFrames [Fintype V] {q : Quad V} :
    q ∈ cleanFrames G ↔ CleanFrame G q := by simp [cleanFrames]

/-- All 21 ordinary Fano flags. The `X,Y,Z` pairs are oriented *from* the
point toward its two side lines. This orientation directly types chart labels. -/
structure Flags (q : Quad V) (B : Labels V) : Prop where
  ab : G.Adj q.1 B.ab ∧ G.Adj q.2.1 B.ab
  cd : G.Adj q.2.2.1 B.cd ∧ G.Adj q.2.2.2 B.cd
  ac : G.Adj q.1 B.ac ∧ G.Adj q.2.2.1 B.ac
  bd : G.Adj q.2.1 B.bd ∧ G.Adj q.2.2.2 B.bd
  ad : G.Adj q.1 B.ad ∧ G.Adj q.2.2.2 B.ad
  bc : G.Adj q.2.1 B.bc ∧ G.Adj q.2.2.1 B.bc
  X : G.Adj B.X B.ab ∧ G.Adj B.X B.cd
  Y : G.Adj B.Y B.ac ∧ G.Adj B.Y B.bd
  Z : G.Adj B.Z B.ad ∧ G.Adj B.Z B.bc
  l : G.Adj B.l B.X ∧ G.Adj B.l B.Y ∧ G.Adj B.l B.Z

variable {G} {q : Quad V}

theorem CleanFrame.flags (h : CleanFrame G q) : Flags G q (labels G q) := by
  obtain ⟨hab, hcd, hac, hbd, had, hbc⟩ := h.sides
  obtain ⟨hX, hY, hZ⟩ := h.opposites
  exact ⟨hab.join_adj, hcd.join_adj, hac.join_adj, hbd.join_adj, had.join_adj, hbc.join_adj,
    ⟨hX.join_adj.1.symm, hX.join_adj.2.symm⟩, ⟨hY.join_adj.1.symm, hY.join_adj.2.symm⟩,
    ⟨hZ.join_adj.1.symm, hZ.join_adj.2.symm⟩,
    ⟨h.rootXY.join_adj.1.symm, h.rootXY.join_adj.2.symm, h.rootZ.symm⟩⟩

theorem CleanFrame.ne_label (h : CleanFrame G q) {i j : Fin 14} (hij : i ≠ j) :
    (frameVertices G q).get i ≠ (frameVertices G q).get j :=
  fun e => hij (h.distinct.get_inj_iff.mp e)

variable (G)

/-- A chart root is ordered `(l,X,Y,Z)`. -/
def IsRoot (u : Quad V) : Prop := [u.2.1, u.2.2.1, u.2.2.2].Nodup ∧
  G.Adj u.1 u.2.1 ∧ G.Adj u.1 u.2.2.1 ∧ G.Adj u.1 u.2.2.2

def roots [Fintype V] : Finset (Quad V) := Finset.univ.filter (IsRoot G)

@[simp] theorem mem_roots [Fintype V] {u : Quad V} : u ∈ roots G ↔ IsRoot G u := by simp [roots]

def frameRoot (q : Quad V) : Quad V :=
  let B := labels G q; (B.l, B.X, B.Y, B.Z)

/-- Unencoded cell witness. Membership of `r,c,s` in the appropriate
neighborhoods is separately required when coding the chart. `distinct` in
particular excludes the root line from all three alphabets at filled cells. -/
structure Cell (u : Quad V) (p r c s : V) : Prop where
  distinct : [p, r, c, s, u.2.1, u.2.2.1, u.2.2.2, u.1].Nodup
  pr : G.Adj p r
  pc : G.Adj p c
  ps : G.Adj p s
  clean : CleanCorner G u.2.1 u.2.2.1 u.2.2.2 p r c s

variable {G}

local macro "frame_sublist" : tactic => `(tactic|
  (unfold frameVertices
   repeat first
     | exact List.nil_sublist _
     | apply List.Sublist.cons_cons
     | apply List.Sublist.cons))

theorem CleanFrame.isRoot (h : CleanFrame G q) : IsRoot G (frameRoot G q) := by
  refine ⟨List.Nodup.sublist ?_ h.distinct, h.flags.l⟩
  frame_sublist

/-- The four geometric cell witnesses, retaining the original corner order. -/
theorem CleanFrame.cells (h : CleanFrame G q) :
    let B := labels G q; let u := frameRoot G q
    Cell G u q.1 B.ab B.ac B.ad ∧ Cell G u q.2.1 B.ab B.bd B.bc ∧
    Cell G u q.2.2.1 B.cd B.ac B.bc ∧ Cell G u q.2.2.2 B.cd B.bd B.ad := by
  let f := h.flags
  refine ⟨⟨List.Nodup.sublist ?_ h.distinct, f.ab.1, f.ac.1, f.ad.1, h.atA⟩,
    ⟨List.Nodup.sublist ?_ h.distinct, f.ab.2, f.bd.1, f.bc.1, h.atB⟩,
    ⟨List.Nodup.sublist ?_ h.distinct, f.cd.1, f.ac.2, f.bc.2, h.atC⟩,
    ⟨List.Nodup.sublist ?_ h.distinct, f.cd.2, f.bd.2, f.ad.2, h.atD⟩⟩ <;> frame_sublist

end
end Erdos713.FrameInter
