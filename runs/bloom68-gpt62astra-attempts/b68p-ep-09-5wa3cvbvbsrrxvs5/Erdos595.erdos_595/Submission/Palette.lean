import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Order.Extension.Well

/-!
# A graph forcing monochromatic triangles in countably many colors

The graph (`TermHost.graph`) is constructed before the edge coloring is given.
Its vertices have levels in a well-order. A vertex's neighbors below its level
induce a triangle-free graph, so there is no four-clique. Conversely, every
small enough triangle-free test set below a level is the exact lower
neighborhood of a large batch of vertices at that level.

For a fixed coloring, we build batches on the tree of possible histories.
Each trial has a role in a triangle-free shift graph. Between the remaining
vertices of two old batches we keep a complete monochromatic bipartite graph
if their roles are adjacent, and no edges otherwise. Thus we can test subsets
of all remaining batches at once without creating a four-clique. The response
at each old batch is a *palette*: all colors seen from its tested vertices to
the new batch, after making the new batch homogeneous over the test set.

Two points of the argument are important:
* A role is chosen from the palette data, **before** selecting one color to
  keep on each link. Binary masks defined on all histories allow us to select
  a protected point in each batch and then a branch where these points survive
  every restriction, including at limit levels (`palette_branch`).
* A trial block is large enough to realize all roles with the same response
  to the earlier blocks. A pair partition theorem yields three blocks with
  the same vector of palettes. The shift graph cannot be properly colored by
  palettes, so an old marked edge has its color available at both ends in the
  third block (`policy_wins`). The complete monochromatic link ensures that
  the two witnesses for availability really close a triangle (`actual_close`).

## Palette-before-ink fusion

A node is a history of retained scalar rows.
After a whole edge coloring has been fixed, the links at a node are functions of
that node: the rule may read its available palettes, but NOT the scalar row to be
kept on this very presentation. No disjointness hypothesis on the links.
The point version records exactly the set of colors seen on live test points. -/
namespace PaletteRanks595
abbrev Row (I C : Type*) := I → C
abbrev Node (I C : Type*) [LT I] := Σ i : I, (j : I) → j < i → Row I C
variable {I C X : Type*} [LinearOrder I]

def pref (t : Node I C) (i : I) (h : i < t.1) : Node I C :=
  ⟨i,fun j hj => t.2 j (hj.trans h)⟩
def here (b : I → Row I C) (i : I) : Node I C := ⟨i,fun j _ => b j⟩

section Fusion
variable (link : Node I C → I → Prop) (born : Node I C → Set X)
  (mask : Node I C → X → Node I C → Bool) (star : Node I C → I → X → C)

open Classical in
noncomputable def Keep (t : Node I C) (f : Row I C) (i : I) (hi : i < t.1) (r : X) : Prop :=
  if link t i then mask (pref t i hi) r t = true ∧ star t i r = f i
    else mask (pref t i hi) r t = false

def Live (t : Node I C) (i : I) (hi : i < t.1) (r : X) : Prop :=
  r ∈ born (pref t i hi) ∧ ∀ j (hij : i < j) (hj : j < t.1),
    Keep link mask star (pref t j hj) (t.2 j hj) i hij r

def Pal (t : Node I C) (i : I) : Set C := {n | ∀ hi : i < t.1, ∃ r : X,
  Live link born mask star t i hi r ∧ mask (pref t i hi) r t = true ∧ star t i r = n}

/-- All scalar inks on the extracted play are actually available; even checked but
unretained coordinates have witnessed values. The protected points stay at limits. -/
theorem palette_branch [Nonempty C] (wf : WellFounded ((· < ·) : I → I → Prop))
    (full : ∀ t : Node I C, ∀ d : Node I C → Bool, ∃ r ∈ born t, mask t r = d) :
    ∃ (p : Node I C → X) (b : I → Row I C), (∀ t, p t ∈ born t) ∧ ∀ j : I,
      (∀ i, b j i ∈ Pal link born mask star (here b j) i) ∧ ∀ i (hi : i < j),
        Live link born mask star (here b j) i hi (p (here b i)) ∧
        Keep link mask star (here b j) (b j) i hi (p (here b i)) := by
  classical
  let A := Pal link born mask star
  let d (v u : Node I C) := decide (link u v.1 ∨ ¬(A u v.1).Nonempty)
  choose p hp hm using fun v => full v (d v)
  have bit (v u : Node I C) : mask v (p v) u = d v u := congrFun (hm v) u
  let ready (t : Node I C) := ∀ i (hi : i < t.1),
    Live link born mask star t i hi (p (pref t i hi))
  let works (t : Node I C) (f : Row I C) := (∀ i, f i ∈ A t i) ∧ ∀ i (hi : i < t.1),
    Keep link mask star t f i hi (p (pref t i hi))
  have one (t : Node I C) (hr : ready t) : ∃ f, works t f := by
    have ha (i : I) : (A t i).Nonempty := by
      by_contra bad
      by_cases hi : i < t.1
      · apply bad
        let v := pref t i hi
        exact ⟨star t i (p v), fun _ => ⟨p v, hr i hi, by simpa [v,d,pref,bad] using bit v t, rfl⟩⟩
      · exact bad ⟨Classical.choice (inferInstance : Nonempty C),fun h => (hi h).elim⟩
    let f (i : I) := if h : i < t.1 ∧ link t i then star t i (p (pref t i h.1)) else (ha i).choose
    refine ⟨f, ?_, ?_⟩
    · intro i
      by_cases h : i < t.1 ∧ link t i
      · let v := pref t i h.1
        intro _
        exact ⟨p v, hr i h.1, by simpa [v,d,pref,h.2] using bit v t, by simp [f,h,v]⟩
      · simpa [f,h] using (ha i).choose_spec
    · intro i hi
      let v := pref t i hi
      by_cases h : link t i
      · simp only [Keep,if_pos h]
        exact ⟨by simpa [v,d,pref,h] using bit v t, by simp [f,hi,h]⟩
      · simp only [Keep,if_neg h]
        simpa [v,d,pref,h,ha i] using bit v t
  let next (t : Node I C) := if h : ready t then (one t h).choose else fun _ => Classical.choice (inferInstance : Nonempty C)
  let F (i : I) (rec : (j : I) → j < i → Row I C) := next ⟨i, rec⟩
  let b := wf.fix F
  have fixeq (j : I) : b j = next (here b j) := wf.fix_eq F j
  have all (j : I) : works (here b j) (b j) := by
    induction j using wf.induction with
    | h j ih =>
      have hr : ready (here b j) := fun i hi => ⟨hp (here b i), fun k hik hkj => (ih k hkj).2 i hik⟩
      rw [fixeq j]; simpa [next,hr] using (one (here b j) hr).choose_spec
  exact ⟨p,b,hp,fun j => ⟨(all j).1,fun i hi => ⟨⟨hp (here b i),fun k hik _ => (all k).2 i hik⟩,(all j).2 i hi⟩⟩⟩

variable (edge : X → X → Option C)
/-- An independently homogeneous new batch over exactly the live tested vertices.
No premise about the existence of a surviving branch. -/
def Tests : Prop := ∀ t : Node I C, ∀ i (hi : i < t.1) (r : X),
  Live link born mask star t i hi r → ∀ z ∈ born t,
    edge r z = if mask (pref t i hi) r t = true then some (star t i r) else none

open Classical in
theorem old_edge (ht : Tests link born mask star edge) (t : Node I C)
    {i j : I} (ij : i < j) (jt : j < t.1) {r s : X}
    (hr : Live link born mask star t i (ij.trans jt) r) (hs : Live link born mask star t j jt s) :
    edge r s = if link (pref t j jt) i then some (t.2 j jt i) else none := by
  have hr' : Live link born mask star (pref t j jt) i ij r := ⟨hr.1, fun k ik kj => hr.2 k ik (kj.trans jt)⟩
  have h := ht (pref t j jt) i ij r hr' s hs.1
  have hk := hr.2 j ij jt
  by_cases he : link (pref t j jt) i
  · simp only [Keep,if_pos he] at hk
    simpa only [hk.1,hk.2,if_true,if_pos he] using h
  · simp only [Keep,if_neg he] at hk
    simpa only [hk,Bool.false_eq_true,if_false,if_neg he] using h

theorem actual_close (ht : Tests link born mask star edge) (b : I → Row I C)
    {i j k : I} (ij : i < j) (jk : j < k) (mark : link (here b j) i)
    (nz : (born (here b k)).Nonempty)
    (ha : b j i ∈ Pal link born mask star (here b k) i)
    (hb : b j i ∈ Pal link born mask star (here b k) j) :
    ∃ x y z, edge x y = some (b j i) ∧ edge x z = some (b j i) ∧ edge y z = some (b j i) := by
  classical
  obtain ⟨x,hx,mx,cx⟩ := ha (ij.trans jk)
  obtain ⟨y,hy,my,cy⟩ := hb jk
  obtain ⟨z,hz⟩ := nz
  have hxy := old_edge link born mask star edge ht (here b k) ij jk hx hy
  change edge x y = if link (here b j) i then some (b j i) else none at hxy
  have hxz := ht (here b k) i (ij.trans jk) x hx z hz
  have hyz := ht (here b k) j jk y hy z hz
  exact ⟨x,y,z, by simpa only [if_pos mark] using hxy, by simpa only [mx,cx,if_true] using hxz,
    by simpa only [my,cy,if_true] using hyz⟩

/-- The only needed abstract game win: the **old** scalar belongs to both test
palettes. There is no requirement on the scalar actually kept at the last stage. -/
theorem from_palettes [Nonempty C] (wf : WellFounded ((· < ·) : I → I → Prop))
    (full : ∀ t : Node I C, ∀ d : Node I C → Bool, ∃ r ∈ born t, mask t r = d)
    (ht : Tests link born mask star edge)
    (win : ∀ b : I → Row I C, (∀ j i, b j i ∈ Pal link born mask star (here b j) i) →
      ∃ i j k : I, i < j ∧ j < k ∧ link (here b j) i ∧
        b j i ∈ Pal link born mask star (here b k) i ∧ b j i ∈ Pal link born mask star (here b k) j) :
    ∃ x y z n, edge x y = some n ∧ edge x z = some n ∧ edge y z = some n := by
  obtain ⟨p,b,hp,hb⟩ := palette_branch link born mask star wf full
  obtain ⟨i,j,k,ij,jk,hm,ha,hc⟩ := win b (fun j => (hb j).1)
  obtain ⟨x,y,z,h⟩ := actual_close link born mask star edge ht b ij jk hm ⟨_,hp _⟩ ha hc
  exact ⟨x,y,z,_,h⟩
end Fusion

/-- Check the two-stage Ramsey argument after the per-block repetitions. -/
theorem stabilized_blocks {D A : Type*} [LinearOrder D] [Nonempty A]
    (J : A → A → Prop) (obstr : ∀ p : A → Set C, ∃ a b, J a b ∧ p a = p b)
    (P : D → D → A → Set C) (er : ∃ i j k, i < j ∧ j < k ∧ P i j = P i k ∧ P i j = P j k)
    (v : D → A → I) (time : ∀ i j, i < j → ∀ a b, v i a < v j b)
    (mark : I → I → Prop) (edge_role : ∀ i j, i < j → ∀ a b, J a b → mark (v j b) (v i a))
    (pal : I → I → Set C) (ink : I → I → C) (real : ∀ x y, x < y → ink y x ∈ pal y x)
    (common : ∀ i j, i < j → ∀ a b, pal (v j b) (v i a) = P i j a) :
    ∃ x y z, x < y ∧ y < z ∧ mark y x ∧ ink y x ∈ pal z x ∧ ink y x ∈ pal z y := by
  obtain ⟨i,j,k,ij,jk,ik,jk'⟩ := er
  obtain ⟨a,b,had,hab⟩ := obstr (P i j)
  let d := Classical.choice (inferInstance : Nonempty A)
  have hxy := time i j ij a b
  have n := real _ _ hxy
  rw [common i j ij a b] at n
  refine ⟨_,_,_,hxy,time j k jk b d,edge_role i j ij a b had, ?_, ?_⟩
  · rwa [common i k (ij.trans jk) a d, ←ik]
  · rwa [common j k jk b d, ←jk', ←hab]

end PaletteRanks595

/-! ## The uncolored term graph

An explicit **uncolored** term host. No graph or edge coloring is an input to
the definition. Restrict the raw direct-child graph to roots whose raw earlier
children are triangle-free. No recursive validity predicate is necessary. -/
namespace PaletteRanks595.TermHost
inductive Tree (I B M : Type*) where
  | leaf (level : I) (tag : M)
  | node (level : I) (tag : M) (children : B → Tree I B M)
variable {I B M : Type*} [LinearOrder I]
abbrev W := Tree I B M

def level : W (I:=I) (B:=B) (M:=M) → I
  | .leaf i _ | .node i _ _ => i

def tag : W (I:=I) (B:=B) (M:=M) → M
  | .leaf _ m | .node _ m _ => m

def child (x : W (I:=I) (B:=B) (M:=M)) : W (I:=I) (B:=B) (M:=M) → Prop
  | .leaf _ _ => False
  | .node _ _ f => ∃ b, x = f b

def Up (x y : W (I:=I) (B:=B) (M:=M)) : Prop := level x < level y ∧ child x y

def raw (x y : W (I:=I) (B:=B) (M:=M)) : Prop := Up x y ∨ Up y x

def legal (z : W (I:=I) (B:=B) (M:=M)) : Prop :=
  ∀ x y w, Up x z → Up y z → Up w z → raw x y → raw x w → raw y w → False

abbrev V := {z : W (I:=I) (B:=B) (M:=M) // legal z}

def graph : SimpleGraph (V (I:=I) (B:=B) (M:=M)) where
  Adj x y := raw x.1 y.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _x h => h.elim (fun u => (lt_irrefl _ u.1)) (fun u => (lt_irrefl _ u.1))⟩

theorem k4free : (graph (I:=I) (B:=B) (M:=M)).CliqueFree 4 := by
  classical
  intro s h
  let lv (a : V (I:=I) (B:=B) (M:=M)) := level a.1
  have card := h.card_eq
  obtain ⟨z,hz,top⟩ := s.exists_max_image lv (Finset.card_pos.mp (by omega))
  have ce : (s.erase z).card = 3 := by rw [Finset.card_erase_of_mem hz, card]
  obtain ⟨x,y,w,xy,xw,yw,e⟩ := Finset.card_eq_three.mp ce
  have mem (a : V (I:=I) (B:=B) (M:=M)) (ha : a ∈ ({x,y,w} : Finset _)) : a ≠ z ∧ a ∈ s :=
    Finset.mem_erase.mp (e ▸ ha : a ∈ s.erase z)
  have mx := mem x (by simp); have my := mem y (by simp); have mw := mem w (by simp)
  have up (a : V (I:=I) (B:=B) (M:=M)) (m : a ≠ z ∧ a ∈ s) : Up a.1 z.1 := by
    obtain h'|h' := (h.isClique m.2 hz m.1 : raw a.1 z.1)
    · exact h'
    · exact ((not_lt_of_ge (top a m.2)) h'.1).elim
  exact z.2 x.1 y.1 w.1 (up x mx) (up y my) (up w mw)
    (h.isClique mx.2 my.2 xy) (h.isClique mx.2 mw.2 xw) (h.isClique my.2 mw.2 yw)

/-- Exact, equally leveled, independently tagged extension over an arbitrary
nonempty set presented as the image of a B-enumeration (repeats allowed).
This is a property of ONE fixed graph, even when the image is chosen later. -/
theorem batch (i : I) (f : B → V (I:=I) (B:=B) (M:=M))
  (below : ∀ b, level (f b).1 < i)
  (tf : ∀ a b c, (graph (I:=I) (B:=B) (M:=M)).Adj (f a) (f b) →
    graph.Adj (f a) (f c) → graph.Adj (f b) (f c) → False) :
  ∃ v : M → V (I:=I) (B:=B) (M:=M), Function.Injective v ∧
    (∀ m, level (v m).1 = i) ∧ ∀ x, level x.1 < i → ∀ m,
      graph.Adj x (v m) ↔ ∃ b, x = f b := by
  let root (m : M) := Tree.node i m (fun b => (f b).1)
  have ok (m : M) : legal (root m) := by
    rintro x y w ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ ⟨_,c,rfl⟩
    exact tf a b c
  let v (m : M) : V := ⟨root m,ok m⟩
  refine ⟨v,fun _ _ h => congrArg (fun z : V => tag z.1) h,fun _ => rfl, ?_⟩
  intro x hx m
  constructor
  · rintro (u|u)
    · obtain ⟨b,h⟩ := u.2
      exact ⟨b, Subtype.ext h⟩
    · exact (lt_asymm hx u.1).elim
  · rintro ⟨b,rfl⟩
    exact Or.inl ⟨below b, b, rfl⟩

theorem empty_batch (i : I) : ∃ v : M → V (I:=I) (B:=B) (M:=M), Function.Injective v ∧
    (∀ m, level (v m).1 = i) ∧ ∀ x, level x.1 < i → ∀ m, ¬graph.Adj x (v m) := by
  let v (m : M) : V (I:=I) (B:=B) (M:=M) := ⟨Tree.leaf i m,fun _ _ _ h => h.2.elim⟩
  refine ⟨v,fun _ _ h => congrArg (fun z : V => tag z.1) h,fun _ => rfl, ?_⟩
  rintro x hx m (u|u)
  · exact u.2
  · exact lt_asymm hx u.1
end PaletteRanks595.TermHost

/-! ## The system on all histories

A construction of the whole history diagram from the local supply of
homogeneous tagged stars over bounded **triangle-free** sets.  In particular
`assembled_arrow` does not assume given any consistent colored history data,
any terminal nonempty intersection, or any initial table for a vertex. -/
namespace PaletteRanks595.Assembly

/-- Well-founded local laws can be chosen without values at non-predecessors
once the local law ignores them. No limit continuity of a solution is assumed. -/
theorem choose_local {N D : Type*} [Nonempty D] (r : N → N → Prop) (wf : WellFounded r)
    (Law : N → (N → D) → D → Prop)
    (prior : ∀ n g h, (∀ m, r m n → g m = h m) → ∀ d, Law n g d ↔ Law n h d)
    (step : ∀ n g, (∀ m, r m n → Law m g (g m)) → ∃ d, Law n g d) :
    ∃ g, ∀ n, Law n g (g n) := by
  classical
  let d₀ := Classical.choice (inferInstance : Nonempty D)
  let localFn (n : N) (rec : ∀ m, r m n → D) (m : N) := if h : r m n then rec m h else d₀
  let select (n : N) (g : N → D) := if h : ∃ d, Law n g d then h.choose else d₀
  let F (n : N) (rec : ∀ m, r m n → D) := select n (localFn n rec)
  let g := wf.fix F
  refine ⟨g, ?_⟩
  intro n
  induction n using wf.induction with
  | h n ih =>
    let ctx := localFn n (fun m _ => g m)
    have agree (m) (h : r m n) : ctx m = g m := by simp [ctx,localFn,h]
    have avail : ∃ d, Law n ctx d := (step n g ih).imp (fun d hd => (prior n ctx g agree d).2 hd)
    have eqn : g n = select n ctx := wf.fix_eq F n
    apply (prior n ctx g agree _).1
    rw [eqn]; simpa [select,avail] using avail.choose_spec

structure Stage (I C X A : Type*) [LT I] where
  born : Set X
  mask : X → Node I C → Bool
  star : X → C
  pal : I → Set C
  role : A

variable {I C X A : Type*} [LinearOrder I]
abbrev D := Stage I C X A
abbrev Sys := Node I C → D (I:=I) (C:=C) (X:=X) (A:=A)

section Glue
variable (J : A → A → Prop)
def mark (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) (t : Node I C) (i : I) : Prop :=
  ∀ hi : i < t.1, J (g (pref t i hi)).role (g t).role
abbrev B (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) := fun t => (g t).born
abbrev M (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) := fun t => (g t).mask
abbrev E (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) := fun t (_ : I) => (g t).star
abbrev Old (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) := Live (mark J g) (B g) (M g) (E g)

def localPal (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) (t : Node I C) (e : X → C) (i : I) : Set C :=
  {n | ∀ hi : i < t.1, ∃ r, Old J g t i hi r ∧ (g (pref t i hi)).mask r t = true ∧ e r = n}

noncomputable def hist (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) (t : Node I C) (i : I) : I → Set C :=
  if hi : i < t.1 then (g (pref t i hi)).pal else fun _ => ∅

variable (lv : X → I) (edge : X → X → Option C) (small : Set X → Prop)
  (roleFn : Node I C → (I → I → Set C) → (I → Set C) → A)

structure OK (t : Node I C) (g : Sys (I:=I) (C:=C) (X:=X) (A:=A)) (d : D (I:=I) (C:=C) (X:=X) (A:=A)) : Prop where
  bounded : small d.born
  level : ∀ z ∈ d.born, lv z = t.1
  full : ∀ table : Node I C → Bool, ∃ z ∈ d.born, d.mask z = table
  tests : ∀ i (hi : i < t.1) r, Old J g t i hi r → ∀ z ∈ d.born,
    edge r z = if (g (pref t i hi)).mask r t = true then some (d.star r) else none
  palette : d.pal = localPal J g t d.star
  role_eq : d.role = roleFn t (hist g t) d.pal

theorem old_congr (t : Node I C) (g h : Sys (I:=I) (C:=C) (X:=X) (A:=A))
    (agree : ∀ u : Node I C, u.1 < t.1 → g u = h u) {i : I} (hi : i < t.1) (r : X) :
    Old J g t i hi r ↔ Old J h t i hi r := by
  classical
  have mk (j : I) (hj : j < t.1) (ij : i < j) : mark J g (pref t j hj) i = mark J h (pref t j hj) i := by
    simp only [mark, agree (pref t j hj) hj, agree (pref (pref t j hj) i ij) hi]
  have kp (j : I) (hj : j < t.1) (ij : i < j) :
      Keep (mark J g) (M g) (E g) (pref t j hj) (t.2 j hj) i ij r =
      Keep (mark J h) (M h) (E h) (pref t j hj) (t.2 j hj) i ij r := by
    simp only [Keep,mk j hj ij,M,E,agree (pref t j hj) hj,agree (pref (pref t j hj) i ij) hi]
  simp only [Old,Live,B,agree (pref t i hi) hi,kp]

theorem ok_congr (t : Node I C) (g h : Sys (I:=I) (C:=C) (X:=X) (A:=A))
    (agree : ∀ u : Node I C, u.1 < t.1 → g u = h u) (d : D (I:=I) (C:=C) (X:=X) (A:=A)) :
    OK J lv edge small roleFn t g d ↔ OK J lv edge small roleFn t h d := by
  have same (i : I) (hi : i < t.1) : g (pref t i hi) = h (pref t i hi) := agree _ hi
  have pp : localPal J g t d.star = localPal J h t d.star := by
    funext i; ext c
    simp only [localPal,Set.mem_ofPred_eq,old_congr J t g h agree,same]
  have hh : hist g t = hist h t := by
    funext i; by_cases hi : i < t.1 <;> simp [hist,hi,same]
  constructor
  · intro o
    refine ⟨o.bounded,o.level,o.full,?_,o.palette.trans pp,o.role_eq.trans (by rw [hh])⟩
    intro i hi r hr z hz
    simpa only [agree (pref t i hi) hi] using o.tests i hi r ((old_congr J t g h agree hi r).2 hr) z hz
  · intro o
    refine ⟨o.bounded,o.level,o.full,?_,o.palette.trans pp.symm,o.role_eq.trans (by rw [hh])⟩
    intro i hi r hr z hz
    simpa only [agree (pref t i hi) hi] using o.tests i hi r ((old_congr J t g h agree hi r).1 hr) z hz

open Classical in
/-- The homogeneous batch property at one exact lower test. The cover hypothesis
makes the needed `≤K` support bound explicit. In the term host the raw batch has
M tags; homogenize on S and then assign masks on the homogeneous subbatch. -/
def Supply : Prop := ∀ (y : I) (S : Set X),
  (∀ x ∈ S, lv x < y) →
  (∃ R : I → Set X, (∀ i, i < y → small (R i)) ∧ ∀ x ∈ S, ∃ i, i < y ∧ x ∈ R i) →
  (∀ x ∈ S, ∀ z ∈ S, ∀ w ∈ S, edge x z ≠ none → edge x w ≠ none → edge z w ≠ none → False) →
  ∃ (Y : Set X) (m : X → Node I C → Bool) (e : X → C), small Y ∧ (∀ z ∈ Y, lv z = y) ∧
    (∀ table : Node I C → Bool, ∃ z ∈ Y, m z = table) ∧ ∀ r, lv r < y → ∀ z ∈ Y,
      edge r z = if r ∈ S then some (e r) else none

variable [Nonempty C] [Nonempty A]
theorem make_system (wf : WellFounded ((· < ·) : I → I → Prop))
    (symJ : ∀ a b, J a b → J b a) (tfJ : ∀ a b c, J a b → J a c → J b c → False)
    (sym : ∀ r z, edge r z = edge z r) (indep : ∀ r z, lv r = lv z → edge r z = none)
    (supply : Supply lv edge small) : ∃ g : Sys (I:=I) (C:=C) (X:=X) (A:=A),
      ∀ t, OK J lv edge small roleFn t g (g t) := by
  classical
  let : Nonempty (D (I:=I) (C:=C) (X:=X) (A:=A)) := ⟨⟨∅,fun _ _ => false,fun _ => Classical.choice inferInstance,
    fun _ => ∅,Classical.choice inferInstance⟩⟩
  apply choose_local (fun u t : Node I C => u.1 < t.1) (InvImage.wf Sigma.fst wf) _ (ok_congr J lv edge small roleFn)
  intro t g past
  let S : Set X := {r | ∃ (i : I) (hi : i < t.1), Old J g t i hi r ∧ (g (pref t i hi)).mask r t = true}
  have levelOf {i : I} (hi : i < t.1) {r : X} (hr : Old J g t i hi r) : lv r = i :=
    (past (pref t i hi) hi).level r hr.1
  have low : ∀ r ∈ S, lv r < t.1 := by
    rintro r ⟨i,hi,h,_⟩; exact (levelOf hi h).trans_lt hi
  let R (i : I) := if hi : i < t.1 then (g (pref t i hi)).born else ∅
  have cov : (∀ i, i < t.1 → small (R i)) ∧ ∀ r ∈ S, ∃ i, i < t.1 ∧ r ∈ R i := by
    constructor
    · intro i hi; simpa [R,hi] using (past (pref t i hi) hi).bounded
    · rintro r ⟨i,hi,h,_⟩; exact ⟨i,hi,by simpa [R,hi] using h.1⟩
  have up {i j : I} (ij : i < j) (jt : j < t.1) {r z : X}
      (hr : Old J g t i (ij.trans jt) r) (hz : Old J g t j jt z) (ed : edge r z ≠ none) :
      J (g (pref t i (ij.trans jt))).role (g (pref t j jt)).role := by
    let u := pref t j jt
    have hr' : Old J g u i ij r := ⟨hr.1,fun k ik kj => hr.2 k ik (kj.trans jt)⟩
    have seen := (past u jt).tests i ij r hr' z hz.1
    have keep := hr.2 j ij jt
    by_cases hm : mark J g u i
    · exact hm ij
    · change (if mark J g u i then _ else _) at keep
      simp only [if_neg hm] at keep
      change (g (pref u i ij)).mask r u = false at keep
      exact (ed (by simpa [keep] using seen)).elim
  have pair {i j : I} (it : i < t.1) (jt : j < t.1) {r z : X}
      (hr : Old J g t i it r) (hz : Old J g t j jt z) (ed : edge r z ≠ none) :
      J (g (pref t i it)).role (g (pref t j jt)).role := by
    obtain ij|ij|ji := lt_trichotomy i j
    · exact up ij jt hr hz ed
    · exact (ed (indep _ _ ((levelOf it hr).trans (ij.trans (levelOf jt hz).symm)))).elim
    · exact symJ _ _ (up ji it hz hr ((sym z r) ▸ ed))
  have tf : ∀ x ∈ S, ∀ z ∈ S, ∀ w ∈ S, edge x z ≠ none → edge x w ≠ none → edge z w ≠ none → False := by
    rintro x ⟨i,it,hx,_⟩ z ⟨j,jt,hz,_⟩ w ⟨k,kt,hw,_⟩ e₁ e₂ e₃
    exact tfJ _ _ _ (pair it jt hx hz e₁) (pair it kt hx hw e₂) (pair jt kt hz hw e₃)
  obtain ⟨Y,m,e,sm,le,full,h⟩ := supply t.1 S low ⟨R,cov⟩ tf
  let p := localPal J g t e
  refine ⟨⟨Y,m,e,p,roleFn t (hist g t) p⟩,sm,le,full,?_,rfl,rfl⟩
  intro i hi r hr z hz
  have membership : r ∈ S ↔ (g (pref t i hi)).mask r t = true := by
    constructor
    · rintro ⟨j,hj,hrj,mb⟩
      have eq := (levelOf hi hr).symm.trans (levelOf hj hrj)
      subst j; exact mb
    · exact fun mb => ⟨i,hi,hr,mb⟩
  simpa only [membership] using h r ((levelOf hi hr).trans_lt hi) z hz

/-- The abstract ordinary-host implication. Only homogeneous star supply and a
winning palette policy are inputs, NOT masks or a run of the policy. -/
theorem assembled_arrow (wf : WellFounded ((· < ·) : I → I → Prop))
    (symJ : ∀ a b, J a b → J b a) (tfJ : ∀ a b c, J a b → J a c → J b c → False)
    (sym : ∀ r z, edge r z = edge z r) (indep : ∀ r z, lv r = lv z → edge r z = none)
    (supply : Supply lv edge small)
    (win : ∀ (b : I → Row I C) (P : I → I → Set C) (role : I → A),
      (∀ j, role j = roleFn (here b j) (fun i => if i < j then P i else fun _ => ∅) (P j)) →
      (∀ j i, b j i ∈ P j i) → ∃ i j k : I, i < j ∧ j < k ∧ J (role i) (role j) ∧
        b j i ∈ P k i ∧ b j i ∈ P k j) :
    ∃ x y z n, edge x y = some n ∧ edge x z = some n ∧ edge y z = some n := by
  obtain ⟨g,hg⟩ := make_system J lv edge small roleFn wf symJ tfJ sym indep supply
  apply from_palettes (mark J g) (B g) (M g) (E g) edge wf (fun t => (hg t).full) (fun t => (hg t).tests)
  intro b ha
  let P (j : I) := (g (here b j)).pal
  let role (j : I) := (g (here b j)).role
  have eqn (j : I) : role j = roleFn (here b j) (fun i => if i < j then P i else fun _ => ∅) (P j) := by
    rw [show role j = _ from (hg (here b j)).role_eq]
    congr 1
  have pal (j i : I) : P j i = Pal (mark J g) (B g) (M g) (E g) (here b j) i :=
    congrFun (hg (here b j)).palette i
  obtain ⟨i,j,k,ij,jk,m,h₁,h₂⟩ := win b P role eqn (fun j i => pal j i ▸ ha j i)
  exact ⟨i,j,k,ij,jk,fun _ => m, pal k i ▸ h₁,pal k j ▸ h₂⟩
end Glue
end PaletteRanks595.Assembly

/-! ## Realizing the tests in the graph

Concrete transfer of an arbitrary set-sized winning list-row policy to an
honest graph arrow. The tag set is a powerset, so its homogeneous subbatch is
derived directly from Cantor, not postulated as a diagram or compactness axiom. -/
namespace PaletteRanks595.Transfer
open Function

theorem big_fiber {P T : Type*} [Nonempty T] (c : Set (P × T) → P) :
    ∃ p, ∃ f : T ↪ Set (P × T), ∀ t, c (f t) = p := by
  classical
  by_contra hn
  let F (p : P) := {x : Set (P × T) // c x = p}
  have small (p : P) : Nonempty (F p ↪ T) := by
    apply (Embedding.total (F p) T).resolve_right
    rintro ⟨j⟩
    exact hn ⟨p,j.trans (Embedding.subtype _),fun t => (j t).2⟩
  let j (p : P) := (small p).some
  let get (p : P) (x : Set (P × T)) : T := if h : c x = p then j p ⟨x,h⟩ else Classical.choice inferInstance
  let code (x : Set (P × T)) := (c x, get (c x) x)
  apply cantor_injective code
  intro x y eq
  have e₁ : c x = c y := congrArg Prod.fst eq
  have e₂ : get (c x) x = get (c y) y := congrArg Prod.snd eq
  rw [e₁] at e₂
  simp only [get,dif_pos e₁,dif_pos rfl] at e₂
  exact congrArg Subtype.val ((j (c y)).injective e₂)

variable {I C A : Type*} [LinearOrder I]
abbrev Table (I C : Type*) [LT I] := Node I C → Bool
abbrev Q (I C : Type*) [LT I] := I × Table I C
abbrev Tag (I C : Type*) [LT I] := Set ((Q I C → C) × Table I C)
abbrev X (I C : Type*) [LinearOrder I] := TermHost.V (I:=I) (B:=Q I C) (M:=Tag I C)
abbrev lvl (x : X I C) := TermHost.level x.1
abbrev gr (I C : Type*) [LinearOrder I] := TermHost.graph (I:=I) (B:=Q I C) (M:=Tag I C)
def small (S : Set (X I C)) := ∃ f : Table I C → X I C, S ⊆ Set.range f

variable [Nonempty C]

theorem term_supply (edge : X I C → X I C → Option C)
    (spec : ∀ r z, edge r z ≠ none ↔ (gr I C).Adj r z) : Assembly.Supply lvl edge small := by
  classical
  intro y S low cov tf
  let t₀ : Table I C := fun _ => false
  let c₀ := Classical.choice (inferInstance : Nonempty C)
  have x₀ : X I C := ⟨TermHost.Tree.leaf y (∅ : Tag I C),fun _ _ _ h => h.2.elim⟩
  obtain ⟨R,hR,cover⟩ := cov
  let g (q : Q I C) := if h : q.1 < y then (hR q.1 h).choose q.2 else x₀
  have co (r : X I C) (hr : r ∈ S) : ∃ q, g q = r := by
    obtain ⟨i,hi,hri⟩ := cover r hr
    obtain ⟨d,hd⟩ := (hR i hi).choose_spec hri
    exact ⟨(i,d),by simpa [g,hi] using hd⟩
  have batch : ∃ v : Tag I C → X I C, Injective v ∧ (∀ m, lvl (v m) = y) ∧
      ∀ x, lvl x < y → ∀ m, (gr I C).Adj x (v m) ↔ x ∈ S := by
    by_cases any : S.Nonempty
    · let s₀ := any.choose
      have h₀ : s₀ ∈ S := any.choose_spec
      let f (q : Q I C) := if g q ∈ S then g q else s₀
      have fin (q : Q I C) : f q ∈ S := by by_cases h : g q ∈ S <;> simp [f,h,h₀]
      obtain ⟨v,iv,vl,vh⟩ := TermHost.batch y f (fun q => low _ (fin q))
        (fun a b c h₁ h₂ h₃ => tf _ (fin a) _ (fin b) _ (fin c) ((spec _ _).2 h₁) ((spec _ _).2 h₂) ((spec _ _).2 h₃))
      refine ⟨v,iv,vl,fun x hx m => (vh x hx m).trans ?_⟩
      constructor
      · rintro ⟨q,rfl⟩; exact fin q
      · intro h; obtain ⟨q,eq⟩ := co x h; exact ⟨q,by simp [f,eq,h]⟩
    · obtain ⟨v,iv,vl,vh⟩ := TermHost.empty_batch (B:=Q I C) (M:=Tag I C) y
      exact ⟨v,iv,vl,fun x hx m => iff_of_false (vh x hx m) (fun h => any ⟨x,h⟩)⟩
  obtain ⟨v,iv,vl,vh⟩ := batch
  let p (m : Tag I C) (q : Q I C) := (edge (g q) (v m)).getD c₀
  obtain ⟨h,f,common⟩ := big_fiber p
  let w (d : Table I C) := v (f d)
  have iw : Injective w := iv.comp f.injective
  let e (r : X I C) := (edge r (w t₀)).getD c₀
  refine ⟨Set.range w, invFun w, e, ⟨w, fun _ hs => hs⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨d,rfl⟩; exact vl _
  · intro d; exact ⟨w d,⟨d,rfl⟩,leftInverse_invFun iw d⟩
  · rintro r hr _ ⟨d,rfl⟩
    by_cases hs : r ∈ S
    · simp only [if_pos hs]
      obtain ⟨q,eq⟩ := co r hs
      have hp := congrFun ((common d).trans (common t₀).symm) q
      change (edge (g q) (w d)).getD c₀ = (edge (g q) (w t₀)).getD c₀ at hp
      rw [eq] at hp
      have ne : edge r (w d) ≠ none := (spec _ _).2 ((vh r hr _).2 hs)
      change edge r (w d) = some ((edge r (w t₀)).getD c₀)
      rw [←hp]; cases q' : edge r (w d) <;> simp_all
    · have no : edge r (w d) = none := by_contra fun hn => hs ((vh r hr _).1 ((spec _ _).1 hn))
      simpa only [if_neg hs] using no

/-- The witness graph depends only on the well-order of trials and color sort.
The winning policy hypothesis is on *abstract* play alone. The term graph is
fixed independently of the input coloring and independent even of J. -/
theorem term_arrow [Nonempty A] (J : A → A → Prop)
    (roleFn : Node I C → (I → I → Set C) → (I → Set C) → A)
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (symJ : ∀ a b, J a b → J b a) (tfJ : ∀ a b c, J a b → J a c → J b c → False)
    (win : ∀ (b : I → Row I C) (P : I → I → Set C) (role : I → A),
      (∀ j, role j = roleFn (here b j) (fun i => if i < j then P i else fun _ => ∅) (P j)) →
      (∀ j i, b j i ∈ P j i) → ∃ i j k : I, i < j ∧ j < k ∧ J (role i) (role j) ∧
        b j i ∈ P k i ∧ b j i ∈ P k j) :
    (gr I C).CliqueFree 4 ∧ ∀ edge : X I C → X I C → Option C,
      (∀ r z, edge r z = edge z r) → (∀ r z, edge r z ≠ none ↔ (gr I C).Adj r z) →
      ∃ x y z n, edge x y = some n ∧ edge x z = some n ∧ edge y z = some n := by
  refine ⟨TermHost.k4free,?_⟩
  intro edge sym spec
  apply Assembly.assembled_arrow J lvl edge small roleFn wf symJ tfJ sym _ (term_supply edge spec) win
  intro r z eq
  by_contra hn
  obtain u|u := ((spec r z).1 hn : TermHost.raw r.1 z.1)
  · exact eq.not_lt u.1
  · exact eq.symm.not_lt u.1
end PaletteRanks595.Transfer

/-! ## A pair partition theorem

A typed, triangle-only pair Erdős–Rado bound. On a well-order, scan the
predecessors of x keeping compatible probes of x. If there is no monochromatic
triple their colors never repeat. The ordered set of colors so emitted decodes
x: it is the first compatible probe for which the code has no next entry. -/
namespace PaletteRanks595.Partition
open Function
abbrev Code (M : Type*) := Set M × Set (M × M)
variable {D M : Type*} [LinearOrder D] (wf : WellFounded ((· < ·) : D → D → Prop)) (c : D → D → M)

open Classical in
noncomputable def scan (x v : D) : Option M := wf.fix (fun v rec =>
  if v < x ∧ (∀ w (h : w < v) a, rec w h = some a → c w v = a) then some (c v x) else none) v

open Classical in
theorem scan_eq (x v : D) : scan wf c x v =
    if v < x ∧ (∀ w, w < v → ∀ a, scan wf c x w = some a → c w v = a) then some (c v x) else none :=
  wf.fix_eq _ _

theorem emit {x v : D} {a : M} (h : scan wf c x v = some a) : v < x ∧ c v x = a ∧
    ∀ w, w < v → ∀ b, scan wf c x w = some b → c w v = b := by
  rw [scan_eq] at h
  split at h
  next cond => exact ⟨cond.1,Option.some.inj h,cond.2⟩
  next => contradiction

def CodeOf (s : D → Option M) : Code M :=
  ( {a | ∃ v, s v = some a}, {p | ∃ u v, u < v ∧ s u = some p.1 ∧ s v = some p.2} )

theorem next_same (s t : D → Option M) (code : CodeOf s = CodeOf t)
    (sinj : ∀ u v a, s u = some a → s v = some a → u = v)
    (tinj : ∀ u v a, t u = some a → t v = some a → u = v)
    {v : D} (same : ∀ w, w < v → s w = t w) {a b : M} (sa : s v = some a) (tb : t v = some b) : a = b := by
  classical
  by_contra neq
  have cb : b ∈ (CodeOf s).1 := code ▸ (show b ∈ (CodeOf t).1 from ⟨v,tb⟩)
  have ca : a ∈ (CodeOf t).1 := code ▸ (show a ∈ (CodeOf s).1 from ⟨v,sa⟩)
  obtain ⟨u,sb⟩ := cb; obtain ⟨w,ta⟩ := ca
  have vu : v < u := by
    obtain h|h|h := lt_trichotomy u v
    · exact (h.ne (tinj u v b ((same u h) ▸ sb) tb)).elim
    · subst u; exact (neq (Option.some.inj (sa.symm.trans sb))).elim
    · exact h
  have vw : v < w := by
    obtain h|h|h := lt_trichotomy w v
    · exact (h.ne (sinj w v a ((same w h) ▸ ta) sa)).elim
    · subst w; exact (neq (Option.some.inj (ta.symm.trans tb))).elim
    · exact h
  have rev : (b,a) ∈ (CodeOf s).2 := code ▸ (show (b,a) ∈ (CodeOf t).2 from ⟨v,w,vw,tb,ta⟩)
  obtain ⟨i,j,ij,bi,aj⟩ := rev
  have iu := sinj i u b bi sb; have jv := sinj j v a aj sa
  exact (not_lt_of_gt vu) (iu ▸ jv ▸ ij)

theorem code_inj (no : ∀ i j k, i < j → j < k → c i j = c i k → c i j ≠ c j k) :
    Injective (fun x => CodeOf (scan wf c x)) := by
  have unique (x u v : D) (a : M) (hu : scan wf c x u = some a) (hv : scan wf c x v = some a) : u = v := by
    have eu := emit wf c hu; have ev := emit wf c hv
    obtain lt|eq|gt := lt_trichotomy u v
    · have uv := ev.2.2 u lt a hu
      exact (no u v x lt ev.1 (uv.trans eu.2.1.symm) (uv.trans ev.2.1.symm)).elim
    · exact eq
    · have vu := eu.2.2 v gt a hv
      exact (no v u x gt eu.1 (vu.trans ev.2.1.symm) (vu.trans eu.2.1.symm)).elim
  have separate (x y : D) (xy : x < y) (eq : CodeOf (scan wf c x) = CodeOf (scan wf c y)) : False := by
    have past (v : D) : v < x → scan wf c x v = scan wf c y v := by
      induction v using wf.induction with
      | h v ih =>
        intro vx
        have before (w : D) (wv : w < v) := ih w wv (wv.trans vx)
        have eqcond : (∀ w, w < v → ∀ a, scan wf c x w = some a → c w v = a) ↔
            (∀ w, w < v → ∀ a, scan wf c y w = some a → c w v = a) := by
          constructor <;> intro h w wv a ha <;> exact h w wv a (before w wv ▸ ha)
        by_cases good : ∀ w, w < v → ∀ a, scan wf c x w = some a → c w v = a
        · have sx : scan wf c x v = some (c v x) := (scan_eq wf c x v).trans (if_pos ⟨vx,good⟩)
          have sy : scan wf c y v = some (c v y) := (scan_eq wf c y v).trans (if_pos ⟨vx.trans xy,eqcond.1 good⟩)
          exact (sx.trans (congrArg some (next_same _ _ eq (unique x) (unique y) before sx sy))).trans sy.symm
        · have bad := mt eqcond.2 good
          rw [scan_eq wf c x v,scan_eq wf c y v]; simp only [good,bad,and_false,if_false]
    have good (w : D) (wx : w < x) (a : M) (h : scan wf c y w = some a) : c w x = a :=
      (emit wf c ((past w wx).trans h)).2.1
    have ey : scan wf c y x = some (c x y) := (scan_eq wf c y x).trans (if_pos ⟨xy,good⟩)
    have mem : c x y ∈ (CodeOf (scan wf c x)).1 := eq ▸ (show c x y ∈ (CodeOf (scan wf c y)).1 from ⟨x,ey⟩)
    obtain ⟨w,ew⟩ := mem
    have wx := (emit wf c ew).1
    exact wx.ne (unique y w x _ ((past w wx).symm.trans ew) ey)
  intro x y h
  obtain xy|xy|yx := lt_trichotomy x y
  · exact (separate x y xy h).elim
  · exact xy
  · exact (separate y x yx h.symm).elim

include wf in
/-- Cantor-sized index for a monochromatic triple in arbitrary M colors. -/
theorem er3 (large : Set (Code M) ↪ D) : ∃ i j k, i < j ∧ j < k ∧ c i j = c i k ∧ c i j = c j k := by
  by_contra! no
  exact cantor_injective _ ((code_inj wf c no).comp large.injective)
end PaletteRanks595.Partition

/-! ## Shift graph on a well-order -/
namespace PaletteRanks595.Play
/-- A fresh well-ordered copy, with no conflicting ambient subset order. -/
structure WO (S : Type*) where val : S
noncomputable instance {S : Type*} : LinearOrder (WO S) := IsWellOrder.linearOrder WellOrderingRel
instance {S : Type*} : WellFoundedLT (WO S) := ⟨WellOrderingRel.isWellOrder.wf⟩
abbrev EmbWO (S : Type*) : S ↪ WO S := ⟨WO.mk,fun _ _ h => congrArg WO.val h⟩

structure Arc (K : Type*) [LT K] where
  lo : K
  hi : K
  up : lo < hi
variable {K U : Type*} [LinearOrder K]
def Shift (a b : Arc K) := a.hi = b.lo ∨ b.hi = a.lo

theorem shift_sym (a b : Arc K) (h : Shift a b) : Shift b a := Or.symm h

theorem shift_tf (a b d : Arc K) (h : Shift a b) (i : Shift a d) (j : Shift b d) : False := by
  have ha := a.up; have hb := b.up; have hd := d.up
  unfold Shift at *; grind

theorem shift_obstr (large : Set (Set U) ↪ K) (p : Arc K → U) : ∃ a b, Shift a b ∧ p a = p b := by
  by_contra! no
  let ins (k : K) : Set U := {u | ∃ a : Arc K, a.hi = k ∧ p a = u}
  have sep (i j : K) (lt : i < j) (eq : ins i = ins j) : False := by
    let a : Arc K := ⟨i,j,lt⟩
    have m : p a ∈ ins j := ⟨a,rfl,rfl⟩
    rw [←eq] at m
    obtain ⟨b,hb,pe⟩ := m
    exact no b a (Or.inl hb) pe
  have inj : Function.Injective ins := by
    intro i j h; obtain ij|ij|ji := lt_trichotomy i j
    · exact (sep _ _ ij h).elim
    · exact ij
    · exact (sep _ _ ji h.symm).elim
  exact Function.cantor_injective _ (inj.comp large.injective)

/-- No size side condition on U, including singleton or finite U. -/
theorem has_arc (U : Type*) : Nonempty (Arc (WO (Set (Set U)))) := by
  classical
  let i : WO (Set (Set U)) := ⟨∅⟩
  let j : WO (Set (Set U)) := ⟨Set.univ⟩
  have ne : i ≠ j := by
    intro eq; have e := congrArg WO.val eq
    exact Set.empty_ne_univ e
  obtain ij|ji := lt_or_gt_of_ne ne
  · exact ⟨⟨i,j,ij⟩⟩
  · exact ⟨⟨j,i,ji⟩⟩
end PaletteRanks595.Play

/-! ## The role-selection rule

The list-row game. To avoid bookkeeping of a fixed small set
of prior representatives in the policy, the checked schedule uses blocks growing
in size by well-founded recursion. A frequent profile on ALL prior blocks can
be assigned every role before the block ends. No proper-class index is used. -/
namespace PaletteRanks595.Play
open Function
section Rule
variable {I C A D : Type*} [LinearOrder I] [LinearOrder D]
variable (g : I → D) (wf : WellFounded ((· < ·) : I → I → Prop)) [Nonempty A]
abbrev PRow (I C : Type*) := I → Set C
/-- Earlier-block restrictions agree; this is an equivalence relation on each group. -/
def Match (P : I → PRow I C) (u v : I) := g u = g v ∧ ∀ z, g z < g v → P u z = P v z

omit [LinearOrder I] in
theorem match_trans {P : I → PRow I C} {u v w : I} (h : Match g P u v) (k : Match g P v w) : Match g P u w :=
  ⟨h.1.trans k.1, fun z hz => (h.2 z (k.1 ▸ hz)).trans (k.2 z hz)⟩

open Classical in
noncomputable def pick (s : Set A) := if h : s.Nonempty then h.choose else Classical.choice inferInstance

def choices (P : I → PRow I C) (v : I) (rec : (w : I) → w < v → A) : Set A :=
  {a | ∀ w (lt : w < v), Match g P w v → rec w lt ≠ a}

noncomputable def greedy (P : I → PRow I C) : I → A := wf.fix (fun v rec => pick (choices g P v rec))
theorem greedy_eq (P : I → PRow I C) (v : I) : greedy (A:=A) g wf P v =
    pick (choices g P v fun w _ => greedy g wf P w) := wf.fix_eq _ v

theorem greedy_prefix (P Q : I → PRow I C) (v : I) :
    (∀ w, w ≤ v → P w = Q w) → greedy (A:=A) g wf P v = greedy g wf Q v := by
  induction v using wf.induction with
  | h v ih =>
    intro eq
    have mtch (w : I) (lt : w < v) : Match g P w v = Match g Q w v := by
      simp only [Match,eq w lt.le,eq v le_rfl]
    have prevEq (w : I) (lt : w < v) : greedy (A:=A) g wf P w = greedy g wf Q w :=
      ih w lt (fun u hu => eq u (hu.trans lt.le))
    rw [greedy_eq g wf P v,greedy_eq g wf Q v]; apply congrArg pick
    ext a
    change (∀ w (_ : w < v), Match g P w v → greedy (A:=A) g wf P w ≠ a) ↔
      ∀ w (_ : w < v), Match g Q w v → greedy (A:=A) g wf Q w ≠ a
    constructor
    · intro h w lt hm; rw [←prevEq w lt]; exact h w lt (mtch w lt ▸ hm)
    · intro h w lt hm; rw [prevEq w lt]; exact h w lt (mtch w lt ▸ hm)

noncomputable def policy (t : Node I C) (H : I → PRow I C) (p : PRow I C) : A :=
  greedy g wf (fun w => if w = t.1 then p else H w) t.1

theorem actual_role (b : I → Row I C) (P : I → PRow I C) (v : I) :
    policy (A:=A) g wf (here b v) (fun i => if i < v then P i else fun _ => ∅) (P v) = greedy g wf P v := by
  apply greedy_prefix
  intro w le
  change w ≤ v at le
  obtain lt|rfl := lt_or_eq_of_le le
  · simp [here,lt,lt.ne]
  · simp [here]

/-- Big same-profile fiber is a purely uncolored property of the schedule and
its palette alphabet. It only asks for fibers separately within each block. -/
def Fat : Prop := ∀ (P : I → PRow I C) (j : D), ∃ f : Set A ↪ I,
  (∀ s, g (f s) = j) ∧ ∀ s t z, g z < j → P (f s) z = P (f t) z

theorem block (fat : Fat (C:=C) (A:=A) g) (P : I → PRow I C) (j : D) :
    ∃ (v : A → I) (h : PRow I C), ∀ a, g (v a) = j ∧ greedy g wf P (v a) = a ∧
      ∀ z, g z < j → P (v a) z = h z := by
  classical
  obtain ⟨f,gf,rep⟩ := fat P j
  let y := f ∅
  have good (s t : Set A) : Match g P (f s) (f t) := ⟨(gf s).trans (gf t).symm,fun z h => rep s t z ((gf t) ▸ h)⟩
  have got (a : A) : ∃ v, Match g P v y ∧ greedy g wf P v = a := by
    by_contra! missing
    have fresh (s : Set A) : ∀ w, w < f s → Match g P w (f s) → greedy (A:=A) g wf P w ≠ greedy g wf P (f s) := by
      let Z := choices g P (f s) (fun w _ => greedy (A:=A) g wf P w)
      have live : Z.Nonempty := ⟨a,fun w _ m => missing w (match_trans g m (good s ∅))⟩
      have hit : pick Z ∈ Z := by simpa [pick,live] using live.choose_spec
      rw [greedy_eq g wf P (f s)]; exact hit
    apply cantor_injective (fun s => greedy (A:=A) g wf P (f s))
    intro s t eq
    obtain st|st|ts := lt_trichotomy (f s) (f t)
    · exact (fresh t _ st (good s t) eq).elim
    · exact f.injective st
    · exact (fresh s _ ts (good t s) eq.symm).elim
  choose v h using got
  exact ⟨v,P y,fun a => ⟨(h a).1.1.trans (gf ∅),(h a).2,fun z hz => (h a).1.2 z ((gf ∅) ▸ hz)⟩⟩

theorem policy_wins (fat : Fat (C:=C) (A:=A) g) (time : ∀ x y, g x < g y → x < y)
    (J : A → A → Prop) (obstr : ∀ p : A → Set C, ∃ a b, J a b ∧ p a = p b)
    (er : ∀ p : D → D → A → Set C, ∃ i j k, i < j ∧ j < k ∧ p i j = p i k ∧ p i j = p j k)
    (b : I → Row I C) (P : I → PRow I C) (role : I → A)
    (selected : ∀ j, role j = policy g wf (here b j) (fun i => if i < j then P i else fun _ => ∅) (P j))
    (real : ∀ j i, b j i ∈ P j i) : ∃ i j k, i < j ∧ j < k ∧ J (role i) (role j) ∧ b j i ∈ P k i ∧ b j i ∈ P k j := by
  classical
  choose v h hit using block g wf fat P
  let p (i j : D) (a : A) := h j (v i a)
  have lab (j : D) (a : A) : role (v j a) = a := (selected _).trans ((actual_role g wf b P _).trans (hit j a).2.1)
  exact stabilized_blocks J obstr p (er p) v (fun i j ij a b => time _ _ (by simpa only [(hit i a).1,(hit j b).1] using ij))
    (fun y x => J (role x) (role y)) (fun i j _ a b ab => by simpa only [lab] using ab)
    P b (fun x y _ => real y x) (fun i j ij a b => (hit j b).2.2 _ (by simpa only [(hit i a).1] using ij))
end Rule

section Schedule
universe u
variable (D A C : Type u) [LinearOrder D] [WellFoundedLT D]
abbrev beforeFam (j : D) (rec : (k : D) → k < j → Type u) := Σ k : {k : D // k < j}, rec k.1 k.2
noncomputable def Fam : D → Type u := wellFounded_lt.fix (fun j rec => Set ((beforeFam D j rec → Set C) × Set A))
theorem Fam_eq (j : D) : Fam D A C j = Set ((beforeFam D j (fun k _ => Fam D A C k) → Set C) × Set A) :=
  wellFounded_lt.fix_eq _ j

structure Trial where
  grp : D
  cell : Fam D A C grp
abbrev Earlier (x y : Trial D A C) := x.grp < y.grp
instance : IsWellFounded (Trial D A C) (Earlier D A C) := ⟨InvImage.wf Trial.grp wellFounded_lt⟩
noncomputable instance : LinearOrder (Trial D A C) := IsWellFounded.wellOrderExtension (Earlier D A C)
instance : WellFoundedLT (Trial D A C) := IsWellFounded.wellOrderExtension.isWellFounded_lt (Earlier D A C)
theorem before (x y : Trial D A C) (h : x.grp < y.grp) : x < y :=
  Prod.Lex.left _ _ (IsWellFounded.rank_lt_of_rel (r:=Earlier D A C) h)

theorem schedule_fat : Fat (C:=C) (A:=A) (Trial.grp (D:=D) (A:=A) (C:=C)) := by
  classical
  intro P j
  let Prior := beforeFam D j (fun k _ => Fam D A C k)
  let q (x : Prior) : Trial D A C := ⟨x.1.1,x.2⟩
  let mk (v : Fam D A C j) : Trial D A C := ⟨j,v⟩
  let e := Equiv.cast (Fam_eq D A C j).symm
  let h (n : Set ((Prior → Set C) × Set A)) (x : Prior) := P (mk (e n)) (q x)
  obtain ⟨p,f,hf⟩ := Transfer.big_fiber h
  have imk : Injective mk := by intro a b eq; cases eq; rfl
  refine ⟨⟨fun s => mk (e (f s)),imk.comp (e.injective.comp f.injective)⟩,fun _ => rfl,?_⟩
  rintro s t ⟨k,z⟩ kj
  exact congrFun ((hf s).trans (hf t).symm) (⟨⟨k,kj⟩,z⟩ : Prior)

theorem trial_nonempty [Nonempty D] : Nonempty (Trial D A C) := by
  let j : D := Classical.choice inferInstance
  exact ⟨⟨j,cast (Fam_eq D A C j).symm ∅⟩⟩
end Schedule
end PaletteRanks595.Play

/-! ## The witness and its countable-cover obstruction

Use `ULift` to obtain a witness in each vertex universe. -/
namespace PaletteRanks595
open Transfer Play
universe u
abbrev Ink := ULift.{u} ℕ

theorem host_infinite {I : Type u} [LinearOrder I] [Nonempty I] : Infinite (X I Ink.{u}) := by
  classical
  let i : I := Classical.choice inferInstance
  let t : Table I Ink.{u} := fun _ => false
  let m (n : ℕ) : Tag I Ink.{u} := {((fun _ => ULift.up n),t)}
  let v (n : ℕ) : X I Ink.{u} := ⟨TermHost.Tree.leaf i (m n),fun _ _ _ h => h.2.elim⟩
  apply Infinite.of_injective v
  intro a b eq
  have h : m a = m b := congrArg (fun z : X I Ink.{u} => TermHost.tag z.1) eq
  have prod := Set.singleton_injective h
  exact congrArg ULift.down (congrFun (congrArg Prod.fst prod) (i,t))

theorem no_cover {V : Type*} (G : SimpleGraph V) (arrow : ∀ c : V → V → Option Ink.{u},
    (∀ x y, c x y = c y x) → (∀ x y, c x y ≠ none ↔ G.Adj x y) →
    ∃ x y z n, c x y = some n ∧ c x z = some n ∧ c y z = some n) :
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  rintro ⟨H,hH,hG⟩
  let idc (S : Set ℕ) : Option Ink.{u} := if h : S.Nonempty then some ⟨Nat.find h⟩ else none
  let L (x y : V) : Set ℕ := {n | (H n).Adj x y}
  have sym (x y : V) : L x y = L y x := Set.ext fun n => (H n).adj_comm x y
  have mem {S : Set ℕ} {n : Ink.{u}} (he : idc S = some n) : n.down ∈ S := by
    by_cases h : S.Nonempty
    · have eq : ULift.up (Nat.find h) = n := Option.some.inj (by simpa only [idc,dif_pos h] using he)
      rw [←eq]; exact Nat.find_spec h
    · simp [idc,h] at he
  have spec (x y : V) : idc (L x y) ≠ none ↔ G.Adj x y := by
    rw [hG,SimpleGraph.iSup_adj]
    change idc (L x y) ≠ none ↔ (L x y).Nonempty
    by_cases h : (L x y).Nonempty <;> simp [idc,h]
  obtain ⟨x,y,z,n,a,b,c⟩ := arrow (fun x y => idc (L x y)) (fun x y => congrArg idc (sym x y)) spec
  exact hH n.down _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨mem a,mem b,mem c⟩)

/-- Erdős–Hajnal / Erdős problem 595, positive in ZFC. -/
theorem solution : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  let C := Ink.{u}
  let K := WO (Set (Set (Set C)))
  let A := Arc K
  let D := WO (Set (Partition.Code (A → Set C)))
  let I := Trial D A C
  let g : I → D := Trial.grp
  let J : A → A → Prop := Shift
  let : Nonempty A := has_arc (Set C)
  let : Nonempty D := ⟨⟨∅⟩⟩
  let : Nonempty I := trial_nonempty D A C
  have obstr (p : A → Set C) : ∃ a b, J a b ∧ p a = p b := shift_obstr (EmbWO _) p
  have er (p : D → D → A → Set C) : ∃ i j k, i < j ∧ j < k ∧ p i j = p i k ∧ p i j = p j k :=
    Partition.er3 wellFounded_lt p (EmbWO _)
  have h := term_arrow J (policy (A:=A) (C:=C) g wellFounded_lt) wellFounded_lt shift_sym shift_tf
    (policy_wins g wellFounded_lt (schedule_fat D A C) (before D A C) J obstr er)
  exact ⟨X I C,host_infinite,gr I C,h.1,no_cover _ h.2⟩
end PaletteRanks595
