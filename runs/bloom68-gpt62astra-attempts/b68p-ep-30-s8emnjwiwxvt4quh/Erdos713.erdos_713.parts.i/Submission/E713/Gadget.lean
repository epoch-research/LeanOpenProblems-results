import Submission.E713.Core

/-!
# The saturated-witness gadget, with five ports per role

The frame consists of ports and the three child pairs at each right partner. Every bottom
pin has a separate index and its own private vertices. `Gadget.copyOfPins` is the assembly
interface after placing the frame; `Gadget.copyOfRolePins` instead takes whole P and P⁺
certificates. Neither asks for any non-adjacencies in the host.
-/

open SimpleGraph Finset

namespace E713
namespace Gadget

abbrev Role := Fin 7 ⊕ Fin 9
abbrev ChildKey := Fin 9 × Fin 4 × Fin 3
abbrev BottomKey := (Fin 7 × Fin 4) ⊕ ChildKey
abbrev FrameV := (Role × Fin 5) ⊕ (ChildKey × Bool)

/-- The 19 private vertices of one bottom pin. `arm i false` is adjacent to `a`,
`arm i true` is adjacent to `c`. -/
inductive PinV where
  | a | b | c | arm (i : Fin 8) (endpt : Bool)
  deriving DecidableEq, Fintype

/-- The first member of an ordered pair is indexed by `false`. -/
def pick {α : Type*} (u x : α) : Bool → α
  | false => u
  | true => x

def port (r : Role) (p : Fin 5) : FrameV := .inl (r,p)
def portNo (j : Fin 4) := pick (0 : Fin 5) j.succ
def child (k : ChildKey) (e : Bool) : FrameV := .inr (k,e)
def parent (k : ChildKey) (e : Bool) : FrameV := port (.inr k.1) (portNo k.2.1 e)

def terminal : BottomKey → Bool → FrameV
  | .inl (l,j), e => port (.inl l) (portNo j e)
  | .inr k, e => child k e

def witness := pick PinV.a PinV.b

/-- Local incidence numbers (zero-based among the *nonpivot* ports). Values on
nonincidences do not matter. -/
def leftSlot (l : Fin 7) (r : Fin 9) : Fin 4 :=
  let cols : Vector (List (Fin 9)) 7 :=
    #v[[0,2,4],[0,3,5],[1,2,5],[1,3,4],[0,1,6,7],[2,3,6,8],[4,5,7,8]]
  Fin.ofNat 4 (cols[l].idxOf r)

def rightSlot (l : Fin 7) (r : Fin 9) : Fin 4 :=
  let rows : Vector (List (Fin 7)) 9 :=
    #v[[0,1,4],[2,3,4],[0,2,5],[1,3,5],[0,3,6],[1,2,6],[4,5],[4,6],[5,6]]
  Fin.ofNat 4 (rows[r].idxOf l)

set_option maxRecDepth 4000 in
theorem leftSlot_unique : ∀ l r r', incD l r → incD l r' →
    leftSlot l r = leftSlot l r' → r = r' := by decide

set_option maxRecDepth 4000 in
theorem rightSlot_unique : ∀ l l' r, incD l r → incD l' r →
    rightSlot l r = rightSlot l' r → l = l' := by decide

def matchLeft (l : Fin 7) (r : Fin 9) := port (.inl l) (leftSlot l r).succ
def matchRight (l : Fin 7) (r : Fin 9) := port (.inr r) (rightSlot l r).succ


/-- The two endpoint functions of the matching, restricted to actual incidences,
are injective separately. Their ranges lie in opposite colors and omit the pivots. -/
abbrev Incidence := {p : Fin 7 × Fin 9 // incD p.1 p.2 = true}

theorem matchLeft_injective : Function.Injective (fun i : Incidence => matchLeft i.1.1 i.1.2) := by
  rintro ⟨⟨l,r⟩, hi⟩ ⟨⟨l',r'⟩, hi'⟩ h
  obtain ⟨hl,hs⟩ := Prod.mk.inj (Sum.inl.inj h)
  obtain rfl := Sum.inl.inj hl
  obtain rfl := leftSlot_unique l r r' hi hi' (Fin.succ_inj.mp hs)
  rfl

theorem matchRight_injective : Function.Injective (fun i : Incidence => matchRight i.1.1 i.1.2) := by
  rintro ⟨⟨l,r⟩, hi⟩ ⟨⟨l',r'⟩, hi'⟩ h
  obtain ⟨hr,hs⟩ := Prod.mk.inj (Sum.inl.inj h)
  obtain rfl := Sum.inr.inj hr
  obtain rfl := rightSlot_unique l l' r hi hi' (Fin.succ_inj.mp hs)
  rfl

end Gadget
open Gadget

/-- Vertices of the non-Fano saturated-witness gadget. -/
abbrev HV := FrameV ⊕ (BottomKey × PinV)

namespace Gadget

abbrev frame (v : FrameV) : HV := .inl v
abbrev site (k : BottomKey) (q : PinV) : HV := .inr (k,q)

/-- Oriented requests; the graph takes their symmetric closure. -/
inductive Step : HV → HV → Prop where
  | matching (l r) (inc : incD l r) : Step (frame (matchLeft l r)) (frame (matchRight l r))
  | spoke (k : ChildKey) (e : Bool) : Step (frame (parent k e)) (frame (child k e))
  | square (k : BottomKey) (e w : Bool) : Step (frame (terminal k e)) (site k (witness w))
  | center (k : BottomKey) : Step (site k .a) (site k .c)
  | first (k : BottomKey) (i : Fin 8) : Step (site k .a) (site k (.arm i false))
  | mate (k : BottomKey) (i : Fin 8) : Step (site k (.arm i false)) (site k (.arm i true))
  | last (k : BottomKey) (i : Fin 8) : Step (site k (.arm i true)) (site k .c)

def color : HV → Fin 2
  | .inl (.inl (.inl _, _)) | .inl (.inr _) => 0
  | .inl (.inl (.inr _, _)) => 1
  | .inr (_, .a) | .inr (_, .b) | .inr (_, .arm _ true) => 1
  | .inr (_, .c) | .inr (_, .arm _ false) => 0

theorem Step.color_ne {v w : HV} (s : Step v w) : color v ≠ color w := by
  cases s with
  | square k e w => cases k <;> cases w <;> exact zero_ne_one
  | _ => first | exact zero_ne_one | exact one_ne_zero

end Gadget

/-- The graph has exactly the requested edges and their reversals. -/
def H : SimpleGraph HV where
  Adj v w := Step v w ∨ Step w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.color_ne rfl) (fun e => e.color_ne rfl)⟩

theorem H_isBipartite : H.IsBipartite :=
  ⟨⟨color, fun h => h.elim Step.color_ne (fun s => s.color_ne.symm)⟩⟩

open scoped Classical in
theorem H_card_edges : 2 ≤ H.edgeFinset.card := by
  let k : BottomKey := .inl (0,0)
  apply Finset.one_lt_card.mpr
  refine ⟨s(site k .a, site k .c), ?_, s(site k .a, site k (.arm 0 false)), ?_, ?_⟩
  · rw [mem_edgeFinset]
    exact Or.inl (Step.center k)
  · rw [mem_edgeFinset]
    exact Or.inl (Step.first k 0)
  · simp

theorem card_HV : Fintype.card HV = 2880 := by
  have hp : Fintype.card PinV = 19 := by decide
  simp [HV, FrameV, BottomKey, Role, ChildKey, hp, Fintype.card_sum, Fintype.card_prod]

namespace Gadget

variable {V : Type*} {G : SimpleGraph V}

/-- Edge checklist for a labeling; independent of its injectivity. -/
structure Requirements (G : SimpleGraph V) (f : HV → V) : Prop where
  matching : ∀ l r, incD l r → G.Adj (f (frame (matchLeft l r))) (f (frame (matchRight l r)))
  spoke : ∀ k e, G.Adj (f (frame (parent k e))) (f (frame (child k e)))
  square : ∀ k e w, G.Adj (f (frame (terminal k e))) (f (site k (witness w)))
  center : ∀ k, G.Adj (f (site k .a)) (f (site k .c))
  path : ∀ k i, G.Adj (f (site k .a)) (f (site k (.arm i false))) ∧
    G.Adj (f (site k (.arm i false))) (f (site k (.arm i true))) ∧
    G.Adj (f (site k (.arm i true))) (f (site k .c))

theorem Requirements.map_step {f : HV → V} (h : Requirements G f) {v w} (s : Step v w) :
    G.Adj (f v) (f w) := by
  cases s with
  | matching l r inc => exact h.matching l r inc
  | spoke k e => exact h.spoke k e
  | square k e w => exact h.square k e w
  | center k => exact h.center k
  | first k i => exact (h.path k i).1
  | mate k i => exact (h.path k i).2.1
  | last k i => exact (h.path k i).2.2

def copyOfRequirements (f : HV ↪ V) (h : Requirements G f) : Copy H G :=
  ⟨⟨f, fun s => s.elim h.map_step (fun s => (h.map_step s).symm)⟩, f.injective⟩

theorem requirementsOfCopy (f : Copy H G) : Requirements G f where
  matching l r inc := f.toHom.map_adj (Or.inl (.matching l r inc))
  spoke k e := f.toHom.map_adj (Or.inl (.spoke k e))
  square k e w := f.toHom.map_adj (Or.inl (.square k e w))
  center k := f.toHom.map_adj (Or.inl (.center k))
  path k i := ⟨f.toHom.map_adj (Or.inl (.first k i)), f.toHom.map_adj (Or.inl (.mate k i)),
    f.toHom.map_adj (Or.inl (.last k i))⟩

/-- A bottom pin with prescribed terminals. All private labels, including `c` and all
sixteen inner vertices, are distinct and different from both terminals. -/
structure PinAt (G : SimpleGraph V) (u x : V) where
  inside : PinV ↪ V
  terminals_ne : u ≠ x
  fresh : ∀ q, inside q ≠ u ∧ inside q ≠ x
  square : ∀ e w, G.Adj (pick u x e) (inside (witness w))
  center : G.Adj (inside .a) (inside .c)
  path : ∀ i, G.Adj (inside .a) (inside (.arm i false)) ∧
    G.Adj (inside (.arm i false)) (inside (.arm i true)) ∧ G.Adj (inside (.arm i true)) (inside .c)

def PinAt.fan {u x : V} (P : PinAt G u x) : FanAt G 8 (P.inside .a) (P.inside .c) where
  adj := P.center
  inner := ⟨fun (i,e) => P.inside (.arm i e), by
    rintro ⟨i,e⟩ ⟨j,d⟩ h
    simpa using P.inside.injective h⟩
  fresh := fun ⟨_,_⟩ => ⟨P.inside.injective.ne (by simp), P.inside.injective.ne (by simp)⟩
  path := P.path

def fanLabel {a c : V} (F : FanAt G 8 a c) (b : V) : PinV → V
  | .a => a
  | .b => b
  | .c => c
  | .arm i e => F.inner (i,e)

/-- Package a square and a blocker at its first witness. `b` need not have any edges to
the blocker. -/
def PinAt.ofFan {u x a b c : V} (F : FanAt G 8 a c) (ux : u ≠ x)
    (sq : ∀ e w, G.Adj (pick u x e) (pick a b w))
    (ba : b ≠ a) (bc : b ≠ c) (bi : ∀ z, F.inner z ≠ b)
    (fresh : ∀ q, fanLabel F b q ≠ u ∧ fanLabel F b q ≠ x) : PinAt G u x where
  inside := ⟨fanLabel F b, by
    intro p q hpq
    cases p <;> cases q <;> simp only [fanLabel] at hpq <;> first
      | rfl
      | exact (ba hpq).elim | exact (ba hpq.symm).elim
      | exact (bc hpq).elim | exact (bc hpq.symm).elim
      | exact (F.adj.ne hpq).elim | exact (F.adj.ne hpq.symm).elim
      | exact ((F.fresh _).1 hpq).elim | exact ((F.fresh _).1 hpq.symm).elim
      | exact ((F.fresh _).2 hpq).elim | exact ((F.fresh _).2 hpq.symm).elim
      | exact (bi _ hpq).elim | exact (bi _ hpq.symm).elim
      | simpa using F.inner.injective hpq⟩
  terminals_ne := ux
  fresh := fresh
  square e w := by
    cases w
    · exact sq e false
    · exact sq e true
  center := F.adj
  path := F.path

/-- Drop one whole arm without changing the center or the remaining labels. -/
def omitArm {s : ℕ} {a c : V} (F : FanAt G (s+1) a c) (i : Fin (s+1)) : FanAt G s a c where
  adj := F.adj
  inner := ((Fin.succAboveEmb i).prodMap (.refl Bool)).trans F.inner
  fresh p := F.fresh (i.succAbove p.1,p.2)
  path j := F.path (i.succAbove j)

/-- A nine-arm certificate can always spare one arm to avoid the second witness `b`.
Apply `PinAt.ofFan` to the resulting eight-arm fan. -/
theorem exists_omitArm_avoiding {a c : V} (F : FanAt G 9 a c) (b : V) :
    ∃ i, ∀ z, (omitArm F i).inner z ≠ b := by
  by_cases h : ∃ z, F.inner z = b
  · obtain ⟨⟨i,e⟩, rfl⟩ := h
    exact ⟨i, fun ⟨j,d⟩ h => i.succAbove_ne j (Prod.mk.inj (F.inner.injective h)).1⟩
  · exact ⟨0, fun z he => h ⟨(_,z.2), he⟩⟩

theorem terminal_ne (k : BottomKey) : terminal k false ≠ terminal k true := by
  rcases k with ⟨l,j⟩ | k <;> simp [terminal, port, portNo, pick, child, Ne.symm (Fin.succ_ne_zero _)]

def pinOfCopy (f : Copy H G) (k : BottomKey) :
    PinAt G (f (frame (terminal k false))) (f (frame (terminal k true))) where
  inside := ⟨fun q => f (site k q), fun _ _ h => (Prod.mk.inj (Sum.inr.inj (f.injective h))).2⟩
  terminals_ne := f.injective.ne (fun h => terminal_ne k (Sum.inl.inj h))
  fresh q := ⟨f.injective.ne (by simp), f.injective.ne (by simp)⟩
  square e w := by cases e <;> exact (requirementsOfCopy f).square k _ w
  center := (requirementsOfCopy f).center k
  path := (requirementsOfCopy f).path k

/-- Assemble a copy in any host. The frame places all ports and the two children of each
of the three pairs. Outside this frame it suffices to provide mutually disjoint private
pin interiors. The only other tests are the matching and the parent-child edges. -/
def copyOfPins (v : FrameV ↪ V)
    (pins : ∀ k, PinAt G (v (terminal k false)) (v (terminal k true)))
    (outside : ∀ k q z, (pins k).inside q ≠ v z)
    (apart : ∀ k k', k ≠ k' → ∀ q q', (pins k).inside q ≠ (pins k').inside q')
    (matching : ∀ l r, incD l r → G.Adj (v (matchLeft l r)) (v (matchRight l r)))
    (spoke : ∀ k e, G.Adj (v (parent k e)) (v (child k e))) : Copy H G := by
  let f : HV ↪ V := ⟨Sum.elim v (fun (k,q) => (pins k).inside q), by
    rintro (z|⟨k,q⟩) (w|⟨k',q'⟩) h
    · exact congrArg Sum.inl (v.injective h)
    · exact (outside k' q' z h.symm).elim
    · exact (outside k q w h).elim
    · by_cases he : k = k'
      · subst k'
        exact congrArg (site k) ((pins k).inside.injective h)
      · exact (apart k k' he q q' h).elim⟩
  apply copyOfRequirements f
  exact { matching := matching, spoke := spoke, square := fun k e w => by
            cases e
            · exact (pins k).square false w
            · exact (pins k).square true w
          center := fun k => (pins k).center, path := fun k => (pins k).path }

/- The alternative interface below treats the two colors' entire pivot-partner
certificates as the pieces to assemble. This does not require placing children before
choosing the right-hand certificates. -/

abbrev PinLabels := Bool ⊕ PinV

/-- All 21 labels of a bottom pin, including its two terminals. -/
def PinAt.whole {u x : V} (P : PinAt G u x) : PinLabels ↪ V :=
  ⟨Sum.elim (pick u x) P.inside, by
    rintro (e|p) (e'|p') h
    · cases e <;> cases e' <;> first | rfl | exact (P.terminals_ne h).elim | exact (P.terminals_ne h.symm).elim
    · cases e <;> first | exact ((P.fresh p').1 h.symm).elim | exact ((P.fresh p').2 h.symm).elim
    · cases e' <;> first | exact ((P.fresh p).1 h).elim | exact ((P.fresh p).2 h).elim
    · exact congrArg Sum.inr (P.inside.injective h)⟩

def pinVertex (k : BottomKey) : PinLabels → HV := Sum.elim (fun e => frame (terminal k e)) (site k)

theorem pinOfCopy_whole (f : Copy H G) (k : BottomKey) (z : PinLabels) :
    (pinOfCopy f k).whole z = f (pinVertex k z) := by
  rcases z with (_|_) | q <;> rfl

/-- Certificate for `P⁺(y,v)`: three whole, disjoint bottom pins off both parents. -/
structure PlusAt (G : SimpleGraph V) (y v : V) where
  ends : Fin 3 → Bool → V
  pins : ∀ i, PinAt G (ends i false) (ends i true)
  terminals_ne : y ≠ v
  spoke : ∀ i e, G.Adj (pick y v e) (ends i e)
  fresh : ∀ i z, (pins i).whole z ≠ y ∧ (pins i).whole z ≠ v
  apart : ∀ i j, i ≠ j → ∀ z z', (pins i).whole z ≠ (pins j).whole z'

/-- All private labels of a P⁺, including the six children. -/
def PlusAt.inside {y v : V} (P : PlusAt G y v) : (Fin 3 × PinLabels) ↪ V :=
  ⟨fun (i,z) => (P.pins i).whole z, by
    rintro ⟨i,z⟩ ⟨j,w⟩ h
    by_cases hij : i = j
    · subst j
      exact congrArg (Prod.mk i) ((P.pins i).whole.injective h)
    · exact (P.apart i j hij z w h).elim⟩

@[simp] theorem PlusAt.inside_child {y v : V} (P : PlusAt G y v) (i : Fin 3) (e : Bool) :
    P.inside (i,.inl e) = P.ends i e := by cases e <;> rfl

/-- In particular the six labels of the three child pairs are distinct. -/
def PlusAt.children {y v : V} (P : PlusAt G y v) : Fin 3 × Bool ↪ V :=
  ⟨fun z => P.ends z.1 z.2, by
    rintro ⟨i,e⟩ ⟨j,d⟩ h
    have h' : P.inside (i,.inl e) = P.inside (j,.inl d) := by simpa only [P.inside_child] using h
    obtain ⟨hi,he⟩ := Prod.mk.inj (P.inside.injective h')
    exact Prod.ext hi (Sum.inl.inj he)⟩

def plusOfCopy (f : Copy H G) (r : Fin 9) (j : Fin 4) :
    PlusAt G (f (frame (port (.inr r) 0))) (f (frame (port (.inr r) j.succ))) where
  ends i e := f (frame (terminal (.inr (r,j,i)) e))
  pins i := pinOfCopy f (.inr (r,j,i))
  terminals_ne := f.injective.ne (by simp [port, (Fin.succ_ne_zero j).symm])
  spoke i e := by
    cases e
    · exact (requirementsOfCopy f).spoke (r,j,i) false
    · exact (requirementsOfCopy f).spoke (r,j,i) true
  fresh i z := by
    rw [pinOfCopy_whole]
    cases z <;> exact ⟨f.injective.ne (by simp [pinVertex, terminal, child, port]),
      f.injective.ne (by simp [pinVertex, terminal, child, port])⟩
  apart i i' h z z' := by
    rw [pinOfCopy_whole, pinOfCopy_whole]
    apply f.injective.ne
    cases z <;> cases z' <;> simp [pinVertex, child, terminal, h]

abbrev LeftPins (G : SimpleGraph V) (ports : Role × Fin 5 ↪ V) :=
  ∀ (l : Fin 7) (j : Fin 4), PinAt G (ports (.inl l,0)) (ports (.inl l,j.succ))
abbrev RightPins (G : SimpleGraph V) (ports : Role × Fin 5 ↪ V) :=
  ∀ (r : Fin 9) (j : Fin 4), PlusAt G (ports (.inr r,0)) (ports (.inr r,j.succ))

/-- Private vertex type of a certificate (the pivot and partner are not included). -/
def BlockV : Role → Type
  | .inl _ => PinV
  | .inr _ => Fin 3 × PinLabels

instance (d : Role) : Fintype (BlockV d) := by cases d <;> unfold BlockV <;> infer_instance

variable {ports : Role × Fin 5 ↪ V}

def blockInside (L : LeftPins G ports) (R : RightPins G ports) :
    (k : Role × Fin 4) → BlockV k.1 ↪ V
  | (.inl l,j) => (L l j).inside
  | (.inr r,j) => (R r j).inside

/-- Used when reserving all labels of a certificate except its pivot and partner. -/
def blockSet (L : LeftPins G ports) (R : RightPins G ports) (k : Role × Fin 4) : Finset V :=
  univ.map (blockInside L R k)

private abbrev Parts := (Role × Fin 5) ⊕ (Σ k : Role × Fin 4, BlockV k.1)

private def parts : HV → Parts
  | .inl (.inl z) => .inl z
  | .inl (.inr ((r,j,i),e)) => .inr ⟨(.inr r,j), (i,.inl e)⟩
  | .inr (.inl (l,j),q) => .inr ⟨(.inl l,j), q⟩
  | .inr (.inr (r,j,i),q) => .inr ⟨(.inr r,j), (i,.inr q)⟩

private def unparts : Parts → HV
  | .inl z => frame (.inl z)
  | .inr ⟨(.inl l,j),q⟩ => site (.inl (l,j)) q
  | .inr ⟨(.inr r,j),(i,.inl e)⟩ => frame (child (r,j,i) e)
  | .inr ⟨(.inr r,j),(i,.inr q)⟩ => site (.inr (r,j,i)) q

private theorem parts_inj : Function.Injective parts := by
  apply Function.LeftInverse.injective (g := unparts)
  rintro (v|⟨k,q⟩)
  · cases v <;> rfl
  · cases k <;> rfl

private theorem ne_of_disjoint_map {A T : Type*} [Fintype A] [Fintype T]
    {v : A ↪ V} {w : T ↪ V} (h : Disjoint (univ.map v) (univ.map w)) (a : A) (t : T) : v a ≠ w t :=
  fun he => Finset.disjoint_left.mp h (mem_map.mpr ⟨a, mem_univ _, rfl⟩) (mem_map.mpr ⟨t, mem_univ _, he.symm⟩)

/-- Assemble directly from complete left P and right P⁺ certificates. Private label
sets must miss the ports and one another. With those local certificates in hand,
*only the incidence matching edges* need to be checked in the host. -/
def copyOfRolePins (ports : Role × Fin 5 ↪ V) (L : LeftPins G ports) (R : RightPins G ports)
    (outside : ∀ k, Disjoint (blockSet L R k) (univ.map ports))
    (apart : ∀ k k', k ≠ k' → Disjoint (blockSet L R k) (blockSet L R k'))
    (matching : ∀ l r, incD l r →
      G.Adj (ports (.inl l,(leftSlot l r).succ)) (ports (.inr r,(rightSlot l r).succ))) : Copy H G := by
  let lab : Parts ↪ V := ⟨Sum.elim ports (fun z => blockInside L R z.1 z.2), by
    rintro (v|⟨k,z⟩) (w|⟨k',z'⟩) h
    · exact congrArg Sum.inl (ports.injective h)
    · exact (ne_of_disjoint_map (outside k') z' v h.symm).elim
    · exact (ne_of_disjoint_map (outside k) z w h).elim
    · by_cases he : k = k'
      · subst k'
        obtain rfl := (blockInside L R k).injective h
        rfl
      · exact (ne_of_disjoint_map (apart k k' he) z z' h).elim⟩
  let f : HV ↪ V := ⟨fun z => lab (parts z), lab.injective.comp parts_inj⟩
  apply copyOfRequirements f
  constructor
  · exact matching
  · rintro ⟨r,j,i⟩ e
    cases e
    · exact (R r j).spoke i false
    · exact (R r j).spoke i true
  · rintro (⟨l,j⟩|⟨r,j,i⟩) e w <;> cases e
    · exact (L l j).square false w
    · exact (L l j).square true w
    · exact ((R r j).pins i).square false w
    · exact ((R r j).pins i).square true w
  · rintro (⟨l,j⟩|⟨r,j,i⟩)
    · exact (L l j).center
    · exact ((R r j).pins i).center
  · rintro (⟨l,j⟩|⟨r,j,i⟩)
    · exact (L l j).path
    · exact ((R r j).pins i).path

end Gadget
end E713
