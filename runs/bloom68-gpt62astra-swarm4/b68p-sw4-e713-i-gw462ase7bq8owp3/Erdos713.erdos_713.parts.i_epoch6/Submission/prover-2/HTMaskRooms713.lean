import Submission.HTMaskSlots713

/-! Geometric realization of the rooms in the actual depth-three train. A small
witness starts one level below a small center; its most distant pages occupy depth
three. The last twig index distinguishes every private room. -/
namespace HTMaskLift713
open HeavyTag713 Route713.NonFano HTTrain713

def pointNo : Point → Fin 100
  | .p1 => 0 | .p2 => 1 | .p3 => 2 | .p4 => 3 | .d1 => 4 | .d2 => 5 | .d3 => 6

def lineNo : Line → Fin 100
  | .l12 => 0 | .l13 => 1 | .l14 => 2 | .l23 => 3 | .l24 => 4 | .l34 => 5 | .j12 => 6 | .j13 => 7

private theorem pointNo_inj : Function.Injective pointNo := by change ∀ p q, _; decide
private theorem lineNo_inj : Function.Injective lineNo := by change ∀ l j, _; decide

inductive Token (k : ℕ) where
  | tie (f : Flag) (d : Bool) | helper (m : Mark)
  | u (m : Mark) (i : Fin k) | v (m : Mark) (i : Fin k)
  deriving DecidableEq, Fintype

abbrev branches (k : ℕ) := Fintype.card (Token k)
private def tokenSum (k : ℕ) : Token k ≃ ((Flag × Bool) ⊕ Mark ⊕ (Mark × Fin k) ⊕ (Mark × Fin k)) where
  toFun
    | .tie f d => .inl (f,d)
    | .helper m => .inr (.inl m)
    | .u m i => .inr (.inr (.inl (m,i)))
    | .v m i => .inr (.inr (.inr (m,i)))
  invFun
    | .inl (f,d) => .tie f d
    | .inr (.inl m) => .helper m
    | .inr (.inr (.inl (m,i))) => .u m i
    | .inr (.inr (.inr (m,i))) => .v m i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨f,d⟩|m|⟨m,i⟩|⟨m,i⟩ <;> rfl

set_option maxRecDepth 4096 in
/-- A numerical bound for use by the train realization theorem. -/
theorem branches_eq (k : ℕ) : branches k = 147 + 206*k := by
  have hf : Fintype.card Flag = 22 := by decide
  have hm : Fintype.card Mark = 103 := by decide
  change Fintype.card (Token k) = _
  rw [Fintype.card_congr (tokenSum k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,hf,hm]
  omega

noncomputable def name {k} : Token k ≃ Fin (branches k) := Fintype.equivFin _

def Home.anchor : Home → Core 100
  | .large p => .l (pointNo p)
  | .small l => .r (lineNo l)
  | .port f => .p (pointNo f.1.1) (lineNo f.1.2)
  | .double f => .w (pointNo f.1.1) (lineNo f.1.2)
  | .single f _ => .r (lineNo f.1.2)

def Home.start {k} : Home → Option (Token k)
  | .single f d => some (.tie f d)
  | _ => none

private theorem home_inj {k} {s t : Home} (ha : s.anchor = t.anchor)
    (hs : s.start (k := k) = t.start) : s = t := by
  cases s <;> cases t <;> simp_all [Home.anchor, Home.start]
  all_goals first
    | apply pointNo_inj ha
    | apply lineNo_inj ha
    | exact Subtype.ext (Prod.ext (pointNo_inj ha.1) (lineNo_inj ha.2))

def twig0 {h} : Option (Fin h) → Twig h
  | none => .root | some s => .one s

def twig1 {h} : Option (Fin h) → Fin h → Twig h
  | none, i => .one i | some s, i => .two s i

def twig2 {h} : Option (Fin h) → Fin h → Fin h → Twig h
  | none, i, j => .two i j | some s, i, j => .three s i j

noncomputable def Home.pre {k} (s : Home) := (s.start (k := k)).map name

noncomputable def loc {k} : Room k → Place 100 (branches k)
  | .main s => (s.anchor, twig0 s.pre)
  | .helper m => ((bookHome m).anchor, twig1 (bookHome m).pre (name (.helper m)))
  | .loneU m i => ((bookHome m).anchor, twig1 (bookHome m).pre (name (.u m i)))
  | .loneV m i => ((bookHome m).anchor, twig2 (bookHome m).pre (name (.helper m)) (name (.v m i)))

def twigEnd {h} : Twig h → Option (Fin h)
  | .root => none | .one s | .two _ s | .three _ _ s => some s

def Room.tip {k} : Room k → Option (Token k)
  | .main s => s.start
  | .helper m => some (.helper m)
  | .loneU m i => some (.u m i)
  | .loneV m i => some (.v m i)

@[simp] theorem twigEnd0 {h} (p : Option (Fin h)) : twigEnd (twig0 p) = p := by cases p <;> rfl
@[simp] theorem twigEnd1 {h} (p : Option (Fin h)) (i) : twigEnd (twig1 p i) = some i := by cases p <;> rfl
@[simp] theorem twigEnd2 {h} (p : Option (Fin h)) (i j) : twigEnd (twig2 p i j) = some j := by cases p <;> rfl

private theorem loc_tip {k} (r : Room k) : (twigEnd (loc r).2).map name.symm = r.tip := by
  cases r <;> simp [loc, Home.pre, Room.tip]

private theorem start_not_private {k} (s : Home) (m : Mark) :
    (s.start ≠ some (Token.helper (k := k) m)) ∧
      (∀ i, s.start ≠ some (.u m i : Token k)) ∧ (∀ i, s.start ≠ some (.v m i : Token k)) := by
  cases s <;> simp [Home.start]

theorem loc_inj {k} : Function.Injective (@loc k) := by
  intro r r' he
  have ht : r.tip = r'.tip := by rw [← loc_tip, ← loc_tip, he]
  have ha := congrArg Prod.fst he
  clear he
  cases r <;> cases r' <;> simp_all [Room.tip, loc]
  all_goals first
    | exact home_inj ha ht
    | exact ((start_not_private _ _).1 ht).elim
    | exact ((start_not_private _ _).2.1 _ ht).elim
    | exact ((start_not_private _ _).2.2 _ ht).elim
    | exact ((start_not_private _ _).1 ht.symm).elim
    | exact ((start_not_private _ _).2.1 _ ht.symm).elim
    | exact ((start_not_private _ _).2.2 _ ht.symm).elim

def Palette.isRow : Palette → Bool | .row _ => true | .col => false

theorem loc_left {k} (r : Room k) : left (loc r) = r.palette.isRow := by
  rcases r with s | m | ⟨m,i⟩ | ⟨m,i⟩ <;>
    first | cases s <;> rfl | rcases m with (p|l) | ⟨(f|f),d⟩ <;> rfl

def Near {b h} (x y : Place b h) : Prop := step x y ∨ step y x

theorem Near.symm {b h} {x y : Place b h} (p : Near x y) : Near y x := Or.symm p

theorem Near.ordered {b h} {x y : Place b h} (p : Near x y)
    (hx : left x = true) (hy : left y = false) : step x y := by
  rcases p with hp | (⟨hy0,hx0,hcs⟩ | ⟨he, hn⟩)
  · exact hp
  · rcases x with ⟨cx,tx⟩
    rcases y with ⟨cy,ty⟩
    dsimp only at hy0 hx0 hcs
    subst tx ty
    cases hcs <;> contradiction
  · exact Or.inr ⟨he.symm,hn.symm⟩

theorem next01 {h} (p : Option (Fin h)) (i) : Next (twig0 p) (twig1 p i) := by
  cases p <;> constructor

theorem next12 {h} (p : Option (Fin h)) (i j) : Next (twig1 p i) (twig2 p i j) := by
  cases p <;> constructor

private theorem near_helper {k} (m : Mark) : Near (loc (.main (k := k) (bookHome m))) (loc (.helper m)) :=
  Or.inl (Or.inr ⟨rfl, Or.inl (next01 ..)⟩)
private theorem near_u {k} (m : Mark) (i : Fin k) : Near (loc (.main (bookHome m))) (loc (.loneU m i)) :=
  Or.inl (Or.inr ⟨rfl, Or.inl (next01 ..)⟩)
private theorem near_v {k} (m : Mark) (i : Fin k) : Near (loc (.helper m)) (loc (.loneV m i)) :=
  Or.inl (Or.inr ⟨rfl, Or.inl (next12 ..)⟩)

private theorem near_flag {k} (f : Flag) : Near (loc (.main (k := k) (portHome (.pt f))))
    (loc (.main (portHome (.ln f)))) :=
  Or.inl (Or.inl ⟨rfl,rfl,.pr ..⟩)

private theorem near_tc {k} (p : Port) (d : Bool) : Near (loc (.main (k := k) (bookHome (.center p.role))))
    (loc (.main (bookHome (.witness p d)))) := by
  rcases p with f|f
  · exact Or.inl (Or.inl ⟨rfl,rfl,.lw ..⟩)
  · exact Or.inl (Or.inr ⟨rfl,Or.inl (.one _)⟩)

private theorem near_tp {k} (p : Port) (d : Bool) : Near (loc (.main (k := k) (portHome p)))
    (loc (.main (bookHome (.witness p d)))) := by
  rcases p with f|f
  · exact Or.inl (Or.inl ⟨rfl,rfl,.pw ..⟩)
  · exact Or.inl (Or.inr ⟨rfl,Or.inl (.one _)⟩)

theorem near_forward {k u v} {z z' : Lab k} (h : Forward k z z') :
    Near (loc (ticket u v z).room) (loc (ticket u v z').room) := by
  cases h with
  | flag f => exact near_flag f
  | tc p d => exact near_tc p d
  | tp p d => exact near_tp p d
  | spine m => exact near_helper m
  | xu m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi, Ticket.room, Desk.home]
    · exact near_u m i
    · exact near_helper m
  | uv m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi, Ticket.room, Desk.home]
    · exact (near_u m i).symm
    · exact near_v m i
  | vy m i =>
    by_cases hi : i.val < cut k u v m <;> simp [ticket, hi, Ticket.room, Desk.home]
    · exact near_helper m
    · exact (near_v m i).symm

end HTMaskLift713
