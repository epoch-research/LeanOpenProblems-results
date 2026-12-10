import Submission.WireTransfer.DoubleLoads
import Submission.WireTransfer.MacroLoads

/-!
# Plane-scale caps for the two rerouting atom spaces

The endpoints and footprint below are plain functions on atoms, not a choice of network.
In particular, degrees and exposures count atoms with multiplicity. A fixed endpoint's
own labels are *not* counted as hits. Only original labels in `P` are compared.
-/

namespace Erdos713.WireMacro
open WGeo
open scoped Classical

/-- Caps for `X ← F → Y` at exposure exponent `s`: the degree exponent is one higher.
All cardinalities are of the actual states or atom subtypes. `footL` and `footR`
compare the private footprint with the two endpoints of that very same atom. -/
structure GeometryCaps (X Y F P : Type*) (left : F → X) (right : F → Y)
    (vx : X → Finset P) (vy : Y → Finset P) (foot : F → Finset P)
    (q s cD cE : ℕ) : Prop where
  cardX : Nat.card X ≤ q^6
  cardY : Nat.card Y ≤ q^6
  degX (x : X) : Nat.card {e : F // left e = x} ≤ cD*q^(s+1)
  degY (y : Y) : Nat.card {e : F // right e = y} ≤ cD*q^(s+1)
  hitX (x : X) (z : P) : Nat.card {e : F // left e = x ∧ z ∈ vy (right e) ∪ foot e} ≤ cE*q^s
  hitY (y : Y) (z : P) : Nat.card {e : F // right e = y ∧ z ∈ vx (left e) ∪ foot e} ≤ cE*q^s
  own (e : F) : (vx (left e) ∪ vy (right e) ∪ foot e).card ≤ 15
  footL (e : F) : Disjoint (foot e) (vx (left e))
  footR (e : F) : Disjoint (foot e) (vy (right e))

/-- Forgetting the atom restriction injects the tested subfamily into the *same*
set of tested atoms of the full family; no endpoint-pair quotient is involved. -/
private theorem card_test_subtype_le {F : Type*} [Finite F] (ok test : F → Prop) :
    Nat.card {e : Subtype ok // test e.val} ≤ Nat.card {e : F // test e} :=
  Nat.card_le_card_of_injective (fun e => (⟨e.val.val, e.property⟩ : {a : F // test a}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : {a : F // test a} => z.val) h)))

/-- Restrict the *atoms* in the domain of the two maps, leaving both state spaces
unchanged. No decidability of `ok` is required. -/
theorem GeometryCaps.subtype {X Y F P : Type*} [Finite F] {left : F → X} {right : F → Y}
    {vx : X → Finset P} {vy : Y → Finset P} {foot : F → Finset P} {q s cD cE : ℕ}
    (h : GeometryCaps X Y F P left right vx vy foot q s cD cE) (ok : F → Prop) :
    GeometryCaps X Y (Subtype ok) P (fun e => left e.val) (fun e => right e.val) vx vy
      (fun e => foot e.val) q s cD cE where
  cardX := h.cardX
  cardY := h.cardY
  degX x := (card_test_subtype_le ok (fun e => left e = x)).trans (h.degX x)
  degY y := (card_test_subtype_le ok (fun e => right e = y)).trans (h.degY y)
  hitX x z := (card_test_subtype_le ok (fun e => left e = x ∧ z ∈ vy (right e) ∪ foot e)).trans (h.hitX x z)
  hitY y z := (card_test_subtype_le ok (fun e => right e = y ∧ z ∈ vx (left e) ∪ foot e)).trans (h.hitY y z)
  own e := h.own e.val
  footL e := h.footL e.val
  footR e := h.footR e.val

variable {P : Type*} {R S T : P → P → Prop} {q : ℕ}

private theorem three_stars_le (a : Star R) (b : Star S) (f : Star T) :
    (a.labels ∪ b.labels ∪ f.labels).card ≤ 15 := calc
  _ ≤ (a.labels ∪ b.labels).card + f.labels.card := Finset.card_union_le ..
  _ ≤ a.labels.card + b.labels.card + f.labels.card := Nat.add_le_add_right (Finset.card_union_le ..) _
  _ = _ := by simp

/-- The private raw middle is apart from both double endpoints in the label type. -/
theorem double_foot_apart (d : Double R) : d.M.Apart d.A ∧ d.M.Apart d.C :=
  ⟨d.am.apart.symm, d.cm.apart.symm⟩

/-- The outer footprint is `C`, not `M` (the latter can share the marked axis with `B`). -/
theorem macro_foot_apart (m : Macro R) : m.d.C.Apart m.d.A ∧ m.d.C.Apart m.B :=
  ⟨m.d.ac.symm, m.cb.apart⟩

private theorem star_card_plane [Finite P] (hN : Nat.card P ≤ q^2) (hp : DegreeBound R q) :
    Nat.card (Star R) ≤ q^6 :=
  (Star.card_le hp).trans ((Nat.mul_le_mul_right (q^4) hN).trans_eq (by ring))

/-- `A ← Double → C`, with raw middle `M` as its private footprint. -/
theorem double_caps [Finite P] (hN : Nat.card P ≤ q^2) (hp : DegreeBound R q)
    (hl : DegreeBound (dual R) q) (sf : SquareFree R) :
    GeometryCaps (Star R) (Star R) (Double R) P Double.A Double.C Star.labels Star.labels
      (fun d => d.M.labels) q 3 1 2 := by
  have deg : (Nat.card P)^2 ≤ 1*q^(3+1) :=
    (Nat.pow_le_pow_left hN 2).trans_eq (by ring)
  have hit : 2*Nat.card P*q ≤ 2*q^3 :=
    (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hN)).trans_eq (by ring)
  exact {
    cardX := star_card_plane hN hp, cardY := star_card_plane hN hp
    degX := fun x => (Double.card_left_fiber_le sf x).trans deg
    degY := fun y => (Double.card_right_fiber_le sf y).trans deg
    hitX := fun x z => by simpa only [Finset.mem_union] using (Double.card_left_hit_le sf hp hl x z).trans hit
    hitY := fun y z => by simpa only [Finset.mem_union] using (Double.card_right_hit_le sf hp hl y z).trans hit
    own := fun d => three_stars_le d.A d.C d.M
    footL := fun d => (Star.apart_iff_disjoint_labels ..).mp (double_foot_apart d).1
    footR := fun d => (Star.apart_iff_disjoint_labels ..).mp (double_foot_apart d).2 }

/-- For *any* first-stage test `dOK`, the second-stage atoms are literally the macros
above doubles passing that test. Only `C` is charged as their private footprint. -/
theorem macro_caps [Finite P] (dOK : Double R → Prop) (hN : Nat.card P ≤ q^2)
    (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) (sf : SquareFree R) :
    GeometryCaps (Star R) (Star (dual R)) {m : Macro R // dOK m.d} P
      (fun m => m.val.d.A) (fun m => m.val.B) Star.labels Star.labels
      (fun m => m.val.d.C.labels) q 4 1 4 := by
  have deg : (Nat.card P)^2*q ≤ 1*q^(4+1) :=
    (Nat.mul_le_mul_right q (Nat.pow_le_pow_left hN 2)).trans_eq (by ring)
  have hit : 4*Nat.card P*q^2 ≤ 4*q^4 :=
    (Nat.mul_le_mul_right (q^2) (Nat.mul_le_mul_left 4 hN)).trans_eq (by ring)
  have raw : GeometryCaps (Star R) (Star (dual R)) (Macro R) P (fun m => m.d.A) Macro.B
      Star.labels Star.labels (fun m => m.d.C.labels) q 4 1 4 := {
    cardX := star_card_plane hN hp, cardY := star_card_plane hN hl
    degX := fun x => (Macro.card_left_fiber_le sf hp x).trans deg
    degY := fun y => (Macro.card_right_fiber_le sf hp y).trans deg
    hitX := fun x z => by simpa only [Finset.mem_union] using (Macro.card_left_hit_le sf hp hl x z).trans hit
    hitY := fun y z => by simpa only [Finset.mem_union] using (Macro.card_right_hit_le sf hp hl y z).trans hit
    own := fun m => three_stars_le m.d.A m.B m.d.C
    footL := fun m => (Star.apart_iff_disjoint_labels ..).mp (macro_foot_apart m).1
    footR := fun m => (Star.apart_iff_disjoint_labels ..).mp (macro_foot_apart m).2 }
  exact raw.subtype (fun m => dOK m.d)

/-- The raw promotion bound `WGeo.Macro.card_promotions_le` also bounds promotions
*inside* the second-stage atom subtype, even if `d` itself does not pass. -/
theorem macro_subtype_promotions_le [Finite P] (dOK : Double R → Prop) (sf : SquareFree R)
    (hp : DegreeBound R q) (d : Double R) :
    Nat.card {m : {m : Macro R // dOK m.d} // m.val.d = d} ≤ q :=
  (card_test_subtype_le (fun m : Macro R => dOK m.d) (fun m => m.d = d)).trans
    (Macro.card_promotions_le sf hp d)

end Erdos713.WireMacro
