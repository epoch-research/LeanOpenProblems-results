import Submission.WireTransfer.CoverRead

/-! # Counts for geometric degeneracy and ordinary cross-role identifications -/

namespace Erdos713.WGeo.Cover

variable {P : Type*} [Finite P] {R : P → P → Prop} {q : ℕ} (h : Caps R q)
include h

theorem dupPair_le (i j : Fin 3) : Budget (fun x : Input R => i ≠ j ∧ x.pt i = x.pt j) (q^10) := by
  let d : {x : Input R // i ≠ j ∧ x.pt i = x.pt j} → Input R := Subtype.val
  have g := Key.free h.order (fun x => (d x).g)
  have u := Key.free h.order (fun x => (d x).U)
  have v := Key.free h.order (fun x => (d x).V)
  have r := Key.free h.order (fun x => (d x).r)
  apply (g.and ((readExcept h d i).and (u.and (v.and r)))).budget (le_of_eq (by ring))
  rintro x y ⟨eg,ep,eu,ev,er⟩
  refine Subtype.ext (Input.ext eg (funext fun t => ?_) eu ev er)
  by_cases ht : t = i
  · subst t
    exact x.property.2.trans ((ep eg j x.property.1.symm).trans y.property.2.symm)
  · exact ep eg t ht

theorem poleEq_le (hq : 0 < q) : Budget (fun x : Input R => x.U = x.V) (q^10) := by
  let d : {x : Input R // x.U = x.V} → Input R := Subtype.val
  have u := Key.free h.order (fun x => (d x).U)
  have r := Key.free h.order (fun x => (d x).r)
  apply ((readRow h d).and (u.and r)).budget
  · calc q^5*(q^2*q^2) = q^9 := by ring
         _ ≤ _ := Nat.pow_le_pow_right hq (by decide)
  · rintro x y ⟨⟨eg,ep⟩,eu,er⟩
    exact Subtype.ext (Input.ext eg ep eu (x.property.symm.trans (eu.trans y.property)) er)

theorem poleHit_le (hq : 0 < q) (b : Bool) (j : Track) : Budget (fun x : Input R => PoleHit x b j)
    (2*q^10) := by
  let d : {x : Input R // PoleHit x b j} → Input R := Subtype.val
  have kb := Key.nbr (nearCap hq h.points) (fun x => pole (d x) b) (fun x => base (d x) j)
    (fun x => x.property)
  have v := Key.free h.order (fun x => pole (d x) (!b))
  have r := Key.free h.order (fun x => (d x).r)
  apply ((readRow h d).and (kb.and (v.and r))).budget (le_of_eq (by ring))
  rintro x y ⟨erow,eb,eb',er⟩
  exact Subtype.ext (poles_ext b erow (eb (eq_base erow j)) eb' er)

theorem axisHit_le (sf : SquareFree R) (b t : Bool) (i : Fin 3) :
    Budget (fun x : Input R => AxisHit x b t i) (q^10) := by
  let d : {x : Input R // AxisHit x b t i} → Input R := Subtype.val
  have forced (x : {x : Input R // AxisHit x b t i}) :
      common R (pole (d x) b) (target (d x) b t i) = axis (d x) :=
    common_eq sf x.property.1 x.property.2.1 x.property.2.2.1
  have u := Key.free h.order (fun x => pole (d x) b)
  have v := Key.nbr h.points (fun x => pole (d x) (!b)) (fun x => axis (d x))
    (fun x => x.property.2.2.2)
  have r := Key.free h.order (fun x => (d x).r)
  apply ((readRow h d).and (u.and (v.and r))).budget (le_of_eq (by ring))
  rintro x y ⟨erow,eb,eb',er⟩
  refine Subtype.ext (poles_ext b erow eb (eb' ?_) er)
  rw [← forced x, ← forced y, eb, eq_target erow.2 eb]

theorem lastHit_le (hq : 0 < q) (s : Option Bool) (j : Pos) : Budget (fun x : Input R => LastHit x s j)
    (2*q^10) := by
  let d : {x : Input R // LastHit x s j} → Input R := Subtype.val
  have u := Key.free h.order (fun x => (d x).U)
  have v := Key.free h.order (fun x => (d x).V)
  have r := Key.nbr (nearCap hq h.lines) (fun x => (d x).r) (fun x => old (d x) s j)
    (fun x => x.property)
  apply ((readRow h d).and (u.and (v.and r))).budget (le_of_eq (by ring))
  rintro x y ⟨⟨eg,ep⟩,eu,ev,er⟩
  exact Subtype.ext (Input.ext eg ep eu ev (er (eq_old eg ep eu ev s j)))

theorem dirty_le (hq : 0 < q) (sf : SquareFree R) : Budget (Dirty (R := R)) (68*q^10) := by
  have k := (Budget.indexed fun i => Budget.indexed fun j => dupPair_le h i j).or ((poleEq_le h hq).or
    ((Budget.indexed fun b => Budget.indexed fun j => poleHit_le h hq b j).or
      ((Budget.indexed fun b => Budget.indexed fun t => Budget.indexed fun i => axisHit_le h sf b t i).or
        (Budget.indexed fun s => Budget.indexed fun j => lastHit_le h hq s j))))
  apply k.trans_eq
  simp only [Pos, Track, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  ring

end Erdos713.WGeo.Cover
