import Submission.WireTransfer.CoverModel
import Submission.WireTransfer.CoverKey

/-! # Codes for rows, their marginals, and failed lookups -/

namespace Erdos713.WGeo.Cover

variable {P X : Type*} {R : P → P → Prop} {q n k : ℕ}

/-- All estimates use the same caps. `q` need not approximate the actual average degree. -/
structure Caps (R : P → P → Prop) (q : ℕ) : Prop where
  order : Nat.card P ≤ q^2
  points : DegreeBound R q
  lines : DegreeBound (dual R) q

namespace Key

variable {s : X → Prop} {F : {x // s x} → {x // s x} → Prop}

theorem budget (e : Key n F) (hn : n ≤ k) (h : ∀ x y, F x y → x = y) : Budget s k :=
  (e.card h).trans hn

theorem missing [Finite P] (a b : X → P) (h : ∀ x, Missing R (a x) (b x)) :
    Key (missingCount R) (fun x y => a x = a y ∧ b x = b y) := by
  let f (x : X) : {p : P × P // Missing R p.1 p.2} := ⟨(a x, b x), h x⟩
  exact ofFun f (le_refl _) (fun _ _ e => Prod.mk.inj (congrArg Subtype.val e))

end Key

section
variable [Finite P]

theorem readPts (h : Caps R q) (d : X → Input R) :
    Key (q^3) (fun x y => (d x).g = (d y).g → (d x).pt = (d y).pt) := by
  have k := Key.all (Fin 3) (fun i => Key.nbr h.points (fun x => (d x).pt i)
    (fun x => (d x).g) (fun x => (d x).inc i))
  rw [Nat.card_fin] at k
  exact k.map (fun _ _ e eg => funext fun i => e i eg)

theorem readExcept (h : Caps R q) (d : X → Input R) (i : Fin 3) :
    Key (q^2) (fun x y => (d x).g = (d y).g → ∀ j, j ≠ i → (d x).pt j = (d y).pt j) := by
  have k := Key.all (Fin 2) (fun j => Key.nbr h.points (fun x => (d x).pt (i.succAbove j))
    (fun x => (d x).g) (fun x => (d x).inc (i.succAbove j)))
  rw [Nat.card_fin] at k
  apply k.map
  intro x y e eg j hj
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
  exact e t eg

theorem readRow (h : Caps R q) (d : X → Input R) :
    Key (q^5) (fun x y => (d x).g = (d y).g ∧ (d x).pt = (d y).pt) := by
  have k := (Key.free h.order (fun x => (d x).g)).and (readPts h d)
  rw [show 5 = 2+3 by decide, pow_add]
  exact k.map fun _ _ e => ⟨e.1, e.2 e.1⟩

/-- Knowing one triple entry, three extra q-ary codes specify the entire row. -/
theorem readRowFrom (h : Caps R q) (d : X → Input R) (i : Fin 3) :
    Key (q^3) (fun x y => (d x).pt i = (d y).pt i → (d x).g = (d y).g ∧ (d x).pt = (d y).pt) := by
  have k := (Key.nbr h.lines (fun x => (d x).g) (fun x => (d x).pt i) (fun x => (d x).inc i)).and
    (readExcept h d i)
  rw [show q^3 = q*q^2 by ring]
  apply k.map
  intro x y e ei
  have eg := e.1 ei
  refine ⟨eg, funext fun j => ?_⟩
  by_cases hj : j = i
  · exact hj ▸ ei
  · exact e.2 eg j hj

end

theorem poles_ext {x y : Input R} (b : Bool) (erow : x.g = y.g ∧ x.pt = y.pt)
    (eb : pole x b = pole y b) (eb' : pole x (!b) = pole y (!b)) (er : x.r = y.r) : x = y := by
  cases b
  · exact Input.ext erow.1 erow.2 eb eb' er
  · exact Input.ext erow.1 erow.2 eb' eb er

theorem eq_base {x y : Input R} (e : x.g = y.g ∧ x.pt = y.pt) (j : Track) : base x j = base y j := by
  cases j with
  | none => exact e.1
  | some i => exact congrFun e.2 i

theorem eq_target {x y : Input R} {b : Bool} (ep : x.pt = y.pt) (eb : pole x b = pole y b)
    (t : Bool) (i : Fin 3) : target x b t i = target y b t i := by
  simp only [target, ray, ep, eb]

theorem eq_old {x y : Input R} (eg : x.g = y.g) (ep : x.pt = y.pt) (eu : x.U = y.U)
    (ev : x.V = y.V) (s : Option Bool) (j : Pos) : old x s j = old y s j := by
  cases x; cases y
  cases eg; cases ep; cases eu; cases ev
  rfl

end Erdos713.WGeo.Cover
