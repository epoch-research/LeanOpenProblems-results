import FormalConjecturesUtil

/-! # Decorated pencils and partially projected four-track wires -/

namespace Erdos713.WGeo

abbrev Track := Option (Fin 3)
abbrev Pos := Option Track

variable {P : Type*}

def dual (R : P → P → Prop) : P → P → Prop := fun l p => R p l

def SquareFree (R : P → P → Prop) : Prop :=
  ∀ ⦃x y l m⦄, R x l → R x m → R y l → R y m → x = y ∨ l = m

theorem SquareFree.dual {R : P → P → Prop} (h : SquareFree R) : SquareFree (dual R) := by
  intro l m x y hx hy hxt hyt
  exact (h hx hxt hy hyt).symm

structure Star (R : P → P → Prop) where
  lab : Pos ↪ P
  flag : ∀ i : Track, R (lab (some i)) (lab none)

namespace Star

variable {R S : P → P → Prop}

abbrev c (x : Star R) := x.lab none
abbrev leaf (x : Star R) (i : Track) := x.lab (some i)

noncomputable def labels (x : Star R) : Finset P := by classical exact Finset.univ.image x.lab

@[simp] theorem mem_labels (a : P) (x : Star R) : a ∈ x.labels ↔ ∃ p, x.lab p = a := by
  classical simp [labels]

@[ext] theorem ext {x y : Star R} (h : ∀ i, x.lab i = y.lab i) : x = y := by
  cases x; cases y; congr 1; ext p; exact h p

def Apart (x : Star R) (y : Star S) := ∀ i j, x.lab i ≠ y.lab j

theorem Apart.symm {x : Star R} {y : Star S} (h : x.Apart y) : y.Apart x :=
  fun j i => (h i j).symm

end Star

structure Turn {R : P → P → Prop} (x : Star R) (y : Star (dual R)) : Prop where
  link : ∀ i : Track, R (x.leaf i) (y.leaf i)
  apart : x.Apart y

structure Double (R : P → P → Prop) where
  A : Star R
  M : Star (dual R)
  C : Star R
  am : Turn A M
  cm : Turn C M
  ac : A.Apart C

structure Macro (R : P → P → Prop) where
  d : Double R
  B : Star (dual R)
  cb : Turn d.C B
  ab : d.A.Apart B
  axis : d.M.leaf none = B.leaf none
  uv : d.M.c ≠ B.c

structure Input (R : P → P → Prop) where
  g : P
  pt : Fin 3 → P
  inc : ∀ i, R (pt i) g
  U : P
  V : P
  r : P

variable {R : P → P → Prop}

instance [Finite P] : Finite (Star R) := Finite.of_injective (fun a : Star R => a.lab)
  (fun _ _ h => Star.ext fun i => DFunLike.congr_fun h i)

@[ext] theorem Double.ext {a b : Double R} (hA : a.A = b.A) (hM : a.M = b.M) (hC : a.C = b.C) : a = b := by
  cases a; cases b; congr

instance [Finite P] : Finite (Double R) := Finite.of_injective (fun a : Double R => (a.A,a.M,a.C))
  (fun _ _ h => Double.ext (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h))

@[ext] theorem Macro.ext {x y : Macro R} (hd : x.d = y.d) (hB : x.B = y.B) : x = y := by
  cases x; cases y; congr

instance [Finite P] : Finite (Macro R) := Finite.of_injective (fun a : Macro R => (a.d,a.B))
  (fun _ _ h => Macro.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

@[ext] theorem Input.ext {x y : Input R} (hg : x.g = y.g) (hp : x.pt = y.pt)
    (hu : x.U = y.U) (hv : x.V = y.V) (hr : x.r = y.r) : x = y := by
  cases x; cases y; congr

instance [Finite P] : Finite (Input R) := Finite.of_injective (fun a : Input R => (a.g,a.pt,a.U,a.V,a.r))
  (by rintro x y h; simp only [Prod.mk.injEq] at h; exact Input.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

def Macro.input (m : Macro R) : Input R :=
  ⟨m.d.C.c, fun i => m.d.C.leaf (some i), fun i => m.d.C.flag (some i), m.d.M.c, m.B.c, m.d.A.c⟩

/-- At most q points on a line, or use the dual to bound the other direction. -/
def DegreeBound (R : P → P → Prop) (q : ℕ) : Prop := ∀ l, Nat.card { x // R x l } ≤ q

end Erdos713.WGeo
