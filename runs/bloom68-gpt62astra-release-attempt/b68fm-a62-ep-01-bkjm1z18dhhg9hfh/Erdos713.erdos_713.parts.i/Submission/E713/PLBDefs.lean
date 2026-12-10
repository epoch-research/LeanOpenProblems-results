import Submission.E713.PrismRepair

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Coordinates for a (partially defined) isotope. `perm` is its natural
*total* translation; `Dom` records when its two table lookups are defined. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PLB

abbrev V (hs : Hosts) (i : ℕ) := Fin (hs.n i)
abbrev Triple (X : Type) := (X × X) × X

structure Base (X : Type) where
  twist : Equiv.Perm X
  avail : X → Prop

variable {X : Type}

def baseAt (t : Table X) (r : X) : Base X := ⟨t.tr r, t.dom r⟩

def perm (t : Table X) (b : Base X) (x : X) : Equiv.Perm X := b.twist * t.tr x

def Dom (t : Table X) (b : Base X) (x y : X) := t.dom x y ∧ b.avail (t.tr x y)

lemma perm_comm (t : Table X) (b : Base X) {x y : X} (hd : t.dom x y) :
    perm t b x y = perm t b y x := congrArg b.twist (t.comm hd)

def Close [Finite X] (t : Table X) (b : Base X) (ε : ℝ) (x y : X) :=
  (Repair.hamming X).d (perm t b x * perm t b y) (perm t b (perm t b x y)) ≤ ε

/-- Keeping both orders of the test gives a commuting label at every hit. -/
structure Hit [Finite X] (t : Table X) (b : Base X) (ε : ℝ) (x y : X) : Prop where
  dom : Dom t b x y
  xy : Close t b ε x y
  yx : Close t b ε y x

/-- Label data before the affine constant has been chosen. -/
structure Chart (X : Type) where
  K : Type
  grp : AddCommGroup K
  fin : Fintype K
  keep : Set X
  f : X → K
  inj : Set.InjOn f keep

def Chart.law (c : Chart X) (t : Table X) (b : Base X) (x y : X) : Prop :=
  letI := c.grp
  c.f (perm t b x y) = c.f x + c.f y

def Chart.dummy (X : Type) : Chart X where
  K := ZMod 1
  grp := inferInstance
  fin := inferInstance
  keep := ∅
  f := fun _ ↦ 0
  inj := Set.injOn_empty _

/-- Choose data on an eventual set of indices, using a specified fallback
elsewhere. The data types need not be constant along the sequence. -/
lemma selectEventually {A : ℕ → Type*} (fallback : ∀ i, A i) {p : ∀ i, A i → Prop}
    (hp : ∀ᶠ i in atTop, ∃ a, p i a) : ∃ a : ∀ i, A i, ∀ᶠ i in atTop, p i (a i) := by
  classical
  let a i := if h : ∃ a, p i a then h.choose else fallback i
  exact ⟨a, hp.mono fun i hi ↦ by simpa only [a, dif_pos hi] using hi.choose_spec⟩

lemma eventually_nonempty (hs : Hosts) : ∀ᶠ i in atTop, Nonempty (V hs i) :=
  (hs.grows.eventually (eventually_gt_atTop 0)).mono fun _ hi ↦ ⟨⟨0,hi⟩⟩

end Erdos713Partial.Prism.PLB
