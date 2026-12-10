import Submission.E101.Additive.TerminalSignals
import Mathlib.Tactic

/-! Scalar version of the finite cyclic gluing argument. No polynomial
identity is differentiated on the number field. -/
noncomputable section
namespace E101.Terminal.Pivot
open Polynomial
abbrev Triple (S : Finset ℝ) := {a : Fin 3 → S // (a 0 : ℝ) + a 1 + a 2 = 0}
abbrev Occ (S : Finset ℝ) := Triple S × Triple S × Fin 3

def signal {S} (a : Triple S) (l : Fin 3) : ℝ := a.val l

def tripleOf {S : Finset ℝ} {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (e : x+y+z=0) : Triple S :=
  ⟨![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩],e⟩

def zeroTrip {S : Finset ℝ} (z : 0 ∈ S) := tripleOf z z z (by ring)
def next (l : Fin 3) := l+1
def offset {S} (a : Triple S) (l : Fin 3) : ℝ := ![0,signal a 0,signal a 0 + signal a 1] l

theorem offset_zero {S} (z : 0 ∈ S) (l : Fin 3) : offset (zeroTrip z) l = 0 := by
  fin_cases l <;> simp [offset,zeroTrip,tripleOf,signal]

theorem offset_step {S} (a : Triple S) (l : Fin 3) : offset a (next l) = offset a l + signal a l := by
  have eqn : signal a 0 + signal a 1 + signal a 2 = 0 := a.property
  fin_cases l <;> simp [next,offset]; linarith

/-- The linear condition installed by the separable three-state alphabet. -/
def Kills (z : ℝ) (S : Finset ℝ) := ∀ (F G J : ℝ → ℝ) (b : ℝ), F 0=0 → G 0=0 → J 0=0 →
    (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, x+y+w=0 → F x+G y+J w=0) →
    (∀ x ∈ S, z*x ∈ S → F (z*x)=z*F x+x*b) → b=0

theorem cyclic_pin {z H : ℝ} {S : Finset ℝ} (hs : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S)
    (A B : Triple S → Fin 3 → ℝ)
    (zero : ∀ a l, signal a l = 0 → A a (next l) = A a l)
    (sum : ∀ a b l, signal a l = signal b l → A a (next l)-A a l = B b l-B b (next l))
    (mix : ∀ a b l, signal a l = z*signal b l →
      A a (next l)-A a l = z*(B b l-B b (next l))+signal b l*H) : H=0 := by
  classical
  have ex (x : ℝ) (hx : x ∈ S) (l : Fin 3) : ∃ a : Triple S, signal a l = x := by
    fin_cases l
    · exact ⟨tripleOf hx (symm _ hx) hs (by ring),rfl⟩
    · exact ⟨tripleOf (symm _ hx) hx hs (by ring),rfl⟩
    · exact ⟨tripleOf (symm _ hx) hs hx (by ring),rfl⟩
  let rep (l : Fin 3) (x : ℝ) := if hx : x ∈ S then (ex x hx l).choose else zeroTrip hs
  have val (l : Fin 3) (x : ℝ) (hx : x ∈ S) : signal (rep l x) l = x := by dsimp only [rep]; rw [dif_pos hx]; exact (ex x hx l).choose_spec
  let F (l : Fin 3) (x : ℝ) := A (rep l x) (next l)-A (rep l x) l
  have right (l) (b : Triple S) : F l (signal b l) = B b l-B b (next l) := sum _ _ _ (val l _ (b.val l).property)
  have left (l) (a : Triple S) : F l (signal a l) = A a (next l)-A a l := (right l a).trans (sum a a l rfl).symm
  have fz (l) : F l 0 = 0 := sub_eq_zero.mpr (zero _ _ (val l 0 hs))
  apply kill (F 0) (F 1) (F 2) H (fz _) (fz _) (fz _)
  · intro x hx y hy w hw e
    let a := tripleOf hx hy hw e
    change F 0 (signal a 0) + F 1 (signal a 1) + F 2 (signal a 2) = 0
    rw [left,left,left]; change A a 1-A a 0+(A a 2-A a 1)+(A a 0-A a 2)=0; ring
  · intro x hx hz
    let a := rep 0 (z*x); let b := rep 0 x
    have ha : signal a 0=z*x := val 0 _ hz
    have hb : signal b 0=x := val 0 _ hx
    rw [← ha,← hb,left,right]
    exact mix a b 0 (by rw [ha,hb])

end E101.Terminal.Pivot
