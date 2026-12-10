import FormalConjecturesUtil

/-! Marked split-unit diagram and the elementary input interfaces. -/
noncomputable section
namespace Erdos104.GaugeLayer
open Finset
attribute [local instance] Classical.propDecidable

/-- Indicator for accumulating finite counts. -/
def χ (p : Prop) : ℕ := if p then 1 else 0

/-- Three proper sites per center. No ambient real conjugation hypothesis is used. -/
structure Diagram (F I E : Type*) [Field F] where
  z : I → F
  w : I → F
  z_inj : Function.Injective z
  w_inj : Function.Injective w
  Z : E → F
  W : E → F
  site : E → Fin 3 → I
  site_inj : ∀ e, Function.Injective (site e)
  inc : ∀ e a, (z (site e a) - Z e) * (w (site e a) - W e) = 1

namespace Diagram
variable {F I E : Type*} [Field F] (D : Diagram F I E)

def flip : Diagram F I E :=
  { z := D.w, w := D.z, z_inj := D.w_inj, w_inj := D.z_inj, Z := D.W, W := D.Z,
    site := D.site, site_inj := D.site_inj, inc := fun e a => (mul_comm ..).trans (D.inc e a) }

abbrev u (e : E) (a : Fin 3) := D.z (D.site e a) - D.Z e

lemma u_ne (e : E) (a : Fin 3) : D.u e a ≠ 0 := left_ne_zero_of_mul_eq_one (D.inc e a)

def chord (i j : I) := (D.z i-D.z j)*(D.w i-D.w j)

/-- Proper role tricoloring on a retained mark. Individual slot order can subsequently be
permuted; after permutation the three rosters remain disjoint. -/
def ProperColor (f : I → Fin 3) (e : E) : Prop := ∀ a, f (D.site e a) = a

/-- Choose which split-coordinate spoke is used for sorting. -/
def oriented (b : Bool) : Diagram F I E := if b then D.flip else D

def Sorted {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (e : E) (a b c : Fin 3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v (D.u e a) < v (D.u e b) ∧ v (D.u e b) ≤ v (D.u e c)

/-- Bounded number of actual marks per ordered pair at two prescribed distinct slots. -/
def PairCap [Fintype E] (K : ℕ) : Prop := ∀ a b : Fin 3, a ≠ b → ∀ i j,
  (∑ e, χ (D.site e a = i ∧ D.site e b = j)) ≤ K

end Diagram
end Erdos104.GaugeLayer
