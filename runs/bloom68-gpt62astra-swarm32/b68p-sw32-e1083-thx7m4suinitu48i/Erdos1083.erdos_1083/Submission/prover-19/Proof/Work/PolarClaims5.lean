import FormalConjecturesUtil
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # Interface for the capped real polar incidence induction

`SplitClaim Cn d e f L ε` is the proposed split-quadric estimate. Each color is a finset of
actual vector subspaces. An order is a projective dimension: a linear order-`e` carrier
has vector rank `e+1`. The type of canonical containers `Cn B e U` is a parameter, so the
interface can be used by the combinatorial recursion independently of quadric classification.
Intended instantiation: `Erdos1083.QuadricCore.Carrier` (totally-null or a spanning prime
quadric section). `TermClaim` is the corresponding asymmetric, compressed estimate, with
ordinary projective flats of covectors on red and canonical subspaces on blue.

These definitions and elementary implications do not assert either incidence estimate.
-/
noncomputable section
namespace Erdos1083.PolarClaims5
open Submodule QuadraticMap

abbrev Space (V : Type*) [AddCommGroup V] [Module ℝ V] := Submodule ℝ V
abbrev Dual (V : Type*) [AddCommGroup V] [Module ℝ V] := Module.Dual ℝ V

/-- The canonical-carrier predicate, polymorphic in the real ambient space. All spaces in
the recursion can use universe zero, including all quotients, subspaces, and duals. -/
abbrev CanonicalSystem := ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
  LinearMap.BilinForm ℝ E → ℕ → Space E → Prop

section Basic
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open Classical in
/-- Entire carriers lying in a container, not merely meeting it. -/
def inside (X : Finset (Space V)) (J : Space V) : Finset (Space V) := X.filter (· ≤ J)

@[simp] theorem mem_inside {U J : Space V} {X : Finset (Space V)} : U ∈ inside X J ↔ U ∈ X ∧ U ≤ J := by
  classical exact Finset.mem_filter

/-- A good input at prescribed upper radius `R` for nominal budget `P` and current order `e`.
No lower bound on its size. In `cap` the upper endpoint `P` is excluded; it is covered by `size`. -/
structure Good (Cn : ℕ → Space V → Prop) (P e R : ℕ) (X : Finset (Space V)) : Prop where
  mem_carrier : ∀ U ∈ X, Cn e U
  size : X.card ≤ R^(P-e)
  cap : ∀ l, e ≤ l → l < P → ∀ J, Cn l J → (inside X J).card ≤ R^(l-e)

theorem Good.mono {Cn : ℕ → Space V → Prop} {P e R : ℕ} {X Y : Finset (Space V)}
    (h : Good Cn P e R X) (hYX : Y ⊆ X) : Good Cn P e R Y where
  mem_carrier U hU := h.mem_carrier U (hYX hU)
  size := (Finset.card_le_card hYX).trans h.size
  cap l hel hl J hJ := (Finset.card_le_card (by
    intro U hU; exact mem_inside.mpr ⟨hYX (mem_inside.mp hU).1,(mem_inside.mp hU).2⟩)).trans (h.cap l hel hl J hJ)

/-- Ordinary real projective flats by vector rank. -/
def LinearCarrier (e : ℕ) (U : Space V) : Prop := Module.finrank ℝ U = e+1

/-- Symmetric relation with the red argument on the *left* of `B`. -/
def Perp (B : LinearMap.BilinForm ℝ V) (U S : Space V) : Prop := S ≤ B.orthogonal U

/-- Actual annihilation of every vector by every covector. -/
def Annihilates (U : Space (Dual V)) (S : Space V) : Prop := U ≤ S.dualAnnihilator

theorem perp_iff (B : LinearMap.BilinForm ℝ V) (U S : Space V) :
    Perp B U S ↔ ∀ u ∈ U, ∀ s ∈ S, B u s = 0 := by
  constructor
  · intro h u hu s hs; exact h hs u hu
  · intro h s hs u hu; exact h u hu s hs

theorem annihilates_iff (U : Space (Dual V)) (S : Space V) :
    Annihilates U S ↔ ∀ u ∈ U, ∀ s ∈ S, u s = 0 := by
  constructor
  · intro h u hu; exact (mem_dualAnnihilator u).mp (h hu)
  · intro h u hu; exact (mem_dualAnnihilator u).mpr (h u hu)

open Classical in
/-- Labeled ordered incidences, allowing an arbitrary deletion predicate. -/
def flags (R : Space V → Space W → Prop) (X : Finset (Space V)) (Y : Finset (Space W)) :
    Finset (Space V × Space W) := (X ×ˢ Y).filter fun z ↦ R z.1 z.2

@[simp] theorem mem_flags {R : Space V → Space W → Prop} {X : Finset (Space V)} {Y : Finset (Space W)}
    {z : Space V × Space W} : z ∈ flags R X Y ↔ z.1 ∈ X ∧ z.2 ∈ Y ∧ R z.1 z.2 := by
  classical simp [flags, and_assoc]

/-- A true maximal null in split signature `(d+1,d+1)`. -/
def MaxNull (B : LinearMap.BilinForm ℝ V) (d : ℕ) (M : Space V) : Prop :=
  Module.finrank ℝ M = d+1 ∧ Perp B M M

/-- Strict rich threshold in the *original* (current parent) subspaces. -/
def Rich (X : Finset (Space V)) (a R L : ℕ) (M : Space V) : Prop := L*R^(a-1) < (inside X M).card

/-- Except exactly pairs contained in one actual doubly rich maximal null. -/
def Exempt (B : LinearMap.BilinForm ℝ V) (d e f R L : ℕ)
    (X Y : Finset (Space V)) (U S : Space V) : Prop :=
  ∃ M, MaxNull B d M ∧ U ≤ M ∧ S ≤ M ∧ Rich X (d-e) R L M ∧ Rich Y (d-f) R L M

def ordinary (B : LinearMap.BilinForm ℝ V) (d e f R L : ℕ) (X Y : Finset (Space V)) :
    Finset (Space V × Space V) := flags (fun U S ↦ Perp B U S ∧ ¬Exempt B d e f R L X Y U S) X Y

theorem ordinary_eq_flags_of_no_rich (B : LinearMap.BilinForm ℝ V) (d e f R L : ℕ)
    (X Y : Finset (Space V)) (h : ∀ M, MaxNull B d M → ¬Rich X (d-e) R L M) :
    ordinary B d e f R L X Y = flags (Perp B) X Y := by
  ext z
  simp only [ordinary,mem_flags]
  constructor
  · rintro ⟨hx,hy,hp,_⟩; exact ⟨hx,hy,hp⟩
  · rintro ⟨hx,hy,hp⟩; refine ⟨hx,hy,hp,?_⟩
    rintro ⟨M,hM,-,-,hr,-⟩; exact h M hM hr

end Basic

/-- The `-1` in the target exponent is taken **after summing both effective budgets**.
Only the positive-budget regime is used. -/
def price (a b R : ℕ) (ε : ℝ) : ℝ := (R:ℝ) ^ (((a+b-1 : ℕ):ℝ)+ε)

/-- Split good-input claim, at prescribed ε, orders, and clique threshold `L` (normally 4).
Constants are uniform across ambient realizations with this signature. -/
def SplitClaim (Cn : CanonicalSystem) (d e f L : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V), Module.finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
    ∀ (R : ℕ), 1 ≤ R → ∀ (X Y : Finset (Space V)),
      Good (Cn (associated Q)) d e R X → Good (Cn (associated Q)) d f R Y →
      ((ordinary (associated Q) d e f R L X Y).card:ℝ) ≤ C * price (d-e) (d-f) R ε

inductive Mode | witt | neg deriving DecidableEq

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conditions for the compressed theorem, separated from its common two-color recursion.
In `.witt`, when the smaller signature count is exactly `P`, all red spaces must be
transverse to the radical in the sense of containing at least one nonvanishing covector.
In `.neg`, every red space must contain the covector of an actual negative vector. -/
def Admissible (m : Mode) (P B : ℕ) (Q : QuadraticForm ℝ V) (X : Finset (Space (Dual V))) : Prop :=
  match m with
  | .witt => P ≤ min (sigPos Q) (sigNeg Q) ∧
      (P < min (sigPos Q) (sigNeg Q) ∨ ∀ U ∈ X, ¬ U ≤ Q.radical.dualAnnihilator)
  | .neg => sigPos Q = P ∧ sigNeg Q = B+1 ∧
      ∀ U ∈ X, ∃ v : V, Q v < 0 ∧ associated Q v ∈ U

def TermClaim (Cn : CanonicalSystem) (m : Mode) (P B e f : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V), Module.finrank ℝ V = P+B+1 →
    ∀ (R : ℕ), 1 ≤ R → ∀ (X : Finset (Space (Dual V))) (Y : Finset (Space V)),
      Good LinearCarrier P e R X → Good (Cn (associated Q)) B f R Y → Admissible m P B Q X →
      ((flags Annihilates X Y).card:ℝ) ≤ C * price (P-e) (B-f) R ε

end Erdos1083.PolarClaims5
