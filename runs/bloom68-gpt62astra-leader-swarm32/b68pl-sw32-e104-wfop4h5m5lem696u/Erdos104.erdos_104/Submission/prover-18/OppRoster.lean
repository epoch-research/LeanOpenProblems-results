import Submission.FixedSpokes
import Submission.PolarScoreCells

/-! # A uniform quota for original marks near opposite poles

The line, group and scalar predicates concern only the labels. Their
thresholds are independent of the choice of a coordinate frame.
-/
namespace Erdos104.OppRoster
open FixedSpokes PolarIntersection PolarScores Finset
attribute [local instance] Classical.decEq Classical.propDecidable
universe i a b c u g

variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (a : I → A) (b : I → B) (c : I → C)

def Mark (r o w : F) (X Y Z Q : F × F) : Prop :=
  Hit X Q ∧ Hit Y Q ∧ Hit Z Q ∧ v (X.1-Q.1)<1 ∧ v (Q.1-o)<1 ∧ v (Q.2-w)<1 ∧
  v (Y.1-r)<1 ∧ v (Z.1-(2*o-r))<1

def Lines (S : Finset I) : Prop := ∃ (q : I → F × F) (u : B → v.integer) (t : C → v.integer),
  Set.InjOn q (S : Set I) ∧
  (∀ e∈S,∀f∈S,e≠f → a e=a f → v ((q e).1-(q f).1)<v ((q e).2-(q f).2)) ∧
  (∀ e∈S,∀f∈S,e≠f → b e=b f → v (((q e).2-(q f).2)-(u (b e):F)*((q e).1-(q f).1))<v ((q e).1-(q f).1)) ∧
  (∀ e∈S,∀f∈S,e≠f → c e=c f → v (((q e).2-(q f).2)-(t (c e):F)*((q e).1-(q f).1))<v ((q e).1-(q f).1)) ∧
  ∀ e∈S, IsLocalRing.residue v.integer (u (b e)) ≠ IsLocalRing.residue v.integer (t (c e))

def Tags (S : Finset I) (Γ : Type*) [CommGroupWithZero Γ] : Prop :=
  ∃ (x : A → Additive Γˣ) (y : B → Additive Γˣ) (z : C → Additive Γˣ),
    Set.InjOn x (S.image a) ∧ Set.InjOn y (S.image b) ∧ Set.InjOn z (S.image c) ∧
    ∀ e∈S, x (a e)+y (b e)+z (c e)=0

def Scalar (T : ℕ) (S : Finset I) :=
  ∃ level : A → Residue v, Nonempty (ScalarRoster S b c a level T)

def Bound (M : Finset I) (test : Finset I → Prop) (j N : ℕ) := ∀ S⊆M, test S →
  ∀ n≥N, width S a b c≤n → j*S.card≤n^2

structure Tests (M : Finset I) (tV tG : ℕ → ℕ) (tS : ℕ → ℕ → ℕ) : Prop where
  lines : ∀j, Bound a b c M (Lines v a b c) j (tV j)
  group : ∀j, Bound a b c M (fun S => Tags a b c S Γ) j (tG j)
  scalar : ∀T j, Bound a b c M (Scalar v a b c T) j (tS T j)

/-- The cutoff comes before all six types, the true submask, and its pole lifts. -/
def Quota (k : ℕ) (tV tG : ℕ → ℕ) (tS : ℕ → ℕ → ℕ) : Prop := ∀ j : ℕ, ∃ N : ℕ,
  ∀ {I : Type i} {A : Type a} {B : Type b} {C : Type c} {F : Type u} {Γ : Type g}
    [Field F] [LinearOrderedCommGroupWithZero Γ] [IsAlgClosed F] (v : Valuation F Γ)
    [CharZero (Residue v)] (M : Finset I) (a : I → A) (b : I → B) (c : I → C)
    (x : A → F × F) (y : B → F × F) (z : C → F × F) (q : I → F × F) (r o w : F),
    v (r-o)=1 → (∀e∈M, Mark v r o w (x (a e)) (y (b e)) (z (c e)) (q e)) → Set.InjOn q ↑M →
    Cap M a b k → Cap M b c k → Cap M c a k → Tests v a b c M tV tG tS →
    ∀ n≥N, width M a b c≤n → j*M.card≤n^2

end Erdos104.OppRoster
