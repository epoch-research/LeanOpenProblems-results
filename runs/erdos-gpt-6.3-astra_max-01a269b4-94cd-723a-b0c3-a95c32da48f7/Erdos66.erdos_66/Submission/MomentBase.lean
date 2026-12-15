import Submission.Aggregate
import Submission.Resample

/-! # Exposing paths in the translation tree

Given a small collection of successful candidates, the next candidate has
already tested some translations. All remaining ones supply independent
factors in the estimate of the next factorial moment.
-/
namespace Erdos66
open Filter Real Finset
noncomputable section

open scoped Classical in
def StepBound {X Ω : Type} (μ : Law Ω) (s : Finset X) (E : X → Ω → Prop)
    (t : ℕ) (A : ℝ) : Prop := ∀ T ⊆ s, T.card < t →
  (∑ x ∈ s \ T, μ.prob (fun ω ↦ (∀ y ∈ T, E y ω) ∧ E x ω)) ≤
    A * μ.prob (fun ω ↦ ∀ y ∈ T, E y ω)

open scoped Classical in
/-- Falling factorial moment inequality. -/
def Falling : Prop := ∀ {X Ω : Type} {μ : Law Ω} {s : Finset X} {E : X → Ω → Prop}
  {t : ℕ} {A H : ℝ}, 0 ≤ A → 0 < H → 2*t ≤ H → StepBound μ s E t A →
  μ.prob (fun ω ↦ H ≤ ((s.filter fun x ↦ E x ω).card : ℝ)) ≤ (2*A/H)^t

namespace Book

variable (B : Book)

def density (I : Finset ℕ) : ℝ := ∏ i ∈ I, ((B.des i).S.card : ℝ) / B.D i

def fresh (b : ℕ) (T : Finset ℤ) (y : ℤ) : Finset ℕ :=
  (B.live b).filter fun i ↦ ∀ z ∈ T, B.node b i y ≠ B.node b i z

def compatible (b : ℕ) (T : Finset ℤ) (σ : Table) (y : ℤ) : Prop :=
  ∀ i ∈ B.active b \ B.fresh b T y, B.passes σ b i y

open scoped Classical in
def StepOK (b : ℕ) (s : Finset ℤ) (t : ℕ) (A : ℝ) : Prop :=
  ∀ T ⊆ s, T.card < t → ∀ σ : Table,
    (∑ y ∈ (s \ T).filter (B.compatible b T σ), B.density (B.fresh b T y)) ≤ A

open scoped Classical in
def survivors (τ : Table) (b : ℕ) (s : Finset ℤ) := s.filter (B.eligible τ b)

def TreeTail : Prop := ∀ {B : Book} {μ : Law Table} {b : ℕ} {s : Finset ℤ}
  {t : ℕ} {A H : ℝ}, μ.Indep (B.nodes b) B.shifts → 0 ≤ A → 0 < H → 2*t ≤ H →
    B.StepOK b s t A → μ.prob (fun τ ↦ H ≤ ((B.survivors τ b s).card : ℝ)) ≤ (2*A/H)^t

open scoped Classical in
/-- Candidates for a pair of masks in two different blocks. We can use
representatives modulo `P a * P b` regardless of the actual archimedean range. -/
def candidates (τ : Table) (a b : ℕ) (n h : ℤ) (l : ℕ) : Finset ℤ :=
  (Ico (0:ℤ) ((B.P a:ℤ)*B.P b)).filter fun y ↦
    B.low b y = l ∧ B.high a (n-y) % B.P b = h ∧ B.eligible τ a (n-y)

def mediumCost (q : Params) (t : ℕ) : ℝ := 2^q.L * (t+1:ℝ)^q.L * q.G

/-- A subexponential (in the local estimates, very small exponential) bound
prior to testing the extra colors. -/
def Scarce (τ : Table) (q : Params) (b : ℕ) : Prop :=
  ∀ a ∈ neighborhood q b, a < b → ∀ n ∈ targets b, ∀ h ∈ Ico (0:ℤ) (B.P b:ℤ),
    ∀ l ∈ range (B.C b),
      ((B.survivors τ b (B.candidates τ a b n h l)).card : ℝ) ≤ exp (q.γ*b/4)

/-- One more independent test per common digit. -/
def Split (τ u : Table) (q : Params) (b k : ℕ) : Prop :=
  ∀ a ∈ neighborhood q b, a < b → ∀ n ∈ targets b, ∀ h ∈ Ico (0:ℤ) (B.P b:ℤ),
    ∀ l ∈ range (B.C b), ∀ i ∈ B.common a b, ∀ s ⊆ B.survivors τ b (B.candidates τ a b n h l),
      (∀ x ∈ s, ∀ y ∈ s, u (B.urn b i x) % B.hashes b = u (B.urn b i y) % B.hashes b) →
      (s.image (fun x : ℤ ↦ (x : ZMod (B.D i)))).card ≤ k

end Book
end
end Erdos66
