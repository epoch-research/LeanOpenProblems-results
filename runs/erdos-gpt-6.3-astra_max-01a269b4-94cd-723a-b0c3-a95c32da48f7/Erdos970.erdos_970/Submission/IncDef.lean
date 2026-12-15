import Submission.ListDef

/-!
# The incidence step

A compressed witness gives many congruences on a pair `(d,rem a d)`
lying on one of just a few lines modulo each prime. A sufficiently
popular triple lies on an actual line.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc
open Zip Real Finset Filter

/-- The determinant testing collinearity of the three points. -/
def delta (a : ℤ) (i j k : ℕ) : ℤ :=
  (rem a i - rem a j) * ((i:ℤ)-k) - (rem a i - rem a k) * ((i:ℤ)-j)

/-- Popular triple bound. -/
def Popular : Prop := ∀ X P H : ℝ, 2 ≤ X → 1 ≤ H → 1000*H^6*log X ≤ P →
  ∀ a : ℤ, ∀ B : Finset ℕ, B ⊆ seg X → 10*H^6 ≤ B.card →
    ∀ D : Finset (ℕ × ℕ), (D.card:ℝ) ≤ P * H →
      (∀ d ∈ B, P/H ≤ ((certHits P D (shift a d)).card:ℝ)) →
      ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧
        (B.card:ℝ) ≤ 4*H^6 * ((B.filter fun d ↦ delta a i j d = 0).card:ℝ)

/-- Centres are (numerator, denominator); reducing the fraction is not required. -/
abbrev Centre := ℤ × ℕ

def sizeOK (X J : ℝ) (c : Centre) : Prop :=
  0 < c.2 ∧ (c.2:ℝ) ≤ J^14 ∧ |(c.1:ℝ)| ≤ X * J^14

def aligns (a : ℤ) (c : Centre) (d : ℕ) := (d:ℤ) ∣ (c.2:ℤ)*a - c.1
instance (a : ℤ) (c : Centre) (d : ℕ) : Decidable (aligns a c d) := by unfold aligns; infer_instance

def covered (a : ℤ) (F : Finset Centre) (d : ℕ) := ∃ c ∈ F, aligns a c d
instance (a : ℤ) (F : Finset Centre) (d : ℕ) : Decidable (covered a F d) := by
  unfold covered; infer_instance

/-- An integral line containing many points forces a centre of small height. -/
def Line : Prop := ∀ X J : ℝ, 10 ≤ J → J^100 ≤ X →
    ∀ a : ℤ, ∀ B : Finset ℕ, B ⊆ seg X → X/J^11 ≤ B.card →
    ∀ i j : ℕ, i ≠ j → (∀ d ∈ B, delta a i j d = 0) →
    ∃ c : Centre, sizeOK X J c ∧ ∀ d ∈ B, aligns a c d

/-- Many certificates turn into few possible centres. -/
def Alignment : Prop := ∀ X J P H : ℝ, 10 ≤ J → J^100 ≤ X → 1 ≤ H → H ≤ J →
  1000*H^6*log X ≤ P → ∀ a : ℤ, ∀ B : Finset ℕ, B ⊆ seg X →
  ∀ F : Finset (Finset (ℕ × ℕ)), (F.card:ℝ) ≤ J → (∀ D ∈ F, (D.card:ℝ) ≤ P*H) →
  (∀ d ∈ B, ∃ D ∈ F, P/H ≤ ((certHits P D (shift a d)).card:ℝ)) →
  ∃ G : Finset Centre, (G.card:ℝ) ≤ J^12 ∧ (∀ c ∈ G, sizeOK X J c) ∧
    ((B.filter (fun d ↦ ¬ covered a G d)).card:ℝ) ≤ X/J^3

/-- For a fixed second prime s, the first prime must then align with a single centre. -/
def Consistent : Prop := ∀ X J S : ℝ, 10 ≤ J → J^100 ≤ X → log X ≤ J → J^50 ≤ S →
    ∀ a : ℤ, ∀ G : Finset Centre, (G.card:ℝ) ≤ J^12 → (∀ c ∈ G, sizeOK X J c) →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ J^40 ∧
      ∀ s ∈ block S, s ∉ E →
        (∃ r : ℕ, r.Prime ∧ S < r ∧ covered a G (r*s)) →
        ∃ c : Centre, sizeOK X J c ∧ aligns a c s ∧
          ∀ r : ℕ, r.Prime → S < r → covered a G (r*s) → aligns a c r

end E970.Inc
