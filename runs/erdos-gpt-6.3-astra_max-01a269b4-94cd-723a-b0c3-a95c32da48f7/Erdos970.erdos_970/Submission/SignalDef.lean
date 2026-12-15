import Submission.ListDef

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Real Finset Filter

def valS (T : ℝ) (c k : ℕ) := (seg (T^c)).filter fun m ↦ Squarefree m ∧ k ≤ (big T m).card

def resp (x : ℝ) (u : ℤ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (p b : ℕ) :=
  ∑ m ∈ S, v m * (w p m * disc x u m p b)

def HTest (a : ℕ) (T P : ℝ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
   ∀ p ∈ block P, ∀ m ∈ S, |w p m| ≤ T^(2*a+2) ∧ (p ∣ m → w p m = 0)

def Signal : Prop := ∀ a k : ℕ, 10 ≤ a → ∀ᶠ b : ℕ in atTop, ∀ c : ℕ, b ≤ c →
  ∀ᶠ T : ℝ in atTop, ∀ P x : ℝ, 1 < P → T^b ≤ P → 2*P^2 ≤ x → x ≤ T^c →
    (∀ p ∈ block P, Real.sqrt (x/p) * T^(a+1) ≤ p) →
    ∃ w : ℕ → ℕ → ℝ, HTest a T P (valS T c k) w ∧
      ∀ u : ℤ, ∀ p ∈ block P, bad a T x u p →
        1/T ≤ resp x u (valS T c k) w (fun m ↦ 1/m) p (u % (p:ℤ)).toNat

def Lifting : Prop := ∀ a k c n : ℕ, 1 ≤ a → Even n → 0 < n → c ≤ k*n →
  ∀ᶠ T : ℝ in atTop, ∀ P x : ℝ, 1 < P → P ≤ T^c →
    ∀ S : Finset ℕ, S ⊆ valS T c k →
    ∀ w : ℕ → ℕ → ℝ, HTest a T P S w →
    ∃ F : Finset (Finset (ℕ × ℕ)), (F.card:ℝ) ≤ exp (T^15) ∧
      (∀ D ∈ F, (D.card:ℝ) ≤ P * T^((2*a+16)*n)) ∧
      ∀ u : ℤ, P/T ≤ (((block P).filter fun p ↦
        1/T ≤ resp x u S w (fun m ↦ 1/m) p (u % (p:ℤ)).toNat).card:ℝ) →
        ∃ D ∈ F, P/T^(2*a+10) ≤ ((certHits P D u).card:ℝ)

end E970.Zip
