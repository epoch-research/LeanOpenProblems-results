import Submission.AvLocal

/-! # Decomposition of the conditional second moment by active modulus -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l : ℕ}

def mods (P : Finset ℕ) (Q : ℕ) := P.powerset.filter fun D => D.Nonempty ∧ md D ≤ Q

def kernel (M : ℕ → Label k → Label k → ℝ) (P : Finset ℕ) (T : ℕ) (a b : Pick k) : ℝ :=
  (((Icc 1 T).filter fun t => (md (both P a b)).Coprime t).card : ℝ) / T *
    ∏ p ∈ P, M p (a p) (b p)

def drift (M : ℕ → Label k → Label k → ℝ) (Z : ℕ → Label k → Label k → ℕ → ℝ)
    (P : Finset ℕ) (T : ℕ) (a b : Pick k) (D : Finset ℕ) (m : ℕ) : ℝ :=
  if D ⊆ both P a b then (∏ p ∈ both P a b \ D, M p (a p) (b p)) *
    timed (both P a b) D T (fun p => Z p (a p) (b p)) m else 0

def bill (M : ℕ → Label k → Label k → ℝ) (P : Finset ℕ) (a b : Pick k) (D : Finset ℕ) : ℝ :=
  if D ⊆ both P a b then 4^D.card *
    ∏ p ∈ both P a b \ D, (M p (a p) (b p) * (1 + 1/sqrt p)) else 0

def budget (k : ℕ) := 4 * (k+1)^2

def delta (x : Chart k) (P : Finset ℕ) (z : ℕ) (W : ℕ → ℕ) (R T : ℕ) (r s : Levels k l) (j : Fin k)
    (D : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ a ∈ cut P k R, ∑ b ∈ cut P k R,
    drift (condM x z W r s j) (difM x z W r s j) P T a b D m

def expense (x : Chart k) (P : Finset ℕ) (z : ℕ) (W : ℕ → ℕ) (R : ℕ) (r s : Levels k l) (j : Fin k)
    (D : Finset ℕ) : ℝ :=
  ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, bill (condM x z W r s j) P a b D

def mass (x : Chart k) (P : Finset ℕ) (z : ℕ) (W : ℕ → ℕ) (R T : ℕ) (r s : Levels k l) (j : Fin k) : ℝ :=
  ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, kernel (condM x z W r s j) P T a b

def worth (w X : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => (primorial w).Coprime n), f n

def gainSum (V X : ℕ) (W : ℕ → ℕ) (T : ℕ) (j : Fin k) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ (Ioc V X).filter Nat.Prime, log m * ((∑ t ∈ Icc 1 T, f (m-W j.val*t) t) / T)

end Erdos5.Av
