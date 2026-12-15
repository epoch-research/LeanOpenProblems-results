import Submission.AvDenom

/-! # An extra sieve at the unmarked positions -/

open Real Finset
noncomputable section
namespace Erdos5.Av

variable {k l : ℕ}

def sing (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹

def star (k : ℕ) (W : ℕ → ℕ) (t h : ℕ) : ℝ :=
  sing h * ∏ i : Fin k, sing (Nat.dist h (W i.val * t))

def fresh (P : Finset ℕ) (k : ℕ) (W : ℕ → ℕ) (t h : ℕ) :=
  P.filter fun p => ∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]

def skips (k : ℕ) (W : ℕ → ℕ) (t L : ℕ) :=
  (Icc 1 L).filter fun h => ∀ i : Fin k, h ≠ W i.val * t

def trial (F : Finset ℕ) (R : ℕ) := F.powerset.filter fun A => md A ≤ R

def massY (F : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ A ∈ trial F R, ∏ p ∈ A, 1 / ((p:ℝ)-1)

def probe (p h n : ℕ) : ℝ := if p ∣ n+h then -1 else 1 / ((p:ℝ)-1)

def polyY (F : Finset ℕ) (R h n : ℕ) : ℝ :=
  ∑ A ∈ trial F R, ∏ p ∈ A, probe p h n

def fullY (F : Finset ℕ) : ℝ := ∏ p ∈ F, (1 + 1 / ((p:ℝ)-1))

def cell (x : Chart k) (z t h : ℕ) (r s : Levels k l) (p : ℕ) (a b : Label k) (d e : Bool) (n : ℕ) :=
  place x z r p a n t * place x z s p b n t *
    ((if d then probe p h n else 1) * (if e then probe p h n else 1))

def cellAvg (x : Chart k) (z t h : ℕ) (r s : Levels k l) (p : ℕ) (a b : Label k) (d e : Bool) : ℝ :=
  |∑ n ∈ range p, cell x z t h r s p a b d e n| / p

def cells (x : Chart k) (F : Finset ℕ) (z t h : ℕ) (r s : Levels k l) (p : ℕ) (a b : Label k) : ℝ :=
  if p ∈ F then ∑ d, ∑ e, cellAvg x z t h r s p a b d e else cellAvg x z t h r s p a b false false

def watch (w X h : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => (primorial w).Coprime n ∧ (primorial w).Coprime (n+h)), g n

def scene (w X V : ℕ) := (Ioc V X).filter (fun n => (primorial w).Coprime n)

def event (w X V h : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (scene w X V).filter (fun n => (n+h).Prime), g n

end Erdos5.Av
