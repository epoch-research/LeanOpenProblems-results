import FormalConjecturesUtil

/-! Radix observations for the modular avoiding palette. -/

namespace Erdos138Construction

set_option autoImplicit false

/-- A fitted progression, using the interval `[0,N)`. -/
def Fits (N k a d : ℕ) : Prop := 0 < d ∧ a + (k - 1) * d < N

structure Data where
  k : ℕ
  m : ℕ
  M : ℕ
  R : ℕ

def Data.B (p : Data) : ℕ := p.M * p.R
def Data.N (p : Data) : ℕ := p.B ^ p.m

def Data.F (p : Data) (i n : ℕ) : ℤ := (n / p.B ^ i : ℕ)
def Data.L (p : Data) (i n : ℕ) : ℤ := p.F i n % (p.M : ℤ)
def Data.low (p : Data) (n : ℕ) : Fin p.m → ℤ := fun i => p.L i.val n

def Data.G (p : Data) (Q i n : ℕ) : ℤ :=
  p.F i n - (p.B % Q : ℕ) * p.F (i + 1) n

def Data.X (p : Data) (Q i n : ℕ) : ℤ := p.G Q i n % ((p.M : ℤ) * Q)

def Data.guard (p : Data) (Q n : ℕ) : ℤ :=
  (∑ i : Fin p.m, ((p.k : ℤ) - 1) ^ i.val *
    (p.G Q i.val n / ((p.M : ℤ) * Q))) % (((p.k : ℤ) - 1) ^ p.m)

def Data.bin (p : Data) (Q n : ℕ) : ℤ :=
  ((p.k : ℤ) * (∑ i : Fin p.m, (p.X Q i.val n) ^ 2) / (p.M : ℤ)^2) %
    ((p.k : ℤ) * Q)

def Data.obs (p : Data) (Q n : ℕ) : ℤ × ℤ := (p.guard Q n, p.bin Q n)

def Data.label (p : Data) {s : ℕ} (Q : Fin s → ℕ) (n : ℕ) :
    (Fin p.m → ℤ) × (Fin s → ℤ × ℤ) := (p.low n, fun j => p.obs (Q j) n)

/-- Data specifying the low word: starting residues, slope residues and carries. -/
def Data.datum (p : Data) (a d : ℕ) :
    (Fin p.m → ℤ) × (Fin p.m → ℤ) × (Fin p.m → Fin p.k → ℤ) :=
  (p.low a, p.low d,
    fun i t => (((a % p.B ^ i.val + t.val * (d % p.B ^ i.val)) / p.B ^ i.val : ℕ) : ℤ))

def Data.Collides (p : Data) (a d : ℕ) : Prop :=
  ¬ Function.Injective (fun t : Fin p.k => p.low (a + t.val*d))

def Data.LowBound (p : Data) : ℕ := p.k * p.M^p.m * (p.k+1)^(50*p.m)

def Data.ObsBound (p : Data) (Q : ℕ) : ℕ :=
  (p.k+1)^(100*(p.m+1)) * (p.M*Q+1)^10

def Data.Bound (p : Data) {s : ℕ} (Q : Fin s → ℕ) : ℕ :=
  p.LowBound * ∏ j, p.ObsBound (Q j)

structure Data.Valid (p : Data) {s : ℕ} (Q : Fin s → ℕ) : Prop where
  hk : 32 ≤ p.k
  hk8 : 8 ∣ p.k
  hm : 0 < p.m
  hM : 2*p.k < p.M
  hR : 2 ≤ p.R
  hQ : ∀ j, 2 ≤ Q j
  hcop : Pairwise (fun i j => Nat.Coprime (Q i) (Q j))
  hsmall : ∀ j, 2*p.m*p.k^3*(Q j)^2 < p.M
  hprod : p.m*p.k^3*p.R^2 < ∏ j, Q j
  hcount : p.Bound Q ≤ 2^(p.k/8)

noncomputable def affineCode {h d : ℕ}
    (a : Fin h → Fin d → ℝ) (b : Fin h → ℝ) (x : Fin d → ℝ) : Fin h → Bool :=
  fun j => decide (0 ≤ b j + ∑ i, a j i * x i)

/-- The finite affine sign-pattern estimate used in the dictionary. -/
def AffineCounting : Prop := ∀ {α : Type} {h d : ℕ} [DecidableEq α]
    (S : Finset α) (a : Fin h → Fin d → ℝ) (b : Fin h → ℝ) (x : α → Fin d → ℝ),
  (S.image (fun u => affineCode a b (x u))).card ≤ (h+1)^(2*d+2)

end Erdos138Construction
