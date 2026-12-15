import Submission.HighDef

/-! # Compressing the list of exceptional classes

A certificate at length x is a small collection of pairs (p,b). It means that
many of the distinguished residues modulo primes in a given block belong to the
collection. The number of possible certificates is small compared with the
number of longer progressions in which the test will be used.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Real Finset Filter

/-- Large factors (each of these will be sampled). -/
def big (T : ℝ) (m : ℕ) := m.primeFactors.filter (fun q : ℕ ↦ T^10 < (q:ℝ))

/-- The bound required of a sparse nonnegative weight. -/
def Sparse (T : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : Prop :=
  (∀ m ∈ S, 0 ≤ v m) ∧ ∀ B : Finset ℕ,
    ∑ m ∈ S with B ⊆ big T m, v m ≤ T / T^(10 * B.card)

/-- The reciprocal moments of a randomly sampled subset of the primes. -/
def Sampling : Prop := ∀ c a : ℕ, ∀ᶠ T : ℝ in atTop,
  ∀ S : Finset ℕ, S ⊆ seg (T^c) → (∀ m ∈ S, Squarefree m) →
    ∃ v : ℕ → ℕ → ℝ,
      (∀ d : ℕ, Sparse T S (v d) ∧ ∀ m ∈ S, v d m ≠ 0 → m ∣ d) ∧
      ∀ F : ℕ → ℝ, (∀ m ∈ S, |F m| ≤ T^a) →
        1/T ≤ ∑ m ∈ S, F m / m →
        ∃ d ∈ seg (exp (T^13)), 1/T^2 ≤ ∑ m ∈ S, v d m * F m

/-- Indices (m,h) for Fourier analysis in each small prime. -/
def terms (S : Finset ℕ) (P : ℝ) : Finset (ℕ × ℤ) :=
  S ×ˢ ((Icc (-(⌊2*P⌋₊:ℤ)) (⌊2*P⌋₊:ℤ)).erase 0)

def freq (i : ℕ × ℤ) : ℚ := i.2 / (i.1 : ℚ)
def wt (v : ℕ → ℝ) (i : ℕ × ℤ) : ℝ := v i.1 / (i.2.natAbs:ℝ)

def tuple (I : Finset (ℕ × ℤ)) (n : ℕ) := Fintype.piFinset (fun _ : Fin n ↦ I)

/-- Power moments: cancellation of the rational frequency in the rationals. -/
def Diag : Prop := ∀ c k n : ℕ, ∀ᶠ T : ℝ in atTop,
  ∀ P : ℝ, 1 < P → P ≤ T^c → ∀ S : Finset ℕ, S ⊆ seg (T^c) →
    (∀ m ∈ S, k ≤ (big T m).card) → ∀ v : ℕ → ℝ, Sparse T S v →
      ∑ f ∈ tuple (terms S P) n with (∑ i, freq (f i)) = 0, ∏ i, wt v (f i) ≤
        (T^5 / T^k)^n

/-- Discrepancy of an individual small arithmetic progression modulo p. -/
def disc (x : ℝ) (u : ℤ) (m p b : ℕ) : ℝ :=
  (((seg x).filter fun n : ℕ ↦ (m:ℤ) ∣ (n:ℤ)-u ∧ n % p = b).card:ℝ) - countMod x u m / p

def ph (p b : ℕ) (i : ℕ × ℤ) : ℂ :=
  if hp : p = 0 then 0 else
  letI : NeZero p := ⟨hp⟩
  ZMod.stdAddChar ((i.2 : ZMod p) * (i.1 : ZMod p)⁻¹ * (b:ZMod p))

/-- Fourier expansion of the centered interval. -/
def FDisc : Prop := ∀ (x : ℝ) (u : ℤ) (m p : ℕ), p.Prime → 0 < m → ¬ p ∣ m →
  (∀ b : ℕ, b < p → |disc x u m p b| ≤ 1) ∧
    ∀ P : ℝ, p ∈ block P → ∃ w : ℤ → ℂ, (∀ h : ℤ, ‖w h‖ ≤ 2 / (h.natAbs : ℝ)) ∧
      ∀ b : ℕ, b < p → (disc x u m p b:ℂ) =
        ∑ h ∈ (Icc (-(⌊2*P⌋₊:ℤ)) (⌊2*P⌋₊:ℤ)).erase 0,
          w h * ph p b (m,h)

/-- Combined moment estimate. -/
def Moments : Prop := ∀ c k n : ℕ, Even n → 0 < n → c ≤ k*n →
  ∀ᶠ T : ℝ in atTop,
  ∀ P : ℝ, 1 < P → P ≤ T^c → ∀ S : Finset ℕ, S ⊆ seg (T^c) →
    (∀ m ∈ S, k ≤ (big T m).card) → ∀ v : ℕ → ℝ, Sparse T S v →
    ∀ w : ℕ → (ℕ × ℤ) → ℂ,
      (∀ p ∈ block P, ∀ i ∈ terms S P, ‖w p i‖ ≤ wt v i ∧ (p ∣ i.1 → w p i = 0)) →
      (∀ p ∈ block P, ∀ b ∈ range p, (∑ i ∈ terms S P, w p i * ph p b i).im = 0) →
        ∑ p ∈ block P, ∑ b ∈ range p, ‖∑ i ∈ terms S P, w p i * ph p b i‖^n ≤
          P * T^(8*n)

def bad (a : ℕ) (T x : ℝ) (u : ℤ) (p : ℕ) : Prop :=
  let y := x / p; y/(log y/2 + a*log T/4) < col x u p p

instance (a : ℕ) (T x : ℝ) (u : ℤ) (p : ℕ) : Decidable (bad a T x u p) := by
  unfold bad; infer_instance

def certHits (P : ℝ) (D : Finset (ℕ × ℕ)) (u : ℤ) : Finset ℕ :=
  (block P).filter (fun p ↦ (p,(u % (p:ℤ)).toNat) ∈ D)

/-- The short list theorem to be applied to many long progressions. -/
def Compression : Prop := ∀ a C : ℕ, 10 ≤ a → 1 ≤ C → ∀ᶠ b : ℕ in atTop,
  ∀ᶠ T : ℝ in atTop, ∀ P x : ℝ, 1 < P → T^b ≤ P → 2*P^2 ≤ x → x ≤ T^(C*b) →
    (∀ p ∈ block P, Real.sqrt (x/p) * T^(a+1) ≤ p) →
    ∃ F : Finset (Finset (ℕ × ℕ)), (F.card:ℝ) ≤ exp (T^15) ∧
      (∀ D ∈ F, (D.card:ℝ) ≤ P * T^(b/100)) ∧
      ∀ u : ℤ, P / T ≤ (((block P).filter (bad a T x u)).card:ℝ) →
        ∃ D ∈ F, P / T^(b/100) ≤ ((certHits P D u).card:ℝ)

end E970.Zip
