import Submission.Scales

/-! Building a sequence of moduli with controlled rates of entry and retirement. -/
namespace Erdos66.Clock
open Filter Finset Real
open scoped Topology
noncomputable section

/-- A level is used for an arbitrarily long time before incrementing by 1. -/
def width (u : ℕ) : ℕ := 10^16*u^2

def Shape (q : Scale) (u : ℕ) : Prop := q.β = 1/(u : ℝ) ∧ q.L = width u

def Scales : Prop := ∃ f : ℕ → Scale, Tendsto (fun u ↦ (f u).ε) atTop (𝓝 0) ∧
  ∀ᶠ u in atTop, Shape (f u) u

def period (u : ℕ) : ℕ := width (u+2) + 1
def prio (u i : ℕ) : ℕ := Nat.pair u (i % period u)

def levels (u : ℕ) : Finset ℕ := (range (u+2)).biUnion fun t ↦ (range (period t)).image (Nat.pair t)

def slots (r : ℕ) : ℕ := 10^12 * (r+1)

def budget (K : ℕ → ℕ) (r : ℕ) : ℕ := ∏ j ∈ range (r+1), (2 * K j)

def Gift (f : ℕ → Params) (K : ℕ → ℕ) (r D : ℕ) (A : Design D) : Prop :=
  A.g ≤ K r ∧ ∀ u ≤ r+1, A.Good (f u).η (f u).ρ ∧
    (budget K r : ℝ) * log A.labels.card ≤ (f u).slack/4 * log D

/-- Reserve a design theorem for each priority. -/
structure Stock where
  f : ℕ → Params
  K : ℕ → ℕ
  fee : ℕ → ℝ
  H : ℕ → ℝ
  rate : ℕ → ℝ
  tend : Tendsto (fun u ↦ (f u).ε) atTop (𝓝 0)
  shape : ∀ᶠ u in atTop, Shape (f u).toScale u
  good : ∀ r, 1 ≤ K r
  limit : ∀ u, ∀ r ∈ levels u, budget K r ≤ (f u).G
  rate_lo : ∀ u v, v ≤ u → (f u).γ * 2 ≤ rate v
  rate_hi : ∀ u v, u ≤ v+1 → ((f u).G : ℝ) * rate v ≤ (f u).slack / 8
  many : ∀ u, 1 ≤ H u
  thresholds : ∀ u, ∀ r ∈ levels u, fee r * (10^12 * (u:ℝ)) ≤ H u
  hashes : ∀ u, ((f u).G : ℝ) * 8 ≤ (f u).slack * H u
  produce : ∀ r (X : ℝ), fee r ≤ X → ∀ excl : Finset ℕ, excl.card ≤ slots r →
    ∃ (D : ℕ) (A : Design D), D.Prime ∧ 2 < D ∧ D ∉ excl ∧
      X ≤ log D ∧ log D ≤ 10000*X ∧ Gift f K r D A

def hashes (S : Stock) (u a : ℕ) : ℕ := ⌈exp (S.rate u * a)⌉₊

def Meter (m : ℝ → ℕ) (H : ℕ → ℝ) : Prop :=
  Monotone m ∧ (∀ x, 1 ≤ m x) ∧ Tendsto m atTop atTop ∧
    (∀ᶠ x : ℝ in atTop, H (m x) ≤ x ∧ ((m x : ℕ) : ℝ)^4 ≤ x ∧ m (x*x) ≤ m x + 1)

/-- Total logarithm of all primes already in the archive before slot `i`. -/
def clock (D : ℕ → ℕ) (i : ℕ) := log ((∏ j ∈ range i, D j) : ℕ)

def freq (m : ℝ → ℕ) (D : ℕ → ℕ) (i : ℕ) : ℕ := m (clock D i)

def priority (m : ℝ → ℕ) (D : ℕ → ℕ) (i : ℕ) := prio (freq m D i) i

structure Growth (m : ℝ → ℕ) (D : ℕ → ℕ) : Prop where
  odd : ∀ i, 2 < D i
  grow : ∀ᶠ i : ℕ in atTop, let l := clock D i; let u : ℝ := freq m D i
                            l / (10^12 * u) ≤ log (D i) ∧ log (D i) ≤ l / (10^8 * u)

/-- The lower cutoff is made monotone at the changes of level. -/
def lower (m : ℝ → ℕ) (b : ℕ) : ℝ :=
  (range (b+1)).sup' (by simp) fun a ↦ (a:ℝ) / m a

def upper (m : ℝ → ℕ) (b : ℕ) : ℝ := (b:ℝ) - lower m b / 1000

def pos (D : ℕ → ℕ) (x : ℝ) : ℕ := Nat.findGreatest (fun i ↦ clock D i ≤ x) (⌈2*x⌉₊+1)

def low (m : ℝ → ℕ) (D : ℕ → ℕ) (b : ℕ) := pos D (lower m b)
def high (m : ℝ → ℕ) (D : ℕ → ℕ) (b : ℕ) := pos D (upper m b)
def change (m : ℝ → ℕ) (D : ℕ → ℕ) (b : ℕ) :=
  let i := high m D b
  ⌊4 * (clock D (i+1) - upper m b) - log (D i)⌋₊

structure Timed (B : Book) (m : ℝ → ℕ) : Prop where
  grow : Growth m B.D
  lo : B.lo = low m B.D
  hi : B.hi = high m B.D
  bits : B.bits = change m B.D
  rank : B.rank = priority m B.D

def Locations (B : Book) (m : ℝ → ℕ) (a b : ℕ) : Prop :=
  let u := m b
  (u ≤ m a + 1 ∧ m a ≤ u) ∧
  (∀ i ∈ B.band a b, u ≤ freq m B.D i + 1 ∧ freq m B.D i ≤ u) ∧
  Set.InjOn B.rank (B.band a b) ∧ (∀ i ∈ B.band a b, 0 ≤ log (B.D i) ∧ log (B.D i) ≤ b)

def Geometry : Prop := ∀ {H : ℕ → ℝ} {m : ℝ → ℕ} {B : Book}, Meter m H → Timed B m →
  ∀ᶠ b : ℕ in atTop, ∀ q : Params, Shape q.toScale (m b) → ∀ a, q.Close a b →
    B.Geo q a b ∧ Locations B m a b

structure Constructed (S : Stock) (m : ℝ → ℕ) (B : Book) : Prop extends Timed B m where
  cap : ∀ i, B.cap i = S.K (B.rank i)
  provided : ∀ᶠ i in atTop, Gift S.f S.K (B.rank i) (B.D i) (B.des i)
  hash : ∀ a : ℕ, B.hashes a = hashes S (m a) a

def MakeBook : Prop := ∀ (S : Stock) {m : ℝ → ℕ}, Meter m S.H → ∃ B, Constructed S m B

end
end Erdos66.Clock
