import Submission.HarmLaw

/-!
# The sieve tree, in logarithmic coordinates

`t` is the logarithm of the residual interval length, `z` the cutoff in
the prime variables, `b` is true on even nodes. At an even node we require
`z` not to exceed the square root of the residual length. Thus an odd parent
has an extra restriction on its children. The omitted nodes have a parity
reference count bounded by two.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

structure Live (b : Bool) (t : ℝ) (z : ℕ) : Prop where
  hz : 2 ≤ z
  hu : log z ≤ t
  he : b = true → 2 * log z ≤ t

def kids (b : Bool) (t : ℝ) (z : ℕ) : Finset ℕ :=
  (Nat.primesBelow z).filter (fun p : ℕ ↦ b = true ∨ 3 * log p ≤ t)

@[simp] lemma mem_kids {b : Bool} {t : ℝ} {p z : ℕ} :
    p ∈ kids b t z ↔ p < z ∧ p.Prime ∧ (b = true ∨ 3 * log p ≤ t) := by
  simp only [kids, mem_filter, Nat.mem_primesBelow, and_assoc]

namespace Live
variable {b : Bool} {t : ℝ} {p z : ℕ} (h : Live b t z)
include h
lemma log_pos : 0 < log z := Real.log_pos (by exact_mod_cast Nat.lt_of_succ_le h.hz)
lemma pos : 0 < t := h.log_pos.trans_le h.hu

lemma child_half (hp : p ∈ kids b t z) : t/2 ≤ t - log p := by
  obtain ⟨hpz, hp, hb⟩ := mem_kids.mp hp
  have hl := log_lt_log (Nat.cast_pos (α := ℝ) |>.mpr hp.pos) (Nat.cast_lt.mpr hpz)
  rcases hb with hb | hb
  · linarith [h.he hb]
  · linarith [h.pos]

lemma child (hp : p ∈ kids b t z) : Live (!b) (t - log p) p := by
  obtain ⟨_, hp', hb⟩ := mem_kids.mp hp
  refine ⟨hp'.two_le, by linarith [h.child_half hp], fun h' ↦ ?_⟩
  rcases hb with hb | hb
  · simp [hb] at h'
  · linarith
end Live

abbrev Test := Bool → ℝ → ℕ → ℝ

def up (W : Test) (b : Bool) (t : ℝ) (z : ℕ) : ℝ :=
  ∑ p ∈ kids b t z, W (!b) (t - log p) p / p

def powW (k : ℕ) : Test := fun _ t z ↦ (log z / t)^k / t^2

def hg (f g : ℝ → ℝ) (b : Bool) : ℝ → ℝ := if b then f else g

def lawW (f g : ℝ → ℝ) : Test := fun b t z ↦ hg f g b (t/log z) / t^2

/-- Logarithmic weighted prime sum against a monotone function. -/
def MonoMert : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    ∀ F : ℝ → ℝ, ContinuousOn F (Set.Icc a b) → MonotoneOn F (Set.Icc a b) → 0 ≤ F a →
      |(∑ p ∈ pr (exp a) (exp b), (log p / (p:ℝ)) * F (log p)) -
        (∫ v in a..b, F v)| ≤ C * F b

def cap (b : Bool) (t : ℝ) := if b then t/2 else t/3

def kernel (f g : ℝ → ℝ) (b : Bool) (t v : ℝ) :=
  (hg f g (!b) (t/v-1) / (t-v)^2) / v

/-- Integral equation for the harmonic functions on a dyadic piece. -/
def BlockInt (f g : ℝ → ℝ) : Prop := ∀ b : Bool, ∀ t u : ℝ, 0 < u → u ≤ cap b t →
    (∫ v in (u/2)..u, kernel f g b t v) =
      hg f g b (t/u) / t^2 - hg f g b (t/(u/2)) / t^2

/-- Approximation on a dyadic piece. -/
def BlockApprox (f g : ℝ → ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ b : Bool, ∀ t u : ℝ, 0 < u → u ≤ cap b t →
      |(∑ p ∈ pr (exp (u/2)) (exp u), lawW f g (!b) (t-log p) p / p) -
        (∫ v in (u/2)..u, kernel f g b t v)| ≤ C * (u/t)^k / t^3

/-- The one-step error in the continuum approximation. -/
def Approx (f g : ℝ → ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (b : Bool) (t : ℝ) (z : ℕ), Live b t z → 2 ≤ t →
      |up (lawW f g) b t z - lawW f g b t z| ≤ C * powW k b t z / t

def PowSmall : Prop := ∃ k : ℕ, 1 ≤ k ∧ ∃ a K : ℝ, 0 < a ∧ a ≤ 0.1 ∧ 1 ≤ K ∧
    ∀ (b : Bool) (t : ℝ) (z : ℕ), Live b t z →
      up (powW k) b t z ≤ K * powW k b t z ∧
      (log z ≤ a*t → up (powW k) b t z ≤ powW k b t z / 4)

def PrimeMass : Prop := ∀ a b : ℝ, 0 < a → a < b → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ t : ℝ in atTop, c ≤ ∑ p ∈ pr (exp (a*t)) (exp (b*t)), 1/(p:ℝ)

def flow (W : Test) (b : Bool) (t : ℝ) (z : ℕ) :=
  ∑ p ∈ kids b t z, (log p / t) * (W (!b) (t - log p) p / p)

/-- Two near-invariant weights, with a strictly positive combined drift. -/
structure Drift (k : ℕ) (W : Test) (δ K : ℝ) : Prop where
  hk : 1 ≤ k
  hδ : 0 < δ
  hK : 10 ≤ K
  bound : ∀ b t z, Live b t z → 0 ≤ W b t z ∧ W b t z ≤ K * powW k b t z
  small : ∀ b t z, Live b t z → log z ≤ t/K → W b t z ≤ δ/4 * powW k b t z
  large : ∀ t z, Live true t z → t/10 ≤ log z → 1/(K*t^2) ≤ W true t z
  error : ∀ b t z, Live b t z → K ≤ t →
    |up W b t z - W b t z| ≤ K * powW k b t z / t
  saving : ∀ b t z, Live b t z → K ≤ t →
    δ/2 * powW k b t z ≤ flow W b t z + δ * (powW k b t z - 2*up (powW k) b t z)

/-- A superharmonic potential controlling accumulated errors. -/
def Charge : Prop := ∃ (k : ℕ) (U : Test) (K : ℝ), 1 ≤ k ∧ 10 ≤ K ∧
  ∀ b t z, Live b t z → K ≤ t →
    powW k b t z ≤ U b t z ∧ U b t z ≤ K * log t / t^2 ∧
    up U b t z + powW k b t z ≤ U b t z

/-- A subharmonic potential transferring a gain across many scales. -/
def Guide : Prop := ∃ C : ℝ, 10 ≤ C ∧ ∀ T : ℝ, C ≤ T → ∃ V : Test,
  ∀ b t z, Live b t z → T/2 ≤ t →
    V b t z ≤ C/t^2 ∧
    (T ≤ t → V b t z ≤ up V b t z) ∧
    (t ≤ T → log z ≤ t/C → V b t z ≤ 0) ∧
    (b = true → C*T ≤ t → t/10 ≤ log z → 1/(C*t^2) ≤ V b t z)

end E970.Tree
