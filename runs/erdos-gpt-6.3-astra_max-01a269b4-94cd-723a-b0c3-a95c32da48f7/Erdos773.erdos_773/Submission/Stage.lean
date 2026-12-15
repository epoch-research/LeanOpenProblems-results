import Submission.Basic

/-! # Interfaces: substantial sums and small-list rigidity -/
noncomputable section
open Filter Finset
namespace E773

/-- The geometric conditions used when imposing a rational rotation. -/
def Good (r k : ℕ) (p : ZZ) : Prop :=
  p ∈ shell r ∧ p.1.gcd p.2 ≤ k ∧
    (r:ℤ)^2 ≤ k * |pyV p| ∧ (r:ℤ)^2 ≤ k * |pyW p|

def raw (T : ℕ) (p : ZZ) (f g h v : Fn) : ℂ :=
  ∑ a ∈ box T, term4 f g h v p a

variable [Scale]

def Hot (f g h v : Fam) : Prop :=
  ∃ (S : ℕ → Finset ZZ) (K : ℕ → ℕ), Mild (vn K) ∧ qH ≪ₛ sz S ∧
  ∀ᶠ i in U, ∀ p ∈ S i, Good (R i) (K i) p ∧
    (spanR i : ℝ)^2 ≤ K i * ‖raw (extent i) p (f i) (g i) (h i) (v i)‖

abbrev Tor := UnitAddCircle
abbrev TF := ℕ → ℤ → Tor
abbrev Dom := ℕ → Finset ℤ

def Listed (E : H) (s : Dom) (F : TF) : Prop :=
  ∃ (B : ℕ → ℝ) (A : ℕ → Finset Tor), val B ≪ₛ E ∧ Mild (sz A) ∧
    ∀ᶠ i in U, ∀ x ∈ s i, ∃ a ∈ A i, ‖F i x - a‖ ≤ B i

def Flat (F : TF) : Prop := ∃ A : ℕ → Finset Tor, Mild (sz A) ∧
    ∀ᶠ i in U, ∀ x y : ℤ, F i (x+y) - F i x - F i y ∈ A i

def Lin (E : H) (s : Dom) (F : TF) : Prop :=
  ∃ γ : ℕ → Tor, Listed E s (fun i x => F i x - x • γ i)

def bN (i : ℕ) := bs (2*N i)
def bM (i : ℕ) := bs (M i)

def NearAmb (f : Fam) (F : TF) : Prop := ∃ (S : Dom) (K : ℕ → ℝ),
  nH ≪ₛ sz S ∧ Mild (val K) ∧ ∀ᶠ i in U, ∀ h ∈ S i, h ∈ bN i ∧
    ∃ α : ℝ, 1 ≤ K i * ‖amb (N i) (f i) h α‖ ∧
      ‖(α : Tor) - F i h‖ ≤ K i / N i

/-- Relation, uniformly with small lists for a dense set of coefficient pairs. -/
def TRel (F G : TF) : Prop :=
  ∃ (S : ℕ → Finset ZZ) (K : ℕ → ℝ), qH ≪ₛ sz S ∧ Mild (val K) ∧
    ∀ᶠ i in U, ∀ p ∈ S i, p ∈ box (4*R i) ∧ ∃ A : Finset Tor,
      (A.card : ℝ) ≤ K i ∧ ∀ t ∈ bM i, ∃ a ∈ A,
        ‖(pyV p • F i (pyU p*t) - pyU p • G i (pyV p*t)) - a‖ ≤ K i * Q i / N i

/-- Dilations by a dense subset of the scale Q. -/
def Dilates (I : TF) : Prop :=
  ∃ (S : Dom) (K : ℕ → ℝ), qH ≪ₛ sz S ∧ Mild (val K) ∧
    ∀ᶠ i in U, ∀ s ∈ S i, 0 < s ∧ s ≤ (Q i : ℤ) ∧ ∃ A : Finset Tor,
      (A.card : ℝ) ≤ K i ∧ ∀ t ∈ bM i, ∃ a ∈ A,
        ‖(I i (s*t) - s • I i t) - a‖ ≤ K i * Q i / N i

end E773
