import Submission.SoftMore
import Submission.Minimize

/-! # The four-variable form and analytic packets -/
noncomputable section
open Filter Finset
namespace E773

abbrev ZZ := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ
abbrev Fn := ℤ → ℂ
abbrev Fam := ℕ → Fn
abbrev Weights := ℕ → ZZ → ℝ

def bs (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)
def box (n : ℕ) : Finset ZZ := bs n ×ˢ bs n
/-- A square annulus in coefficient space. -/
def shell (r : ℕ) : Finset ZZ :=
  (box (2*r)).filter fun p => r ≤ max p.1.natAbs p.2.natAbs ∧ max p.1.natAbs p.2.natAbs < 2*r

def P1 (p a : ZZ) : ℤ := p.1 * a.1 + p.2 * a.2
def P2 (p a : ZZ) : ℤ := p.1 * a.1 - p.2 * a.2
def P3 (p a : ZZ) : ℤ := p.1 * a.2 + p.2 * a.1
def P4 (p a : ZZ) : ℤ := p.1 * a.2 - p.2 * a.1

def pyU (p : ZZ) : ℤ := p.1 ^ 2 + p.2 ^ 2
def pyV (p : ZZ) : ℤ := p.1 ^ 2 - p.2 ^ 2
def pyW (p : ZZ) : ℤ := 2 * p.1 * p.2

theorem Pyth (p a : ZZ) : P1 p a ^ 2 + P4 p a ^ 2 = P2 p a ^ 2 + P3 p a ^ 2 := by
  unfold P1 P2 P3 P4; ring

theorem P1_sq_add_P4_sq (p a : ZZ) : P1 p a ^ 2 + P4 p a ^ 2 = pyU p * pyU a := by
  unfold P1 P4 pyU; ring

/-- Exclude both possible trivial solutions, keeping all the symmetries. -/
def Clean (p a : ZZ) : Prop :=
  P1 p a ^ 2 ≠ P2 p a ^ 2 ∧ P1 p a ^ 2 ≠ P3 p a ^ 2 ∧
  P4 p a ^ 2 ≠ P2 p a ^ 2 ∧ P4 p a ^ 2 ≠ P3 p a ^ 2
instance (p a : ZZ) : Decidable (Clean p a) := by unfold Clean; infer_instance

/-- The additive character, with frequencies in cycles. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

def Supported (n : ℕ) (f : Fn) : Prop := ∀ x : ℤ, x ∉ bs n → f x = 0
def Bounded (b : ℝ) (f : Fn) : Prop := ∀ x : ℤ, ‖f x‖ ≤ b

def cut (n : ℕ) (f : Fn) : Fn := fun x => if x ∈ bs n then f x else 0

def Packet (r n C : ℕ) (K : ℝ) (f : Fn) : Prop :=
  1 ≤ K ∧ ∃ (α β : ℝ) (F : ℝ → ℂ),
    (∀ x, ‖F x‖ ≤ K) ∧
    (∀ x y, ‖F x - F y‖ ≤ K * (r:ℝ)^C * |x-y|) ∧
    f = cut n (fun x => e (α * (x:ℝ)^2 + β * x) * F ((x:ℝ) / n))

def term4 (f₁ f₂ f₃ f₄ : Fn) (p a : ZZ) : ℂ :=
  f₁ (P1 p a) * star (f₂ (P2 p a)) * star (f₃ (P3 p a)) * f₄ (P4 p a)

/-- `T` will be `20 * N / R`. -/
def form4 (r n T : ℕ) (W : ZZ → ℝ) (f₁ f₂ f₃ f₄ : Fn) : ℂ :=
  ((n : ℂ)^2)⁻¹ * ∑ p ∈ shell r, (W p : ℂ) *
    ∑ a ∈ (box T).filter (Clean p), term4 f₁ f₂ f₃ f₄ p a

def full4 (r n T : ℕ) (W : ZZ → ℝ) (f₁ f₂ f₃ f₄ : Fn) : ℂ :=
  ((n : ℂ)^2)⁻¹ * ∑ p ∈ shell r, (W p : ℂ) *
    ∑ a ∈ box T, term4 f₁ f₂ f₃ f₄ p a

def avg (n : ℕ) (f : Fn) : ℂ := (n : ℂ)⁻¹ * ∑ x ∈ bs n, f x
def ft (n : ℕ) (f : Fn) (θ : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ x ∈ bs n, f x * e (-(θ * (x:ℝ)))
def diff (f : Fn) (h : ℤ) : Fn := fun x => f (x+h) * star (f x)
def amb (n : ℕ) (f : Fn) (h : ℤ) (θ : ℝ) : ℂ := ft n (diff f h) θ

/-- A matched pair of large Fourier coefficients of multiplicative differences. -/
def Hit (n K : ℕ) (f g : Fn) (u v t : ℤ) : Prop :=
  ∃ α β : ℝ, 1 ≤ (K:ℝ) * ‖amb n f (u*t) α‖ ∧ 1 ≤ (K:ℝ) * ‖amb n g (v*t) β‖ ∧
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ z : ℤ, (q:ℝ) * ((v:ℝ) * α - u * β) = (z:ℝ)

def HitAt (r m n K : ℕ) (f g : Fn) (a : Triple) : Prop :=
  let p := (a.1, a.2.1)
  let t := a.2.2
  p ∈ box (4*r) ∧ t ∈ bs (2*m) ∧ t ≠ 0 ∧ pyU p ≠ 0 ∧ pyV p ≠ 0 ∧
    Hit n K f g (pyU p) (pyV p) t

def SymWeight (W : ZZ → ℝ) : Prop := ∀ c d : ℤ, W (c,-d) = W (c,d)

variable [Scale]

/-- The side parameter in the (a,b) box. -/
def spanR (i : ℕ) := R i * M i
def extent (i : ℕ) := 20 * spanR i

def L (W : Weights) (f₁ f₂ f₃ f₄ : Fam) (i : ℕ) : ℂ :=
  form4 (R i) (N i) (extent i) (W i) (f₁ i) (f₂ i) (f₃ i) (f₄ i)
def LF (W : Weights) (f₁ f₂ f₃ f₄ : Fam) (i : ℕ) : ℂ :=
  full4 (R i) (N i) (extent i) (W i) (f₁ i) (f₂ i) (f₃ i) (f₄ i)
def pair (f g : Fam) (i : ℕ) : ℂ := Minimize.inn (bs (N i)) (N i) (f i) (g i)
def sqH (f : Fam) : H := val fun i => Minimize.normSq (bs (N i)) (N i) (f i)
def mean (f : Fam) (i : ℕ) : ℂ := avg (N i) (f i)

def BddW (W : Weights) : Prop := ∃ k : ℕ → ℝ, Mild (val k) ∧
  ∀ᶠ i in U, ∀ p ∈ shell (R i), |W i p| ≤ k i

def Supp (f : Fam) : Prop := ∀ᶠ i in U, Supported (N i) (f i)
def Bdd (f : Fam) : Prop := Supp f ∧ ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, Bounded (k i) (f i)
def Ltwo (f : Fam) : Prop := Supp f ∧ Mild (sqH f)

def Pack (C : ℕ) (f : Fam) : Prop := ∃ k : ℕ → ℝ, Mild (val k) ∧
  ∀ᶠ i in U, Packet (R i) (N i) C (k i) (f i)

def Structured (C : ℕ) (f : Fam) : Prop :=
  ∃ (m : ℕ → ℕ) (k : ℕ → ℝ) (p : ℕ → ℕ → Fn) (w : ℕ → ℕ → ℂ),
    Mild (vn m) ∧ Mild (val k) ∧ ∀ᶠ i in U,
    (∀ j ∈ range (m i), Packet (R i) (N i) C (k i) (p i j) ∧ ‖w i j‖ ≤ k i) ∧
    f i = ∑ j ∈ range (m i), w i j • p i j

def Detect (C : ℕ) (f : Fam) : Prop := ∃ p, Pack C p ∧ ¬ Tiny (vc (pair f p))

def Linked (f g : Fam) : Prop := ∃ (S : ℕ → Finset Triple) (K : ℕ → ℕ),
  Mild (vn K) ∧ nH ≪ₛ sz S ∧
  ∀ᶠ i in U, ∀ a ∈ S i, HitAt (R i) (M i) (N i) (K i) (f i) (g i) a

def Deficit (W : Weights) (c : ℝ) (g f : Fam) : H := val fun i =>
  max (c * ‖mean g i‖^2 * ‖mean f i‖^2 - (L W g g f f i).re) 0

/-- Four interfaces for the transfer argument. -/
def Rigidity : Prop := ∀ f g : Fam, Bdd f → Bdd g → Linked f g → Detect 30 f ∧ Detect 30 g

def Extraction (W : Weights) : Prop := ∀ f g h v : Fam, Bdd f → Bdd g → Bdd h → Ltwo v →
  ¬ Tiny (vc (L W f g h v)) → Linked f g ∧ Linked f h

def LastSlot (W : Weights) : Prop := ∀ v f g h : Fam, Ltwo v → Pack 30 f → Pack 30 g → Pack 30 h →
  ¬ Tiny (vc (L W v f g h)) → Detect 500 v

def Inverse (W : Weights) : Prop := ∀ v f g h : Fam, Ltwo v → Bdd f → Bdd g → Bdd h →
  ¬ Tiny (vc (L W v f g h)) → Detect 500 v

def Gram (W : Weights) (c : ℝ) : Prop := ∀ g f : Fam, Structured 500 g → Structured 500 f →
  Tiny (Deficit W c g f)

end E773
