import Submission.Graph
/-! Iteration and transfer: common definitions. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate Classical
variable (b : Band)

def localOn (S : Finset b.Pr) (f : b.Res → ℂ) : Prop :=
  ∀ x y : b.Res, (∀ p ∈ S, x p = y p) → f x = f y

def gap (A : ℤ) (H : ℕ) (f : b.Res → ℂ) :=
  (∑ i ∈ range H, f ((A+i:ℤ) : b.Res)) - (H:ℂ) * b.q.c f

def atom (a : ℝ) (f : b.Res → ℂ) : Prop :=
  ∃ (c : b.Pr → ℂ) (g : ∀ p : b.Pr, ZMod p.val → ℂ),
    (∀ p, ‖c p‖ ≤ 1) ∧ (∀ p x, ‖g p x‖ ≤ 1) ∧
    (∀ p, (b.unif p).r (fun x => ‖g p x - c p‖) ≤ a * (p.val : ℝ)⁻¹) ∧
    ∀ x, f x = ∏ p, g p (x p)

def error (L a Y : ℝ) (H j : ℕ) : ℝ :=
  (2*Y+2)^(4*(j+1)) + 2 * H * (a*L)^j / (j.factorial : ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Coef (b : Band) (ι : Type) := b.Labels ι → b.Labels ι → ℕ → ℂ

def jump (rev : Bool) (d : ℕ) : ℤ := if rev then -(d:ℤ) else d
def face (C : b.Coef ι) (rev : Bool) (s z : b.Labels ι) (d : ℕ) :=
  if rev then conj (C z s d) else C s z d

def entry (C : b.Coef ι) (rev : Bool) (s z : b.Labels ι) (d : ℕ) (x : b.Res) :=
  b.face C rev s z d * ((b.mask s x * b.mask z (x+jump rev d) : ℝ) : ℂ)

def hop (C : b.Coef ι) (D : ℕ) (θ : ℝ) (rev : Bool)
    (f : b.Labels ι → b.Res → ℂ) (s : b.Labels ι) (x : b.Res) : ℂ :=
  ∑ z, ∑ d ∈ range D, b.entry C rev s z d x * e (θ * jump rev d) * f z (x+jump rev d)

def vac (z : b.Labels ι) (s : b.Labels ι) (_x : b.Res) : ℂ := if s = z then 1 else 0

def walk (C : b.Coef ι) (D : ℕ) (θ : ℝ) : ℕ → Bool → (b.Labels ι → b.Res → ℂ) → b.Labels ι → b.Res → ℂ
  | 0, _, f => f
  | n+1, rev, f => b.hop C D θ rev (walk C D θ n (!rev) f)

def shop (C : b.Coef ι) (D : ℕ) (rev : Bool)
    (f : b.Labels ι → ℤ → ℂ) (s : b.Labels ι) (t : ℤ) : ℂ :=
  ∑ z, ∑ d ∈ range D, b.entry C rev s z d t * f z (t+jump rev d)

def stroll (C : b.Coef ι) (D : ℕ) : ℕ → Bool → (b.Labels ι → ℤ → ℂ) → b.Labels ι → ℤ → ℂ
  | 0, _, f => f
  | n+1, rev, f => b.shop C D rev (stroll C D n (!rev) f)

def boxed (R : ℕ) (f : b.Labels ι → ℤ → ℂ) := ∀ s t, ↑R < |t| → f s t = 0

def sq (R : ℕ) (f : b.Labels ι → ℤ → ℂ) : ℝ :=
  ∑ s, ∑ t ∈ Icc (-(R:ℤ)) R, ‖f s t‖^2

def test (C : b.Coef ι) (D R : ℕ) (f g : b.Labels ι → ℤ → ℂ) : ℂ :=
  ∑ s, ∑ t ∈ Icc (-(R:ℤ)) R, conj (f s t) * b.shop C D false g s t

end E821.Band
