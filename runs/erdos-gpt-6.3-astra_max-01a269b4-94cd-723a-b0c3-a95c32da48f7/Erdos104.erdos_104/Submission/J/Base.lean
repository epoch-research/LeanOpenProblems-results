import Submission.I.Seed

/-! Rigidity of a field of velocities with prescribed directional second derivatives. -/
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι]

abbrev raw (s : ℝ) (p : Pt) := p.1 - s*p.2
abbrev dir (m : ℝ) : Pt := (1,m)
abbrev den (s m : ℝ) := 1-s*m
abbrev FieldV (ι : Type) := Pt → Vec ι
abbrev Hess (ι : Type) := Pt →L[ℝ] Pt →L[ℝ] Vec ι
abbrev DD (t : FieldV ι) := fderiv ℝ (fderiv ℝ t)
abbrev D₁ (t : FieldV ι) := fderiv ℝ t

/-- A directional symbol of degree at most two in the raw abscissa. -/
structure Tune where
  c : R → ℝ → ℝ
  d : R → ℝ → ℝ
  e : R → ℝ → ℝ

def second (s : ℝ) (t : Tune) (j : R) (m : ℝ) (p : Pt) :=
  t.c j m + t.d j m * raw s p + t.e j m * raw s p ^ 2

def centralDiff (s : ℝ) (t : Tune) (j : R) (m : ℝ) (p : Pt) (u : ℝ) :=
  u^2 * second s t j m p + u^4 * (t.e j m * den s m ^ 2 / 6)

def Allowed (s : ℝ) (m : ι) (S : Set (TrioV ι)) (t : Tune) : Prop :=
  (∃ q : ℝ, 0 < q ∧ ∀ x ∈ S, ∀ j : R, ∀ p : Pt,
    (second s t j (x j m) p)^2 = ((den s (x j m))^2 + (q * x j m)^2)^3) ∨
  ((∀ x ∈ S, ∀ j : R, ∀ p : Pt, (second s t j (x j m) p)^2 = (den s (x j m))^6) ∧
    (∀ x ∈ S, ∀ p : Pt, ∃ i j, den s (x i m) ≠ 0 ∧ den s (x j m) ≠ 0 ∧
      second s t i (x i m) p = (den s (x i m))^3 ∧
      second s t j (x j m) p = -(den s (x j m))^3)) ∨
  (∃ A B C : ℝ, (A ≠ 0 ∨ (B = 0 ∧ C ≠ 0)) ∧ ∀ x ∈ S, ∀ j : R, ∀ p : Pt,
    let u := x j m; let d := den s u
    d ≠ 0 → d * second s t j u p = A*u^4 + B*u^3*d*raw s p + C*u^2*d^2*raw s p^2)

abbrev pencil (u v : Vec ι) (p : Pt) : Vec ι := p.1 • u + p.2 • v

def Forms (m : ι) (x : TrioV ι) (u v : Vec ι) : Prop :=
  ∀ j, x j = pencil u v (dir (x j m))

def Symbol (s : ℝ) (m : ι) (S : Set (TrioV ι)) (t : Tune) (k : ℝ) (p : Pt) (H : Hess ι) : Prop :=
  ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 →
    H (dir (x j m)) (dir (x j m)) ⬝ᵥ x j = k * second s t j (x j m) p

def Identity (s : ℝ) (c : ℝ) (S : Set (TrioV ι)) (m : ι) (p : Pt) (H : Hess ι) :=
  ∀ x ∈ S, ∀ u v, Forms m x u v → ∀ w, H w w ⬝ᵥ pencil u v w = c * raw s w * w.2^2 * raw s p ^ 2

def Chord (s : ℝ) (t : Tune) (k : ℝ) (m : ι) (S : Set (TrioV ι)) (r : ℝ) (f : FieldV ι) :=
  ∀ x ∈ S, ∀ j, den s (x j m) ≠ 0 → ∀ p : Pt, ‖p‖ < r → ∀ u : ℝ,
    ‖p + u • dir (x j m)‖ < r → ‖p - u • dir (x j m)‖ < r →
    (f (p + u • dir (x j m)) - (2:ℝ) • f p + f (p - u • dir (x j m))) ⬝ᵥ x j =
      k * centralDiff s t j (x j m) p u

abbrev Params (ι : Type) := Fin 6 → Vec ι

def poly (A : Params ι) (p : Pt) : Vec ι :=
  A 0 + p.1 • A 1 + p.2 • A 2 + (p.1^2) • A 3 + (p.1*p.2) • A 4 + (p.2^2) • A 5

def Free (m : ι) (S : Set (TrioV ι)) (A : Params ι) :=
  ∀ x ∈ S, ∀ j, A 3 ⬝ᵥ x j + x j m * (A 4 ⬝ᵥ x j) + (x j m)^2 * (A 5 ⬝ᵥ x j) = 0

def affine (m : ι) (A : Params ι) (x : Vec ι) (b : ℝ) (p : Pt) : ℝ :=
  A 0 ⬝ᵥ x + p.1 * (A 1 ⬝ᵥ x) + p.2 * (A 2 ⬝ᵥ x) +
    b * (((A 4 ⬝ᵥ x)+x m*(A 5 ⬝ᵥ x))*p.1 + (A 5 ⬝ᵥ x)*p.2)

def Taylor (f : FieldV ι) (q p : Pt) := f p - f q - D₁ f q (p-q)

def Segment (s c r : ℝ) (u v : Vec ι) (f : FieldV ι) : Prop :=
  ∀ p : Pt, ‖p‖ < r → ∀ q : Pt, ‖q‖ < r →
    Taylor f q p ⬝ᵥ pencil u v (p-q) = c * raw s (p-q) * (p.2-q.2)^2 *
      ((raw s q)^2/2 + raw s q * raw s (p-q)/3 + (raw s (p-q))^2/12)

end Erdos104.J
