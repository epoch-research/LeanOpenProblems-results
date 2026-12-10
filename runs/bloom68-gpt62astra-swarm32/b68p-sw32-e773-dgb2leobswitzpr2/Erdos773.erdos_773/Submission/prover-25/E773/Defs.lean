import FormalConjecturesUtil

/-! Common finite notation for the square-energy argument. -/

namespace E773

noncomputable section

open scoped BigOperators Pointwise ComplexConjugate

abbrev Ang := ℤ × ℤ
abbrev T := AddCircle (1:ℝ)
abbrev Plane := ℤ × T
abbrev RF := ℤ → ℝ
abbrev CF := ℤ → ℂ

def D (a : Ang) : ℤ := a.1 ^ 2 + a.2 ^ 2
def U (a : Ang) : ℤ := a.1 ^ 2 - a.2 ^ 2
def V (a : Ang) : ℤ := 2*a.1*a.2

def L₁ (a w : Ang) := a.1*w.1 + a.2*w.2
def L₂ (a w : Ang) := a.1*w.1 - a.2*w.2
def L₃ (a w : Ang) := a.2*w.1 + a.1*w.2
def L₄ (a w : Ang) := -(a.2*w.1) + a.1*w.2

lemma norm_eq (a w : Ang) : (L₁ a w)^2+(L₄ a w)^2=(L₂ a w)^2+(L₃ a w)^2 := by
  simp [L₁,L₂,L₃,L₄]; ring

def box (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
def pos (N : ℕ) : Finset ℤ := Finset.Icc 1 (N:ℤ)
def supp (S : Finset ℤ) (f : RF) : Prop := ∀ n, n ∉ S → f n = 0

def mean (N : ℕ) (f : RF) : ℝ := (∑ n ∈ box N, f n)/(N:ℝ)
def l2sq (N : ℕ) (f : RF) : ℝ := mean N fun n => (f n)^2

def form (N : ℕ) (a : Ang) (f₁ f₂ f₃ f₄ : RF) : ℝ :=
  ((D a:ℝ) / (N:ℝ)^2) *
    ∑ x ∈ box N, ∑ y ∈ box N,
      f₁ (L₁ a (x,y)) * f₂ (L₂ a (x,y)) * f₃ (L₃ a (x,y)) * f₄ (L₄ a (x,y))

def avg {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

def e (t : T) : ℂ := AddCircle.toCircle_addChar t

def chirp (α β : T) (h : ℤ) := e ((h^2) • α + h • β)

def biasLE (N : ℕ) (f : RF) (b : ℝ) : Prop :=
  ∀ α β : T, ‖(∑ n ∈ box N, (f n:ℂ) * chirp α β n)/(N:ℂ)‖ ≤ b

def W (N : ℕ) (f : RF) (h : ℤ) (t : T) : ℂ :=
  (∑ n ∈ box N, (f (n+h)*f n:ℝ) * e ((-n) • t))/(N:ℂ)

/-- A finite Fourier algebra bound in ordinary mixed quadratic phases. The representation
is required only on the positive integer interval. -/
def Cheap (N : ℕ) (f : RF) (B : ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℂ) (α β : Fin k → T), (∑ j, ‖c j‖) ≤ B ∧
    ∀ n ∈ pos N, (f n:ℂ) = ∑ j, c j * chirp (α j) (β j) n

def timeCard (X : Finset Plane) : ℕ := (X.image Prod.fst).card

end
end E773
