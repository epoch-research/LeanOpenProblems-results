import Submission.Stage

/-! # Quadratically modulated profiles and slices of a lattice rotation -/

noncomputable section
namespace E773
open Filter Finset

structure Wave where
  a : ℝ
  b : ℝ
  env : ℝ → ℂ

def Wave.fn (w : Wave) (n : ℕ) (x : ℤ) : ℂ :=
  e (w.a * (x:ℝ)^2 + w.b * x) * w.env ((x:ℝ) / n)

def Wave.Ok (w : Wave) (r C : ℕ) (K : ℝ) : Prop :=
  1 ≤ K ∧ (∀ x, ‖w.env x‖ ≤ K) ∧
    (∀ x y, ‖w.env x - w.env y‖ ≤ K * (r:ℝ)^C * |x-y|) ∧
    (∀ x, 1 < |x| → w.env x = 0)

def Smooth [Scale] (C : ℕ) (w : ℕ → Wave) : Prop :=
  ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, (w i).Ok (R i) C (k i)

def wave [Scale] (w : ℕ → Wave) : Fam := fun i => (w i).fn (N i)

namespace LS

structure Slice where
  d : ℕ
  ρ : ℝ
  σ : ℝ
  lam : ℝ
  μ : ℝ
  ν : ℝ
  env : ℝ → ℝ → ℂ

def Slice.row (s : Slice) (n : ℕ) (j : ℤ) : ℂ :=
  ∑ t ∈ bs (1000*n), e (s.lam * (t:ℝ)^2 + (s.μ * j + s.ν) * t) *
    s.env ((j:ℝ)/n) ((t:ℝ)/n)

def Slice.trans (s : Slice) (n : ℕ) (v : Fn) : ℂ :=
  ∑ j ∈ bs n, v ((s.d:ℤ)*j) * e (s.ρ * (j:ℝ)^2 + s.σ * j) * s.row n j

def Slice.Ok (s : Slice) (r n m : ℕ) (K : ℝ) : Prop :=
  1 ≤ K ∧ 0 < s.d ∧ (s.d:ℝ) ≤ K ∧
  (∀ x y, ‖s.env x y‖ ≤ K) ∧
  (∀ x x' y y', ‖s.env x y - s.env x' y'‖ ≤ K * (r:ℝ)^45 * (|x-x'| + |y-y'|)) ∧
  ∀ (x : ℝ) (t t' : ℤ), s.env x ((t:ℝ)/n) ≠ 0 → s.env x ((t':ℝ)/n) ≠ 0 →
    |(t:ℝ)-t'| ≤ K * m

variable [Scale]

def Nice (s : ℕ → Slice) : Prop :=
  ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, (s i).Ok (R i) (N i) (M i) (k i)

def Large (v : Fam) (s : ℕ → Slice) : Prop :=
  nH*mH ≪ₛ vc (fun i => (s i).trans (N i) (v i))

def Rows (s : ℕ → Slice) : Prop :=
  ∃ (S : Dom) (k : ℕ → ℝ), nH ≪ₛ sz S ∧ Mild (val k) ∧
    ∀ᶠ i in U, ∀ j ∈ S i, j ∈ bs (N i) ∧
      (M i:ℝ) ≤ k i * ‖(s i).row (N i) j‖

def Mix (s : ℕ → Slice) : Prop :=
  ∃ (q : ℕ → ℕ) (z : ℕ → ℤ), Mild (vn q) ∧ (∀ᶠ i in U, 0 < q i) ∧
    (val fun i => ((q i:ℝ) * (s i).μ - z i) * (N i:ℝ)^2) ≪ₛ rH^180

end LS
end E773
