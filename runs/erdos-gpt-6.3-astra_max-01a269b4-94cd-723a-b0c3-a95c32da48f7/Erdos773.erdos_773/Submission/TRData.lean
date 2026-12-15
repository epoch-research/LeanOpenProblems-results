import Submission.FormDual
import Submission.Approx

/-! # Transfer through Hermitian kernels -/
noncomputable section
namespace E773.TR
open Filter Finset

abbrev Mat := ℕ → ℤ → ℤ → ℂ

variable [Scale]

def op (A : Mat) (g : Fam) : Fam := fun i =>
  Minimize.applyKernel (bs (N i)) (N i) (A i) (g i)

def Kernel (W : Weights) (c : ℝ) (f : Fam) (A : Mat) : Prop :=
  ∃ b : ℕ → ℝ, Mild (val b) ∧ ∀ᶠ i in U,
    (∀ x ∈ bs (N i), ∀ y ∈ bs (N i), ‖A i x y‖ ≤ b i ∧ A i x y = star (A i y x)) ∧
    ∀ g h : Fn, Supported (N i) g → Supported (N i) h →
      Minimize.inn (bs (N i)) (N i) (Minimize.applyKernel (bs (N i)) (N i) (A i) g) h =
        form4 (R i) (N i) (extent i) (W i) g h (f i) (f i) -
          (c : ℂ) * avg (N i) g * star (avg (N i) h) * ((‖mean f i‖^2 : ℝ) : ℂ)

def Eigen (A : Mat) (g : Fam) (μ : ℕ → ℝ) : Prop :=
  Supp g ∧ sqH g = 1 ∧ val μ < 0 ∧ ¬Tiny (val μ) ∧
  ∀ᶠ i in U, ∀ x ∈ bs (N i), op A g i x = (μ i : ℂ) * g i x

def Tests (g : Fam) : Prop := ∀ v : Fam, Ltwo v → ¬Tiny (vc (pair g v)) → Detect 500 v

def Approximable (g : Fam) : Prop := ∀ ε : ℕ → ℝ, 0 < val ε → val ε ≤ 1 → ¬Tiny (val ε) →
  ∃ y : Fam, Structured 500 y ∧ sqH (g-y) ≤ val ε ^ 2

variable {A : Mat} {W : Weights} {c : ℝ} {f g : Fam} {μ : ℕ → ℝ}

theorem exists_kernel (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i)) (hf : Bdd f) (c : ℝ) :
    ∃ A : Mat, Kernel W c f A := kernel_form hw hs hf c

theorem Kernel.diag (ha : Kernel W c f A) (hg : Supp g) :
    Deficit W c g f = val (fun i => max (-(pair (op A g) g i).re) 0) := by
  obtain ⟨_,_,he⟩ := ha
  to_ev
  filter_upwards [he,hg] with i hi gi
  rw [pair,op,hi.2 _ _ gi gi,Complex.sub_re,neg_sub,mul_assoc (c:ℂ) (avg _ _),
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem Eigen.pair_eq (h : Eigen A g μ) (v : Fam) :
    ∀ᶠ i in U, pair (op A g) v i = (μ i:ℂ) * pair g v i := by
  filter_upwards [h.2.2.2.2] with i hi
  rw [pair,pair,← Minimize.inn_smul_left]
  exact congrArg (_ * ·) <| sum_congr rfl fun j hj => by simp [hi j hj]

theorem Eigen.rayleigh (h : Eigen A g μ) :
    ∀ᶠ i in U, pair (op A g) g i = (μ i:ℂ) := by
  filter_upwards [h.pair_eq g, veq.mp h.2.1] with i hi hi'
  rw [hi, pair_self, hi', Complex.ofReal_one, mul_one]

theorem Eigen.ltwo (h : Eigen A g μ) : Ltwo g := ⟨h.1,h.2.1.symm ▸ mild_one⟩

end E773.TR
