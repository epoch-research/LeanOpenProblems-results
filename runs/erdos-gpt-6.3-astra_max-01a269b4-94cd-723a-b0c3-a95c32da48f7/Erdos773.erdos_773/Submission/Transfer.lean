import Submission.TRNeg
import Submission.TRTests
import Submission.TRApprox
import Submission.TRPreserve

/-! # Transferring the Gram inequality from packets to bounded functions -/
noncomputable section
namespace E773
open Filter TR

variable [Scale] {W : Weights} {c : ℝ} {f g : Fam}

/-- A non-negligible violation with the second input held fixed persists
for a packet sum in the first input. We first replace it by an eigenvector,
so that all its significant correlations can be detected by packets. -/
theorem transfer_one (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i)) (hi : Inverse W)
    (hf : Bdd f) (hg : Bdd g) (hd : ¬Tiny (Deficit W c g f)) :
    ∃ y : Fam, Structured 500 y ∧ ¬Tiny (Deficit W c y f) := by
  obtain ⟨A,hA⟩ := exists_kernel hw hs hf c
  obtain ⟨u,μ,he⟩ := neg_eigen hA hg.ltwo hd
  exact preserve hA he (approximate he.2.1 (eigen_tests hs hi hf hA he))

theorem deficit_swap (W : Weights) (c : ℝ) (g f : Fam) :
    Deficit W c g f = Deficit W c f g := by
  to_ev
  refine .of_forall fun i => ?_
  unfold L
  rw [form4_swap13 _ _ _ (W i) (f i) (f i) (g i) (g i), Complex.star_def, Complex.conj_re,
    mul_right_comm c]

theorem transfer_gram (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i)) (hi : Inverse W)
    (hp : Gram W c) (hg : Bdd g) (hf : Bdd f) : Tiny (Deficit W c g f) := by
  by_contra hd
  obtain ⟨y,hy,hd'⟩ := transfer_one hw hs hi hf hg hd
  rw [deficit_swap] at hd'
  obtain ⟨z,hz,hd''⟩ := transfer_one hw hs hi hy.bdd hf hd'
  exact hd'' (hp z y hz hy)

end E773
