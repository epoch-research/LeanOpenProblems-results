import Submission.Stamp
import Submission.Spread
/-! Physical graph tests and their harmonic rescaling. -/
noncomputable section
namespace E821.Band
open Finset Real
open scoped Classical ComplexConjugate BigOperators
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def invariant (F : ℕ → ℂ) : Prop := ∀ p ∈ b.P, ∀ n : ℕ, F (p*n) = F n

lemma invariant_prod {F : ℕ → ℂ} (hf : b.invariant F) (s : b.Labels ι) (T : Finset ι) (n : ℕ) :
    F (b.prod T s * n) = F n := by
  induction T using Finset.induction_on with
  | empty => simp [prod]
  | @insert i T hi ih =>
    rw [prod, prod_insert hi, mul_assoc, hf _ (s i).property]; exact ih

def valid (s : b.Labels ι) (n : ℕ) := Function.Injective s ∧ b.prod univ s ∣ n

def row (W : ℕ) (τ : ℝ) (F : ℕ → ℂ) (s : b.Labels ι) (t : ℤ) : ℂ :=
  if t.toNat ∈ dy W ∧ b.valid s t.toNat then
     conj ((W:ℂ)/t.toNat * e (τ * log t.toNat) * F t.toNat) else 0

def col (R : ℕ) (F : ℕ → ℂ) (s : b.Labels ι) (t : ℤ) : ℂ :=
  if t.toNat ∈ Icc 1 R ∧ b.valid s t.toNat then F t.toNat else 0

def ink (F G : ℕ → ℂ) (s z : b.Labels ι) (t d : ℕ) : ℂ :=
  F t * G (t+d) * ((b.mask s t * b.mask z (t+d:ℕ) : ℝ) : ℂ)

/-- Kernel of the physical test, before rescaling. -/
def stripe (ι : Type) [Fintype ι] [DecidableEq ι] (l m B h : ℕ) (τ : ℝ) (F G : ℕ → ℂ) (t : ℕ) :=
  ∑ s : b.Labels ι, ∑ z, block l m fun T I =>
    if b.cool l (T∪I) s z ∧ b.same (T∪I) s z then
      (b.L:ℂ)⁻¹ ^ (T∪I).card * ∑ w ∈ b.shifts B I s,
        b.coeff B I s w * b.wave (-τ) T s *
          ((t:ℂ)⁻¹ * e (τ * log t) * b.ink F G s z t (b.move h T I s w))
    else 0

/-- New position after removing the undisturbed dilation. -/
def dest (h : ℕ) (I : Finset ι) (s : b.Labels ι) (w u : ℕ) := b.prod I s * (u+h) + w

lemma move_dest (h : ℕ) (T I : Finset ι) (hi : Disjoint T I) (s : b.Labels ι) (w u : ℕ) :
    b.prod Tᶜ s * u + b.move h T I s w = b.prod (T ∪ I)ᶜ s * b.dest h I s w u := by
  have he : b.prod Tᶜ s = b.prod (T∪I)ᶜ s * b.prod I s := by
    rw [← prod_mul _ (disjoint_compl_left.mono_right subset_union_right)]
    congr 1; ext i; rw [disjoint_left] at hi; simp; grind
  rw [move,he,dest]; ring

abbrev Bundle (b : Band) (ι : Type) := Finset ι → Finset ι → b.Labels ι → b.Labels ι → ℕ → ℕ → ℝ

def pigment (l h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w u : ℕ) :=
  if b.cool l (T∪I) s z then
    (b.prod T s : ℝ) * b.prod (T∪I) z *
      (b.mask s (b.prod Tᶜ s * u:ℕ) * b.mask z (b.prod (T∪I)ᶜ s * b.dest h I s w u:ℕ))
  else 0

def pureMark (h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w u : ℕ) :=
  b.stamp T s u * b.stamp (T∪I) z (b.dest h I s w u)

/-- Rescaled tests at a single `u`. -/
def strand (B h : ℕ) (F G : ℕ → ℂ) (p : b.Bundle ι)
    (T I : Finset ι) (u : ℕ) :=
  (b.labels ι).c fun s => (b.labels ι).c fun z => (b.link (T∪I) s z:ℂ) *
    ∑ w ∈ b.shifts B I s, b.coeff B I s w *
      ((p T I s z w u : ℂ) * (F u * G (b.dest h I s w u)))

def flow (l m B h : ℕ) (F G : ℕ → ℂ) (p : b.Bundle ι) (u : ℕ) :=
  block l m fun T I => b.strand B h F G p T I u

def restrictInk (Z R l h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w u : ℕ) :=
  if b.prod Tᶜ s * u ∈ Ico Z R then b.pigment l h T I s z w u else 0
end E821.Band
