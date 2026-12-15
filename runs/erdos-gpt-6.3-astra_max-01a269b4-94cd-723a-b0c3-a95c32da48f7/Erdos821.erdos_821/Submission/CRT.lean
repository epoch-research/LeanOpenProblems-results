import Submission.Edge

/-! Common notation for the graph in residue space. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate BigOperators Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def mask (s : b.Labels ι) (x : b.Res) : ℝ :=
  if b.hit (b.active s) x then ((2:ℝ)^Law.zeros (0:b.Res) (b.active s)ᶜ x)⁻¹ else 0

def cut (l : ℕ) (s : b.Labels ι) (f : b.Res → ℂ) :=
  if b.generic l s then b.dampS (b.active s) f else 0

def profile (l : ℕ) (f : b.Labels ι → b.Res → ℂ) (s : b.Labels ι) (E : Finset b.Pr) :=
  b.q.part E (b.cut l s (f s))

def pair (W V : Finset b.Pr) (δ : b.Res) (f g : b.Res → ℂ) : ℂ :=
  b.q.c fun x => ↑(b.pin W x * b.pin V (x+δ)) * (conj (f x) * g (x+δ))
def free (δ : b.Res) (f g : b.Res → ℂ) : ℂ :=
  b.q.c fun x => conj (f x) * g (x+δ)

def rawpair (s z : b.Labels ι) (δ : b.Res) (f g : b.Res → ℂ) :=
  b.q.c fun x => ↑(b.mask s x * b.mask z (x+δ)) * (conj (f x) * g (x+δ))

def dent (t : ℝ) (E : Finset b.Pr) (x : b.Res) : ℝ :=
  t^E.card * (9/8:ℝ)^Law.zeros (0:b.Res) E x

def sink (t : ℝ) (j : ℕ) (E : Finset b.Pr) (x δ : b.Res) : ℝ :=
  t ^ j * (17/16:ℝ)^Law.zeros (0:b.Res) E (x+δ)

lemma cut_bad {l : ℕ} {s : b.Labels ι} (f : b.Res → ℂ) (h : ¬ b.generic l s) :
    b.cut l s f = 0 := by rw [cut, if_neg h]
end E821.Band
