import Submission.Step
import Submission.Damping

/-! Positions on the product of the residue circles. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]
instance nz {b : Band} (p : b.Pr) : NeZero p.val := ⟨(b.pr p).ne_zero⟩

abbrev Res (b : Band) := (p : b.Pr) → ZMod p.val

def unif (p : b.Pr) : Law (ZMod p.val) where
  w _ := (p.val : ℝ)⁻¹
  pos _ := by positivity
  one := by simp [ZMod.card, (b.pr p).ne_zero]

abbrev q := Law.pi b.unif

def cardP (S : Finset b.Pr) := ∏ p ∈ S, p.val
lemma cardP_pos (S : Finset b.Pr) : 0 < b.cardP S := Finset.prod_pos (fun i _ => b.prpos i)

def hit (S : Finset b.Pr) (x : b.Res) : Prop := ∀ p ∈ S, x p = 0
instance (S : Finset b.Pr) (x : b.Res) : Decidable (b.hit S x) := by unfold hit; infer_instance

def pin (S : Finset b.Pr) (x : b.Res) : ℝ := if b.hit S x then b.cardP S else 0
lemma pin_nn (S : Finset b.Pr) (x : b.Res) : 0 ≤ b.pin S x := by unfold pin; split <;> positivity

def active (s : b.Labels ι) := univ.image s
def primes (s : b.Labels ι) (T : Finset ι) := T.image s
/-- Opposing masks can overlap only on slots left untouched by the transition. -/
def allowed (s z : b.Labels ι) (A : Finset ι) : Prop :=
  Disjoint (b.primes s A) (b.active z) ∧ Disjoint (b.primes z A) (b.active s)

def generic (l : ℕ) (s : b.Labels ι) : Prop :=
  Function.Injective s ∧ ∀ p : b.Pr, p ∉ b.active s → ∀ k : ZMod p.val,
    #{T ∈ slots ι l | (b.prod T s : ZMod p.val) = k} ≤ 4^l

/-- Damping on positions where the active labels have been set to zero. -/
def dampS (S : Finset b.Pr) (f : b.Res → ℂ) : b.Res → ℂ :=
  Law.dampOn (0:b.Res) Sᶜ fun x => f (Law.put S x 0)

def levels (t : ℝ) (f : b.Res → ℂ) := ∑ E : Finset b.Pr, t^E.card * b.q.ms (b.q.part E f)
lemma levels_nn {t : ℝ} (ht : 0 ≤ t) (f : b.Res → ℂ) : 0 ≤ b.levels t f :=
  sum_nonneg fun E _ => mul_nonneg (pow_nonneg ht _) (Law.ms_nonneg _ _)

def energy (t : ℝ) (f : b.Labels ι → b.Res → ℂ) := ∑ s, b.levels t (f s)

def hits (E : Finset b.Pr) (x : b.Res) := E.filter fun p => x p = 0

theorem q_w (x : b.Res) : b.q.w x = (b.cardP univ : ℝ)⁻¹ := by
  simp [q, Law.pi, unif, cardP]
lemma q_card : Fintype.card b.Res = b.cardP univ := by unfold Res; rw [Fintype.card_pi]; simp [ZMod.card, cardP]
lemma sum_mass : ∑ p, (b.unif p).w 0 = b.L := by
  simpa only [unif, attach_eq_univ, L] using sum_attach b.P (fun p : ℕ => (p:ℝ)⁻¹)
end E821.Band
