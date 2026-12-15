import Submission.Forecast
import Submission.MarkAve
/-! Divisor inputs to the correlation estimate. -/
noncomputable section
namespace E821
open Finset Real

def clip (P : ℝ) (F : ℕ → ℂ) (n : ℕ) : ℂ := if ‖F n‖ ≤ P^4 then F n else 0
lemma clip_bound (P : ℝ) (F : ℕ → ℂ) (n : ℕ) : ‖clip P F n‖ ≤ P^4 := by
  unfold clip; split; assumption; rw [norm_zero]; positivity
lemma clip_le (P : ℝ) (F : ℕ → ℂ) (n : ℕ) : ‖clip P F n‖ ≤ ‖F n‖ := by
  unfold clip; split; exact le_rfl; simp

/-- Moment bounds up to a specified order. -/
structure Moments (M : ℝ) (X d : ℕ) : Prop where
  pos : 1 ≤ M
  harm : ∀ n ≤ X, ∀ i ≤ d, (∑ j ∈ Icc 1 n, tau j ^ i / (j:ℝ)) ≤ M
  sum : ∀ n ≤ X, ∀ i ≤ d, (∑ j ∈ Icc 1 n, tau j ^ i) ≤ (n:ℝ) * M

namespace Band
variable (b : Band)

def clean (n : ℕ) := ∀ p ∈ b.P, ¬ p ∣ n

def merged (D : Finset ℕ) (t : ℕ) := (D ×ˢ b.small t).image fun p => p.1 * b.cardP p.2

def mixCoef (i : ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  (b.score i (b.marks n).card:ℂ) * A (n / b.cardP (b.marks n))

structure Basis (M : ℝ) (Z J G Y t : ℕ) (D S : Finset ℕ) (A : ℕ → ℂ) : Prop where
  hd : ∀ d ∈ D, 0 < d ∧ b.clean d ∧ 8*(d*Y^t)*J*G ≤ Z
  ha : ∀ d ∈ D, ‖A d‖ ≤ M * tau d^4
  hs : S ⊆ dy J
  hj : ∀ j ∈ S, j.Prime ∧ b.clean j

structure Room (P M : ℝ) (Z J G Y t l m L B : ℕ) : Prop where
  big : 1000 ≤ P
  mid : 2 ≤ M
  slow : M ≤ B
  fast : (B:ℝ)^100 ≤ P
  hZ : 1 ≤ Z
  hY : 1 ≤ Y
  hJ : 1 ≤ J
  hG : P^200 ≤ G
  huge : P^200 ≤ (2:ℝ)^t
  htau : Moments M (16*Z^2) 500
  minp : ∀ p ∈ b.P, B^20 < p
  maxp : ∀ p ∈ b.P, p ≤ Y
  bound : ∀ i ≤ l+m, (i.factorial:ℝ) * 2^i ≤ B
  ave : ∀ i ≤ l+m, |b.ave i t - b.main| ≤ 1/P^100
  short : ∀ R : ℕ, 1 ≤ R → R ≤ Z → b.deep R →
    P^150 * J ≤ (rad B R:ℝ) ∧ ShortOK P L (R*Z) J G (B^20)

variable {P M : ℝ} {Z J G Y t l m L B : ℕ}

lemma Room.mark_bound (o : b.Room P M Z J G Y t l m L B) (i : ℕ) (hi : i ≤ l+m) (n : ℕ) :
    b.mark i n ≤ B := (b.mark_bound ..).trans ((div_le_self (by positivity) (one_le_pow₀ b.mass)).trans (o.bound _ hi))
lemma Room.score_bound (o : b.Room P M Z J G Y t l m L B) (i : ℕ) (hi : i ≤ l+m) (r : ℕ) :
    |b.score i r| ≤ B := (b.score_bound ..).trans ((div_le_self (by positivity) (one_le_pow₀ b.mass)).trans (o.bound _ hi))
lemma Room.B_le (o : b.Room P M Z J G Y t l m L B) : (B:ℝ) ≤ P :=
  (le_self_pow₀ (o.htau.pos.trans o.slow) (by decide : 100 ≠ 0)).trans o.fast

def center (D S : Finset ℕ) (A : ℕ → ℂ) (q : ℕ) := (b.main:ℂ) * jden D A S q
end Band
end E821
