import Submission.Rinsing
import Submission.Short
/-! Uniform estimates needed for scalar evaluation. -/
noncomputable section
namespace E821
open Finset Real
open scoped Classical

def ph (z : ℕ × ℕ) (n : ℕ) := e (-(n:ℝ) * ratf z)
def predict (Q : ℕ) (v : ℕ → ℂ) (n : ℕ) := ∑ z ∈ freq Q, ph z n * v z.1

def pole (Q h : ℕ) (v w : ℕ → ℂ) := ∑ z ∈ freq Q, ph z h * (v z.1 * w z.1)

lemma ph_add (z : ℕ × ℕ) (x y : ℕ) : ph z (x+y) = ph z x * ph z y := by
  simp [ph,neg_add,add_mul,e_add]; rw [mul_comm]

lemma freq_pos {z : ℕ × ℕ} {Q : ℕ} (hz : z ∈ freq Q) : 1 ≤ z.1 ∧ z.1 ≤ Q :=
  mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1

lemma sample_filt (Q K n : ℕ) (F : ℕ → ℂ) :
    (∑ w ∈ Icc 1 K, filt Q K w * F (n+w)) = ∑ z ∈ freq Q, ph z n * sample K z F n := by
  simp only [ph,sample,filt,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [show -↑n * ratf z = -(n * ratf z) by ring, Nat.cast_add, add_mul, e_add, e_neg]
  have he : starRingEnd ℂ (e (n*ratf z)) * e (n*ratf z) = 1 := by simp [Complex.conj_mul']
  linear_combination -(e (w*ratf z) * (K:ℂ)⁻¹ * F (n+w)) * he

namespace Band
variable (b : Band)

def deep (R : ℕ) : Prop := ∃ p ∈ b.P, p ≤ 2*R

structure Forecast (P : ℝ) (l m B Z x y : ℕ) (F G v w : ℕ → ℂ) : Prop where
  f : ∀ n, ‖F n‖ ≤ P^4
  g : ∀ n, ‖G n‖ ≤ P^4
  mark : ∀ n, b.mark l n ≤ P
  w0 : ∀ z ∈ freq (B^20), ‖w z.1‖ ≤ P
  left : ∀ z ∈ freq (B^20),
    ‖(∑ u ∈ Ico x y, ph z u * b.field l F u) - ((y-x:ℕ):ℂ)*v z.1‖ ≤ (Z:ℝ)/P^60
  right : ∀ i ≤ m, ∀ R : ℕ, 1 ≤ R → R ≤ Z → b.deep R →
    ∀ z ∈ freq (B^20), (∑ n ∈ Icc (R*Z) (8*(R*Z)),
      ‖sample (rad B R) z (b.field (l+i) G) n - w z.1‖) ≤ (R:ℝ)*Z/P^60

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

lemma risk_prime (ok : b.RiskOK ι P l B h Z) (s : b.Labels ι) (I : Finset ι)
    (z : ℕ × ℕ) (hz : z ∈ freq (B^20)) : Nat.Coprime (b.prod I s) z.1 := by
  have hp := ok.big
  have hc : ((B^20:ℕ):ℝ) ≤ P := by
    have : (B:ℝ)^20 ≤ (B:ℝ)^40+1 := by nlinarith [sq_nonneg ((B:ℝ)^20-1), pow_nonneg (Nat.cast_nonneg (α:=ℝ) B) 40]
    push_cast; exact this.trans ok.hcoef
  refine Nat.Coprime.prod_left fun i _ => (b.pr _).coprime_iff_not_dvd.mpr ?_
  intro he
  have hu := (Nat.le_of_dvd (freq_pos hz).1 he).trans (freq_pos hz).2
  have h1 : P^200 ≤ P := (ok.hmin _ (s i).property).trans ((Nat.cast_le.mpr hu).trans hc)
  have hx : P < P^200 := lt_self_pow₀ (by linarith) (by norm_num)
  exact hx.not_ge h1
end Band
end E821
