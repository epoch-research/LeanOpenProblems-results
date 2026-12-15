import Submission.Law
import Submission.Minor
/-! The product variables for the shifts. -/
noncomputable section
namespace E821
open Finset

structure Band where
  P : Finset ℕ
  prime : ∀ p ∈ P, Nat.Prime p
  mass : 1 ≤ ∑ p ∈ P, (p:ℝ)⁻¹

namespace Band
variable (b : Band)
/-- The label type. -/
abbrev Pr := ↥b.P

def L := ∑ p ∈ b.P, (p:ℝ)⁻¹
lemma Lpos : 0 < b.L := zero_lt_one.trans_le b.mass
lemma pr (p : b.Pr) : Nat.Prime (p:ℕ) := b.prime _ p.property
lemma prpos (p : b.Pr) : 0 < (p:ℕ) := (b.pr p).pos

def law : Law b.Pr where
  w p := ((p:ℕ):ℝ)⁻¹ / b.L
  pos p := div_nonneg (by positivity) b.Lpos.le
  one := by
    rw [← sum_div]
    have h : (∑ i : b.Pr, ((i:ℕ):ℝ)⁻¹) = b.L := by
      simpa only [Finset.attach_eq_univ, L] using sum_attach b.P (fun p : ℕ => (p:ℝ)⁻¹)
    rw [h, div_self b.Lpos.ne']

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- The label product on S. -/
def prod (S : Finset ι) (x : ι → b.Pr) := ∏ i ∈ S, (x i:ℕ)
omit [Fintype ι] [DecidableEq ι] in
lemma prod_pos (S : Finset ι) (x : ι → b.Pr) : 0 < b.prod S x :=
  Finset.prod_pos fun _ _ => b.prpos _

def rad (B p : ℕ) := 2 ^ p.log2 / B ^ 60

def ker (B h : ℕ) (ζ : ℝ) (p x : ℕ) : ℂ :=
  e ((h:ℝ)*ζ*p*x) * (1-filtFT (B^20) (rad B p) (ζ*x))

/-- Size bounds to apply the kernel estimate. -/
structure RangeOK (B n d : ℕ) : Prop where
  big : 1000 ≤ B
  hmin : ∀ p ∈ b.P, B^201 ≤ p
  hmax : ∀ p ∈ b.P, p < 2^n
  hlog : (n+1) * (d+1) ≤ B

end Band
end E821
