import Submission.SymmetricLift
import Submission.SplitPhase
import Submission.SplitMask

/-! The finite Gram-form comparison for the two-prime square frame.  All expectations
include the original normalizers, including pairs of coincident primes. -/
namespace Erdos773.SplitPSD
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

abbrev Side := ℤ → ℤ → ℂ
abbrev LiftSide := ℕ → Side
abbrev rect (S V : ℕ) (F : Side) : ℂ :=
  SplitMajor.boxMean S (fun x ↦ SplitMajor.boxMean V (F x))

def poolPair (P : Finset ℕ) (S V : ℕ) (F G : Side) : ℂ :=
  𝔼 m ∈ P, 𝔼 n ∈ P, rect (S/(m*n)) V (fun t h ↦
    F ((m:ℤ)*t) ((n:ℤ)*h) * conj (G ((n:ℤ)*t) ((m:ℤ)*h)))

def relPair (P : Finset ℕ) (S V : ℕ) (F G : LiftSide) : ℂ :=
  𝔼 m ∈ P, 𝔼 n ∈ P, rect S V (fun x y ↦ F n x y * conj (G m x y))

abbrev trueOne (S V p : ℕ) (F : Side) : ℂ := rect (S/p) (p*V) F
abbrev boxes (S V : ℕ) := SplitMajor.box S ×ˢ SplitMajor.box V

theorem boxes_nonempty (S V : ℕ) : (boxes S V).Nonempty := by
  exact ⟨(0,0),mem_product.mpr ⟨mem_Icc.mpr (by constructor <;> omega), mem_Icc.mpr (by constructor <;> omega)⟩⟩

theorem rect_eq_expect (S V : ℕ) (F : Side) : rect S V F =
    𝔼 xy ∈ boxes S V, F xy.1 xy.2 := by
  rw [expect_product', rect]
  simp_rw [expect_eq_sum_div_card]
  rfl

@[simp] theorem rect_zero (S V : ℕ) : rect S V (fun _ _ ↦ 0) = 0 := by simp [rect_eq_expect]

theorem expect_re {α : Type*} (s : Finset α) (f : α → ℂ) :
    (𝔼 x ∈ s, f x).re = 𝔼 x ∈ s, (f x).re := by simp [expect_eq_sum_div_card,Complex.re_sum]

theorem conj_expect {α : Type*} (s : Finset α) (f : α → ℂ) :
    conj (𝔼 x ∈ s, f x) = 𝔼 x ∈ s, conj (f x) := by simp [expect_eq_sum_div_card]

theorem norm_expect_sq_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    ‖𝔼 x ∈ s, f x‖^2 ≤ 𝔼 x ∈ s, ‖f x‖^2 := calc
  _ ≤ (𝔼 x ∈ s, ‖f x‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K:=ℝ)) 2
  _ ≤ _ := by simpa [expect_const hs] using s.expect_mul_sq_le_sq_mul_sq (fun x ↦ ‖f x‖) (fun _ ↦ 1)

theorem norm_expect_sub_le {α : Type*} (s : Finset α) (hs : s.Nonempty) {f g : α → ℂ}
    {E : ℝ} (h : ∀ x∈s, ‖f x-g x‖ ≤ E) : ‖(𝔼 x ∈ s, f x) - 𝔼 x ∈ s, g x‖ ≤ E := by
  rw [←expect_sub_distrib]; exact (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le hs h)

theorem relPair_factor (P : Finset ℕ) (S V : ℕ) (F G : LiftSide) :
    relPair P S V F G = 𝔼 xy ∈ boxes S V,
      (𝔼 n∈P, F n xy.1 xy.2) * conj (𝔼 m∈P, G m xy.1 xy.2) := by
  unfold relPair
  simp_rw [rect_eq_expect]
  conv_lhs => arg 2; ext m; rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl; intro v hv
  simp_rw [conj_expect, ←expect_mul, ←mul_expect]

theorem relPair_psd (P : Finset ℕ) (S V : ℕ) (H : LiftSide) :
    ‖𝔼 p∈P, rect S V (H p)‖^2 ≤ (relPair P S V H H).re := by
  rw [relPair_factor,expect_re]
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [rect_eq_expect]
  rw [expect_comm]
  exact norm_expect_sq_le _ (boxes_nonempty S V) _

/-- The rectangle normalization agrees with the fourfold sum in the true masked-Weyl API. -/
theorem poolPair_atoms {P : Finset ℕ} {S V : ℕ} (c d : SplitPhase.Coeff) :
    poolPair P S V c.atom d.atom = SplitMask.poolMean P S V (fun _ ↦ 1)
      (SplitMask.actualPhase c.C d.C (c.D-d.D) c.A c.E d.A d.E) := by
  rw [poolPair,SplitMask.poolMean_eq]
  simp_rw [expect_eq_sum_div_card,rect,SplitMajor.boxMean_boxMean,SplitMajor.card_box,
    SplitMask.actualPhase_atoms,mul_one]
  push_cast
  simp only [SplitMask.box,SplitMajor.box,SplitPhase.Coeff.atom,SplitPhase.Coeff.eval,
    SplitMask.turn,SplitMask.sidePhase]
  simp_rw [div_eq_mul_inv,sum_mul]
  congr 1 with m
  congr 1 with n
  congr 1 with t
  congr 1 with h
  push_cast
  simp only [mul_inv_rev, ← inv_pow]
  ring

end
end Erdos773.SplitPSD
