import Submission.QuotTrim25
import Submission.WQuotTail

/-! # Uniform near-Moore input with an integer common degree cap -/

open Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.QuotTrim

variable {U V : Type*} [Fintype U] [Fintype V]

lemma multi_eq_tailMass (R : U → V → Prop) : multi R = QuotTail.tailMass R 1 := rfl
lemma flags_eq_edgeMass (R : U → V → Prop) : flags R = QuotTail.edgeMass R univ univ := rfl

/-- Accuracy tolerance sufficient for the desired near-table input accuracy `κ`. -/
def tol (κ : ℝ) := κ*(κ/4)^2/1000

theorem regularize {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) {n : ℕ}
    {R : U → V → Prop} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    {q : ℝ} (hq : 0 < q) (hqn : q^2 = n) (hn : 2/tol κ ≤ q)
    (he : (1-tol κ)*n*q ≤ QuotTail.edgeMass R univ univ)
    (hm : (QuotTail.tailMass R 1:ℝ) ≤ tol κ*n^2)
    (hm' : (QuotTail.tailMass (swap R) 1:ℝ) ≤ tol κ*n^2) :
    ∃ (S : U → V → Prop) (d : ℕ),
      (∀ u v, S u v → R u v) ∧ q ≤ d ∧ (d:ℝ) ≤ (1+κ)*q ∧
      (1-κ)*n*d ≤ (flags S : ℝ) ∧ (∀ u, deg S u ≤ d) ∧ (∀ v, deg (swap S) v ≤ d) ∧
      ((badCount S:ℝ) ≤ κ*n^2 ∧ (badMass S:ℝ) ≤ κ*n^2) ∧
      ((badCount (swap S):ℝ) ≤ κ*n^2 ∧ (badMass (swap S):ℝ) ≤ κ*n^2) := by
  let δ := κ/4
  let η := tol κ
  let S := trim R ((1+δ)*q)
  let d := ⌈(1+δ)*q⌉₊
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η,tol]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hηeq : η = κ*δ^2/1000 := rfl
  have hηk : η ≤ κ/1000 := by
    rw [hηeq]; gcongr; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1), sq_nonneg (1-δ)]
  have hη1 : η ≤ 1 := by linarith
  have hqη : 2/q ≤ η := (div_le_iff₀ hq).mpr (by linarith only [(div_le_iff₀ hη).mp hn])
  have herr : err q η η δ ≤ κ/40 := by
    dsimp [err]
    calc
      _ ≤ η + 4*(η+2*η+η)/δ^2 := by gcongr
      _ = η + 16*κ/1000 := by rw [hηeq]; field_simp; ring
      _ ≤ _ := by linarith
  have hb1 : 2*err q η η δ + η + 2/q ≤ κ := by linarith
  have hb2 : η + 2/q ≤ κ := by linarith
  rcases near_frame_input hU hV hq hqn hη.le hη.le hη1 hδ hδ1 he hm hm' with
    ⟨hS,hed,hc,ht,⟨hp1,hp2⟩,⟨hl1,hl2⟩⟩
  change (1-err q η η δ)*n*q ≤ flags S at hed
  have hd0 : (1+δ)*q ≤ d := Nat.le_ceil _
  have hqbig : 1 ≤ κ/4*q := by
    have h := (div_le_iff₀ hη).mp hn
    have hh := mul_le_mul_of_nonneg_right hηk hq.le
    change 2 ≤ q*η at h
    nlinarith only [h,hh]
  have hd1 : (d:ℝ) ≤ (1+κ/2)*q := by
    have hdc : (d:ℝ) < (1+δ)*q+1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [δ] at hdc; linarith only [hdc,hqbig]
  have hef : (1-κ)*n*d ≤ flags S := by
    refine le_trans (mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by linarith) (Nat.cast_nonneg n))) (le_trans ?_ hed)
    have hh : (1-κ)*(1+κ/2) ≤ 1-err q η η δ := by nlinarith [sq_nonneg κ]
    nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg n) hq.le)]
  refine ⟨S, d, hS, (show q ≤ (1+δ)*q by nlinarith only [mul_pos hδ hq]).trans hd0,
    hd1.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le), hef, ?_, ?_,
    ⟨hp1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity)), hp2.trans (mul_le_mul_of_nonneg_right hb2 (by positivity))⟩,
    ⟨hl1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity)), hl2.trans (mul_le_mul_of_nonneg_right hb2 (by positivity))⟩⟩
  · intro u; exact_mod_cast (hc u).trans hd0
  · intro v; exact_mod_cast (ht v).trans hd0

end Erdos713.QuotTrim

#print axioms Erdos713.QuotTrim.regularize