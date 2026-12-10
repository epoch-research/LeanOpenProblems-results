import Submission.E773.TailBudget5
import Submission.E773.TailLabels

/-! The actual labelled four-cycle estimate at the single small threshold required
by the finite one-heavy inverse. All polynomial losses are pure integer powers. -/
noncomputable section
namespace E773.TailReady5
open Finset TailScale5

/-- Use the physical labelled estimate, at arbitrary target precision, with four
separate polynomial allowances. It also applies to an empty or sparse label set. -/
theorem scatter_poly {ι : Type*} {Y J M P j m c l p : ℕ}
    (S : Finset ι) (gap : ι → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)] {C : ℝ}
    (hP : 2 ≤ P) (hY : height P (TailBudget5.loss j m c l) p ≤ Y)
    (hM : M ≤ P^m) (hJ : J ≤ P^j * rootN Y) (hC' : C ≤ (P:ℝ)^c)
    (hL : 3 + Real.log (Y:ℝ) ≤ (P:ℝ)^l)
    (hr : TailPrice.RareOn S q C J Y) (hC : 1 ≤ C) (hI : (S.image gap).card ≤ J)
    (hf : ∀ h ∈ S.image gap, (S.filter fun i => gap i = h).card ≤ M)
    (hq : ∀ i ∈ S, q i ≤ Y^4)
    (u v : Wave) (flip : ι → Bool) (θ : ι → ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    (∑ i ∈ S, TailLabels.B Y (threshold P (TailBudget5.loss j m c l) p) u v
        (gap i) (q i) (flip i) (θ i)) ≤ (rootN Y:ℝ)/(P:ℝ)^p := by
  obtain ⟨A,_,hB,h4⟩ := TailLabels.scatter S gap q hr hC hI hf hq
    (D_pos hP) (D_le_G hP) hY (threshold_pos hP) u v flip θ hsu hsv hu hv
  have hN : 0 < rootN Y := pow_pos ((height_pos hP).trans_le hY) _
  exact TailBudget5.label_bound hP hN (Nat.cast_nonneg _) hC
    (by exact_mod_cast hM) (by exact_mod_cast hJ) hC' hL hY h4 hB

/-- A quartic-divisor cap at most `P` costs at most `P^11`, even at `P=2`. -/
theorem rarity_pow {L P : ℕ} (hP : 2≤P) (hL : L≤P) : 102*L^4 ≤ P^11 := by
  have hc : 102 ≤ P^7 := (by decide : 102 ≤ 2^7).trans (Nat.pow_le_pow_left hP 7)
  exact (Nat.mul_le_mul hc (Nat.pow_le_pow_left hL 4)).trans_eq (pow_add P 7 4).symm

/-- Concrete polynomial form for the peak extractor (`p=50`). A single `P` can
dominate all three arithmetic inputs. No local spectral or Cauchy hypothesis. -/
theorem scatter50 {ι : Type*} {Y J M P : ℕ}
    (S : Finset ι) (gap : ι → ℤ) (q : ι → ℕ) [∀ i, NeZero (q i)] {C : ℝ}
    (hP : 2≤P) (hY : P^11120≤Y)
    (hM : M≤P) (hJ : J≤64*rootN Y) (hC' : C≤(P:ℝ)^11)
    (hL : 3+Real.log (Y:ℝ)≤P)
    (hr : TailPrice.RareOn S q C J Y) (hC : 1≤C) (hI : (S.image gap).card≤J)
    (hf : ∀ h ∈ S.image gap, (S.filter fun i => gap i = h).card ≤ M)
    (hq : ∀ i ∈ S, q i ≤ Y^4)
    (u v : Wave) (flip : ι → Bool) (θ : ι → ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    (∑ i ∈ S, TailLabels.B Y (1/((P^1112:ℕ):ℝ)) u v (gap i) (q i) (flip i) (θ i))
      ≤ (rootN Y:ℝ)/(P:ℝ)^50 := by
  have hj : J≤P^6*rootN Y := hJ.trans (Nat.mul_le_mul_right _ (show 64≤P^6 from Nat.pow_le_pow_left hP 6))
  have hheight : height P (TailBudget5.loss 6 1 11 1) 50 ≤ Y := by
    rw [height_eq, show 40*(TailBudget5.loss 6 1 11 1 +4*50+3)=11120 by decide]; exact hY
  have hthr : threshold P (TailBudget5.loss 6 1 11 1) 50 = 1/((P^1112:ℕ):ℝ) := by
    rw [threshold_eq, show 4*(TailBudget5.loss 6 1 11 1 +4*50+3)=1112 by decide, Nat.cast_pow]
  have b := scatter_poly (j:=6) (m:=1) (c:=11) (l:=1) (p:=50) S gap q hP
    hheight (by simpa only [pow_one] using hM) hj hC'
    (by simpa only [pow_one] using hL) hr hC hI hf hq u v flip θ hsu hsv hu hv
  simpa only [hthr] using b

end E773.TailReady5
