import Submission.Height
import Submission.LocalWitness
import Submission.LogWeights
import Submission.Reflection

/-!
# A polynomial bound on the size of a set with smooth restricted pair sums

Take two anchors realizing the maximum logarithmic height `H`. Every vertex is far
from one anchor, so some prime witnesses a negative weight of size at least `T = H/(4r)`
there, where `r` is the number of primes. Two witnesses at the same anchor and prime
have mutual weight at least `T` at that prime. Summing over such a class, the reflected
lower bound for the other primes allows only quadratically many vertices in the class.
-/

namespace Erdos126
open Finset

/-- A class with a positive contribution at every off-diagonal pair from the same prime
cannot be large: its quadratic contribution must be offset by linear diagonal errors. -/
private theorem class_bound {B S : Finset ℕ} {p : ℕ} (hpS : p ∈ S) {H T : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hscale : 4 * (S.card : ℝ) * T = H)
    (hlower : ∀ q ∈ S, -((B.card : ℝ) * (2 * H)) ≤ ∑ z ∈ B.offDiag, weight q z.1 z.2)
    (hupper : ∀ z ∈ B.offDiag, ∑ q ∈ S, weight q z.1 z.2 ≤ 0)
    (hwin : ∀ z ∈ B.offDiag, T ≤ weight p z.1 z.2) :
    B.card ≤ 1 + 8 * S.card ^ 2 := by
  by_cases hB : B.card = 0
  · simp [hB]
  have ht : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
  let e (q : ℕ) := ∑ z ∈ B.offDiag, weight q z.1 z.2
  have hall : ∑ q ∈ S, e q ≤ 0 := by
    dsimp only [e]
    rw [sum_comm]
    exact sum_nonpos hupper
  rw [← S.sum_erase_add e hpS] at hall
  have hc : ((S.erase p).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_erase_le
  have herr : (S.card : ℝ) * (-((B.card : ℝ) * (2 * H))) ≤ ∑ q ∈ S.erase p, e q := calc
    _ ≤ ((S.erase p).card : ℝ) * (-((B.card : ℝ) * (2 * H))) :=
      mul_le_mul_of_nonpos_right hc (neg_nonpos.mpr (by positivity))
    _ = ∑ _q ∈ S.erase p, (-((B.card : ℝ) * (2 * H))) := by simp
    _ ≤ _ := sum_le_sum fun q hq => hlower q (mem_of_mem_erase hq)
  have hwin' : ((B.offDiag.card : ℝ) * T) ≤ e p := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hwin
  have hcard : B.card ≤ B.card * B.card := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hB)
  rw [offDiag_card, Nat.cast_sub hcard, Nat.cast_mul] at hwin'
  have hsize : ((B.card : ℝ) - 1) * T ≤ (S.card : ℝ) * (2 * H) := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hwin', herr, hall]
  rw [← hscale] at hsize
  have hcancel : ((B.card : ℝ) - 1) * T ≤ (8 * (S.card : ℝ)^2) * T := by
    linarith only [hsize]
  have := (mul_le_mul_iff_left₀ hT).mp hcancel
  exact_mod_cast (show (B.card : ℝ) ≤ 1 + 8 * (S.card : ℝ)^2 by linarith only [this])

/-- If all restricted pair sums of a set of at least two positive integers are supported
on the primes in `S`, its size is bounded by a cubic polynomial in `S.card`. -/
theorem positive_card_bound (X S : Finset ℕ) (hX : ∀ x ∈ X, 0 < x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (x + y).primeFactors ⊆ S) (hsize : 1 < X.card) :
    X.card ≤ 2 * S.card * (1 + 8 * S.card^2) := by
  classical
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hsize
  have hne : X.offDiag.Nonempty := ⟨(b, c), mem_offDiag.mpr ⟨hb, hc, hbc⟩⟩
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := exists_max_image X.offDiag
    (fun z => logHeight z.1 z.2) hne
  obtain ⟨hu, hv, huv'⟩ := mem_offDiag.mp huv
  let H := logHeight u v
  have hmax' {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : logHeight x y ≤ H :=
    hmax (x, y) (mem_offDiag.mpr ⟨hx, hy, hxy⟩)
  have hlarge : Real.log 2 ≤ H := logHeight_two_le (hX u hu) (hX v hv) huv'
  have hH : 0 < H := (Real.log_pos (by norm_num)).trans_le hlarge
  have hSne : S.Nonempty := by
    have hu0 := hX u hu
    have hv0 := hX v hv
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := u + v) (by omega)
    exact ⟨p, hs u hu v hv huv' (hp.mem_primeFactors hd (by omega))⟩
  have hr : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hSne)
  let T := H / (4 * (S.card : ℝ))
  have hT : 0 < T := div_pos hH (by positivity)
  have hscale : 4 * (S.card : ℝ) * T = H := by
    dsimp only [T]
    field_simp
  let block (a p : ℕ) := X.filter (fun x => a ≠ x ∧ T ≤ -weight p a x)
  have bound (a : ℕ) (ha : a ∈ X) (p : ℕ) (hp : p ∈ S) :
      (block a p).card ≤ 1 + 8 * S.card^2 := by
    let B := block a p
    have sub : B ⊆ X := filter_subset _ _
    have mem {x : ℕ} (hx : x ∈ B) : a ≠ x ∧ T ≤ -weight p a x := (mem_filter.mp hx).2
    have pos {x : ℕ} (hx : x ∈ B) := hX _ (sub hx)
    apply class_bound (B := B) hp hH hT hscale
    · intro q hq
      apply reflected_lower B q (hprime q hq) (fun _ hx => pos hx) _ (by positivity)
      intro x hx y hy hxy
      calc
        |weight q x y| ≤ Real.log (pairNum x y : ℝ) :=
          abs_weight_le_num (hprime q hq) (pos hx) (pos hy) hxy
        _ ≤ Real.log 2 + logHeight x y := height_num_upper (pos hx) (pos hy) hxy
        _ ≤ 2 * H := by linarith only [hlarge, hmax' (sub hx) (sub hy) hxy]
    · intro z hz
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hz
      exact sum_weight_nonpos (pos hx) (pos hy) hxy (hs _ (sub hx) _ (sub hy) hxy)
    · intro z hz
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hz
      exact weight_same_side (hprime p hp) (hX _ ha) (pos hx) (pos hy) (mem hx).1 (mem hy).1
        hxy hT (mem hx).2 (mem hy).2
  have cover : X ⊆ (S.biUnion (block u)) ∪ (S.biUnion (block v)) := by
    intro x hx
    have hit {a : ℕ} (ha : a ∈ X) (hfar : H/2 ≤ logHeight a x) : x ∈ S.biUnion (block a) := by
      have hax : a ≠ x := by
        rintro rfl
        rw [logHeight_self (hX _ ha)] at hfar
        linarith
      have hmass : ∑ _p ∈ S, T ≤ ∑ p ∈ S, max (-weight p a x) 0 := by
        rw [sum_neg_weight (hX _ ha) (hX _ hx) hax (hs _ ha _ hx hax), sum_const, nsmul_eq_mul]
        linarith only [hscale, hfar, height_num_lower (hX _ ha) (hX _ hx) hax]
      obtain ⟨p, hp, hval⟩ := exists_le_of_sum_le hSne hmass
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hax,
        (le_max_iff.mp hval).resolve_right (not_le.mpr hT)⟩⟩
    have htri : H ≤ logHeight u x + logHeight x v :=
      logHeight_tri (hX _ hu) (hX _ hv) (hX _ hx)
    rw [logHeight_comm x v] at htri
    rcases le_total (logHeight u x) (logHeight v x) with h | h
    · exact mem_union_right _ (hit hv (by linarith only [htri, h]))
    · exact mem_union_left _ (hit hu (by linarith only [htri, h]))
  calc
    X.card ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add (card_biUnion_le_card_mul S (block u) _ (bound u hu))
      (card_biUnion_le_card_mul S (block v) _ (bound v hv))
    _ = _ := by ring

end Erdos126
