import Submission.Energy
import Submission.Far

/-!
The projective diameter gives a scale common to all the local estimates.
At that scale a partner far from a fixed point must have a large prime-power
contribution to the reduced sum. The partners selected by any one prime form
a single tag class. Inside such a class the negative local gap grows with the
number of pairs, while all other primes together can supply only a gap linear
in the size of the class.
-/
namespace Erdos126
open Finset

private theorem cluster_estimate {B S : Finset ℕ} {p e : ℕ} {D : ℝ}
    (hBn : B.Nonempty) (hb : ∀ x ∈ B, 0 < x) (hprime : ∀ q ∈ S, q.Prime)
    (hS : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (rs x y).primeFactors ⊆ S)
    (hp : p ∈ S) (hD0 : 0 ≤ D) (hD : ∀ z ∈ B.offDiag, Real.log (rs z.1 z.2) ≤ D)
    (he : delta p < e) (htag : ∀ x ∈ B, ∀ y ∈ B, tag p e x = tag p e y) :
    ((B.card : ℝ) - 1) * (((e : ℝ) - delta p) * Real.log p) ≤ S.card * D := by
  classical
  let L (q : ℕ) := ∑ z ∈ B.offDiag, gap q z.1 z.2
  let W := ((e : ℝ) - delta p) * Real.log p
  have hsum : 0 ≤ ∑ q ∈ S, L q := by
    dsimp only [L]
    rw [sum_comm]
    apply sum_nonneg
    intro z hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact gap_sum_nonneg (hb _ hx) (hb _ hy) hne (hS _ hx _ hy hne)
  have hrest : ∑ q ∈ S.erase p, L q ≤ (S.card : ℝ) * (B.card * D) := calc
    ∑ q ∈ S.erase p, L q ≤ ∑ q ∈ S.erase p, (B.card : ℝ) * D := by
      refine sum_le_sum fun q hq => ?_
      have hqp := hprime q (mem_of_mem_erase hq)
      exact energy_le hqp hD0 hb hD (fun h => rs_level hqp h) (fun h => rd_level hqp h)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le)
        (mul_nonneg (Nat.cast_nonneg _) hD0)
  have hlocal : L p ≤ -((B.offDiag.card : ℝ) * W) := calc
    L p ≤ ∑ _ ∈ B.offDiag, -W := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
      exact cluster_gap (hprime p hp) he (hb _ hx) (hb _ hy) hne (htag _ hx _ hy)
    _ = _ := by simp
  rw [← S.sum_erase_add L hp] at hsum
  have hcount : (B.offDiag.card : ℝ) = (B.card : ℝ) * (B.card - 1 : ℝ) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_left _ hBn.card_pos), Nat.cast_mul]
    ring
  rw [hcount] at hlocal
  change ((B.card : ℝ) - 1) * W ≤ (S.card : ℝ) * D
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hBn.card_pos : (0 : ℝ) < B.card)).mp
  linarith only [hsum, hrest, hlocal]

/-- Bound a positive set supported on the prime set `S`. -/
private theorem card_pos_set_le {A S : Finset ℕ} (hcA : 1 < A.card)
    (hpos : ∀ x ∈ A, 0 < x) (hprime : ∀ p ∈ S, p.Prime)
    (hS : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (rs x y).primeFactors ⊆ S) :
    A.card ≤ 2 * S.card * (1 + 8 * S.card ^ 2) := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, hn₀⟩ := one_lt_card.mp hcA
  have hdiag : A.offDiag.Nonempty := ⟨(a₀, b₀), mem_offDiag.mpr ⟨ha₀, hb₀, hn₀⟩⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := A.offDiag.exists_max_image (fun z => ht z.1 z.2) hdiag
  obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
  let H := ht a b
  have h₂ : Real.log 2 ≤ H := log_two_le_ht (hpos a ha) (hpos b hb) hn
  have hH : 0 < H := (Real.log_pos (by norm_num : 1 < (2:ℝ))).trans_le h₂
  have hSn : S.Nonempty := by
    apply Nonempty.mono (hS a ha b hb hn)
    apply Nat.nonempty_primeFactors.mpr
    unfold rs
    have hu := Nat.div_gcd_pos_of_pos_left b (hpos a ha)
    have hv := Nat.div_gcd_pos_of_pos_right a (hpos b hb)
    omega
  have hD (z) (hz : z ∈ A.offDiag) : Real.log (rs z.1 z.2) ≤ 2 * H := by
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hz
    have hh : ht z.1 z.2 ≤ H := hmax z hz
    linarith only [log_rs_upper (hpos _ hx) (hpos _ hy), hh, h₂]
  have hc : ∀ p ∈ S, ∀ e : ℕ, delta p < e →
      H / (4 * (S.card : ℝ)) ≤ ((e : ℝ) - (delta p : ℝ)) * Real.log p →
      ∀ B : Finset ℕ, B ⊆ A → (∀ x ∈ B, ∀ y ∈ B, tag p e x = tag p e y) →
        B.card ≤ 1 + 8 * S.card ^ 2 := by
    intro p hp e he hw B hBA htag
    rcases B.eq_empty_or_nonempty with hBe | hBn
    · simp [hBe]
    have hE := cluster_estimate hBn (fun x h => hpos x (hBA h)) hprime
      (fun x hx y hy => hS x (hBA hx) y (hBA hy)) hp (show 0 ≤ 2 * H by positivity)
      (fun z hz => hD z (offDiag_mono hBA hz)) he htag
    have ht1 : (1 : ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from hBn.card_pos)
    have hbnd := (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht1)).trans hE
    have hspos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSn.card_pos
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hbnd
    have hmul : ((B.card : ℝ) - 1) * H ≤ (8 * (S.card : ℝ)^2) * H := by linarith only [hbnd]
    have hh := (mul_le_mul_iff_left₀ hH).mp hmul
    exact_mod_cast (show (B.card : ℝ) ≤ 1 + 8 * (S.card : ℝ)^2 by linarith only [hh])
  let F (u : ℕ) := A.filter fun x => H / 2 ≤ ht u x
  have hF (u : ℕ) (hu : u ∈ A) : (F u).card ≤ S.card * (1 + 8 * S.card ^ 2) :=
    far_card_le hu hpos hprime hSn hH hS hc
  have cover : A ⊆ F a ∪ F b := by
    intro x hx
    have hh := ht_triangle (hpos a ha) (hpos x hx) (hpos b hb)
    rw [ht_comm x b] at hh
    change H ≤ ht a x + ht b x at hh
    rcases le_or_gt (H/2) (ht a x) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by linarith only [hh, h]⟩)
  calc A.card ≤ (F a ∪ F b).card := card_le_card cover
       _ ≤ (F a).card + (F b).card := card_union_le ..
       _ ≤ S.card * (1 + 8 * S.card ^ 2) + S.card * (1 + 8 * S.card ^ 2) :=
         Nat.add_le_add (hF a ha) (hF b hb)
       _ = _ := by ring

/-- The size of an arbitrary finite set of naturals is at most cubic in the number
of primes supporting its restricted pair sums (with a constant for tiny sets). -/
theorem cardinality_bound (A : Finset ℕ) :
    let s := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card
    A.card ≤ 2 * s * (1 + 8 * s^2) + 2 := by
  let S := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors
  change A.card ≤ 2 * S.card * (1 + 8 * S.card ^ 2) + 2
  have herase : A.card - 1 ≤ (A.erase 0).card := pred_card_le_card_erase
  by_cases hc : 1 < (A.erase 0).card
  · have h := card_pos_set_le (S := S) hc
      (fun x hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1)
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun x hx y hy hn => rs_support_of_mem (mem_of_mem_erase hx) (mem_of_mem_erase hy) hn)
    omega
  · omega

end Erdos126
