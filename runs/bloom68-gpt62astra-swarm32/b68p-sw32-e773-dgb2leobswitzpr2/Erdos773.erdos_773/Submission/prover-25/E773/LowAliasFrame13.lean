import Submission.E773.FrameAliasTail
import Submission.E773.Laws
import Submission.E773.PacketScale13
import Submission.E773.TimeMultiplicity14

/-! # The high-order alias estimate on a prime band

The ensemble has budget `K`. Its angular sieve uses the larger budget `4 * K^2`
because `B.enough K` counts prime representatives, not the angles formed by pairs.
The order cutoff `2 * Y^5` is independent of both budgets.
-/

namespace E773.Alias13

/-- The frame and scale hypotheses of `FrameAlias.integrated_frame_tail`, before
choosing a cutoff or a test function. `Ka` is the angular sieve budget. -/
structure BandTailData {l : ℕ} (B : PrimeBand l) (Ka : ℕ) : Prop where
  hN : 0 < bigN l
  hR : (4 * short l ^ 6) ^ 4 ≤ bigN l
  hb : ∀ a ∈ B.angles, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (short l : ℤ)
  hinj : Set.InjOn D (B.angles : Set Ang)
  hsize : short l ^ 2 ≤ Ka * B.angles.card
  hdiv : ∀ q : ℕ, q ≤ 4 * short l ^ 6 → q.divisors.card ≤ Ka

set_option exponentiation.threshold 100000 in
/-- The fourth power of the maximal grid denominator fits in the physical interval. -/
theorem band_grid_range {l : ℕ} (hl : 2 ≤ l) : (4 * short l ^ 6) ^ 4 ≤ bigN l := by
  have h4 : 4 ≤ l ^ 2 := Nat.pow_le_pow_left hl 2
  calc
    (4 * short l ^ 6) ^ 4 ≤ (l ^ 2 * short l ^ 6) ^ 4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h4) _
    _ = l ^ 56 := by rw [short, ← pow_mul, ← pow_add, ← pow_mul]
    _ ≤ bigN l := Nat.pow_le_pow_right (by omega) (by decide : 56 ≤ 100000)

/-- Instantiate the angle-cardinality and divisor bounds with one sieve budget.
In particular `2 ≤ l` follows from `Budget l K` and `K ≤ l`. -/
theorem band_tail_data {l K : ℕ} (B : PrimeBand l) (hK : Budget l K)
    (henough : B.enough K) (hKl : K ≤ l) : BandTailData B (4 * K ^ 2) := by
  have hl : 2 ≤ l := hK.1.trans hKl
  have hR := band_grid_range hl
  have hKs : K < short l := hKl.trans_lt (lt_self_pow₀ hl (by decide : 1 < (2 : ℕ)))
  have hKa : K ≤ 4 * K ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hN : 0 < bigN l := by unfold bigN; exact pow_pos (by omega : 0 < l) _
  refine ⟨hN, hR, ?_, TimeMultiplicity14.norm_injOn_angles B, ?_, ?_⟩
  · intro a ha
    have F := B.frame_spec ha
    exact ⟨F.pos, F.lt, F.ub⟩
  · calc
      short l ^ 2 = height l := by rw [short, height, ← pow_mul]
      _ ≤ _ := B.height_le_card_angles henough hKs
  · intro q hq
    apply (hK.2.2 q _).trans hKa
    calc
      q ≤ 4 * short l ^ 6 := hq
      _ ≤ (4 * short l ^ 6) ^ 4 := Nat.le_self_pow (by decide) _
      _ ≤ bigN l := hR
      _ ≤ bigN l ^ 10 := Nat.le_self_pow (by decide) _
      _ ≤ 100 * bigN l ^ 10 := Nat.le_mul_of_pos_left _ (by decide)

open MeasureTheory
open scoped BigOperators

/-- High-order Haar tail for every prime band with ensemble budget `K`. The only
restriction on the cutoff parameter is `0 < Y`; the finite lag set `G` is arbitrary. -/
theorem band_tail {l K Y : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hKl : K ≤ l) (hY : 0 < Y) (z : RF) (hs : supp (pos (bigN l)) z)
    (hz : ∀ n, |z n| ≤ 1) (G : Finset ℤ) :
    avg B.angles (fun a => ∑ g ∈ G, ∫ x : T, ‖W (bigN l) z g x‖ ^ 2 *
      ∑ v ∈ (torsionGrid (frameDen a)).filter (2 * Y ^ 5 < addOrderOf ·),
        ‖W (bigN l) z g (x + v)‖ ^ 2) ≤ 28 * (4 * (K : ℝ) ^ 2) ^ 2 / Y := by
  have F := band_tail_data B hK henough hKl
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    FrameAlias.integrated_frame_tail B.angles (short l) Y (4 * K ^ 2) (bigN l) F.hN F.hR hY
      F.hb F.hinj F.hsize F.hdiv z hs hz G

open PacketScale13

/-- Numerical inputs to the pointwise small-entry and stride-transposition estimates.
`J` controls the angular trim; it need not be the ensemble or sieve budget. -/
structure BandSlotData (l : ℕ) (a : Ang) (J c m : ℕ) : Prop where
  hN : 0 < bigN l
  hc : 0 < c
  hP : 0 < baseCount (bigN l) (U a).toNat (V a).toNat
  hm : 0 < m
  hcd : c ≤ (D a).toNat
  hdN : (D a).toNat ≤ bigN l
  hdc : (D a).toNat ≤ J * c
  hL : 4 * bigN l < baseCount (bigN l) (U a).toNat (V a).toNat * m
  hLK : baseCount (bigN l) (U a).toNat (V a).toNat * m ≤ 9 * J * bigN l
  hcop : c.Coprime m
  hden : c * m = frameDen a

/-- Convert just the two integer trim inequalities of one angle into the natural
slot bounds. No budget, uniform choice of slot, or trim on the other angles is required. -/
theorem band_slot_data {l J c m : ℕ} (B : PrimeBand l) {a : Ang} (ha : a ∈ B.angles)
    (s : slot (D a).toNat (U a).toNat (V a).toNat c m)
    (hU : (height l : ℤ) ≤ (J : ℤ) * U a) (hV : (height l : ℤ) ≤ (J : ℤ) * V a) :
    BandSlotData l a J c m := by
  have F := B.frame_spec ha
  have H := frameData B ha
  have hD := F.pos_U.trans F.lt_UD
  have hdH : (D a).toNat ≤ height l := by have := F.ub_norm; omega
  have hdN := hdH.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (height_sq_le_bigN l))
  have hN := H.pos_u.trans_le (H.le_ud.trans hdN)
  have hdu : (D a).toNat ≤ J * (U a).toNat := by
    apply Int.ofNat_le.mp
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg hD.le, Int.toNat_of_nonneg F.pos_U.le]
      using F.ub_norm.trans hU
  have hdv : (D a).toNat ≤ J * (V a).toNat := by
    apply Int.ofNat_le.mp
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg hD.le, Int.toNat_of_nonneg F.pos_V.le]
      using F.ub_norm.trans hV
  have hdc : (D a).toNat ≤ J * c := by
    rcases s with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hdu.trans (Nat.mul_le_mul_left J H.le_ud), hdu, hdv]
  obtain ⟨hc, hcd, hm⟩ := slot_height H.pos_u H.pos_v H.le_ud H.le_vd s
  have hcm := slot_eq s
  obtain ⟨hL, hLK⟩ := slot_bounds (Nat.mul_pos H.pos_u H.pos_v) H.uv_le hc hcd hdc hcm
  exact ⟨hN, hc, Nat.succ_pos _, hm, hcd, hdN, hdc,
    (Nat.mul_lt_mul_of_pos_right (by decide : 4 < 8) hN).trans_le hL, hLK,
    slot_coprime H.du H.dv H.uv s, hcm⟩

end E773.Alias13
