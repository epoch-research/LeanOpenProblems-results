import Submission.E773.AliasNotation13
import Submission.E773.CRTTriangle6

/-! # From bounded alias moments to weighted sums on the actual labels

The ambient angles, not the surviving angles or labels, set the denominator.
The packet comparison is with the counting-measure norm `CRTTriangle6.gridPacketL2`.
There is no analytic averaging, scale estimate, or CRT inequality in this adapter.
-/

namespace E773.Alias13
open Finset
noncomputable section

/-- The integer lags which occur at `a` in the caller's actual set of labels. -/
def lagFiber (R : Finset (Ang × ℤ)) (a : Ang) : Finset ℤ :=
  (R.filter (fun r => r.1 = a)).image Prod.snd

@[simp] theorem mem_lagFiber {R : Finset (Ang × ℤ)} {a : Ang} {k : ℤ} :
    k ∈ lagFiber R a ↔ (a, k) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨a', k'⟩, hr, rfl⟩ := mem_image.mp h
    rw [← (mem_filter.mp hr).2]
    exact (mem_filter.mp hr).1
  · intro h
    exact mem_image.mpr ⟨(a, k), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- Reindex the *original* angular average, including angles with empty label fiber.
Neither the scale nor the angle count is assumed positive. -/
theorem avg_fiber_eq_sum_labels {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) (N : ℕ) (F : Ang → ℤ → ℝ) :
    avg A (fun a => (D a : ℝ) / N * ∑ k ∈ lagFiber R a, F a k) =
      ∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * F r.1 r.2 := by
  classical
  let G := fun r : Ang × ℤ => (D r.1 : ℝ) / ((N : ℝ) * A.card) * F r.1 r.2
  change _ = ∑ r ∈ R, G r
  rw [← sum_fiberwise_of_maps_to hR G, avg, sum_div]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ k ∈ lagFiber R a, G (a, k) := by
      dsimp only [G]
      rw [← mul_sum, div_mul_eq_div_div]
      ring
    _ = _ := by
      apply sum_bij (fun k _ => (a, k))
      · intro k hk; exact mem_filter.mpr ⟨mem_lagFiber.mp hk, rfl⟩
      · intro k _ k' _ heq; exact congrArg Prod.snd heq
      · rintro ⟨a', k⟩ hr
        rw [← (mem_filter.mp hr).2]
        exact ⟨k, mem_lagFiber.mpr (mem_filter.mp hr).1, rfl⟩
      · intro _ _; rfl

/-- Transport an angular estimate with the canonical lag fibers. -/
theorem sum_labels_le_of_avg {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) {N : ℕ} {F : Ang → ℤ → ℝ} {C : ℝ}
    (havg : avg A (fun a => (D a : ℝ) / N * ∑ k ∈ lagFiber R a, F a k) ≤ C) :
    (∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * F r.1 r.2) ≤ C :=
  (avg_fiber_eq_sum_labels hR N F).symm.le.trans havg

/-- Version for existing angle-dependent lag sets, specified only on the ambient angles. -/
theorem sum_labels_le_of_avg_of_mem {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) {S : Ang → Finset ℤ}
    (hS : ∀ a ∈ A, ∀ k, k ∈ S a ↔ (a, k) ∈ R) {N : ℕ} {F : Ang → ℤ → ℝ} {C : ℝ}
    (havg : avg A (fun a => (D a : ℝ) / N * ∑ k ∈ S a, F a k) ≤ C) :
    (∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * F r.1 r.2) ≤ C := by
  apply sum_labels_le_of_avg hR
  convert! havg using 1
  unfold avg
  congr 1
  apply sum_congr rfl
  intro a ha
  dsimp only
  rw [show lagFiber R a = S a from Finset.ext fun k => mem_lagFiber.trans (hS a ha k).symm]

/-- A strict mask on the CRT grid gives exactly `lowSq`, even for a signed amplitude. -/
theorem masked_packet_sq (P m b : ℕ) (A : T → ℝ) (τ : ℝ) :
    CRTTriangle6.gridPacketL2 P m b (fun t => if A t < τ then A t else 0) ^ 2 =
      lowSq P m A τ b := by
  rw [CRTTriangle6.gridPacketL2, CRTTriangle6.packetL2_sq]
  simp only [lowSq, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rfl

/-- The masked CRT fourth power is the square of the small packet mass. -/
theorem masked_packet_fourth (P m b : ℕ) (A : T → ℝ) (τ : ℝ) :
    CRTTriangle6.gridPacketL2 P m b (fun t => if A t < τ then A t else 0) ^ 4 =
      lowSq P m A τ b ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, masked_packet_sq]

/-- Small packet mass is never bigger than the full mass, at any real cutoff. -/
theorem lowSq_le_packet_sq (P m b : ℕ) (A : T → ℝ) (τ : ℝ) :
    lowSq P m A τ b ≤ CRTTriangle6.gridPacketL2 P m b A ^ 2 := by
  rw [CRTTriangle6.gridPacketL2, CRTTriangle6.packetL2_sq]
  apply sum_le_sum
  intro v _
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Consequently the truncated fourth moment is controlled by the full fourth moment,
not the square of the sum over different bases. -/
theorem lowSq_sq_le_packet_fourth (P m b : ℕ) (A : T → ℝ) (τ : ℝ) :
    lowSq P m A τ b ^ 2 ≤ CRTTriangle6.gridPacketL2 P m b A ^ 4 := by
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl)
    (lowSq_le_packet_sq P m b A τ) 2

/-- Removing the mask is exact when every *sample in this packet* passes it. -/
theorem lowSq_eq_full_of_lt {P m b : ℕ} {A : T → ℝ} {τ : ℝ}
    (h : ∀ v ∈ range m, A (gridPt (P * m) (b + P * v)) < τ) :
    lowSq P m A τ b = ∑ v ∈ range m, A (gridPt (P * m) (b + P * v)) ^ 2 :=
  sum_congr rfl fun v hv => if_pos (h v hv)

/-- The full fourth moment for a strict cutoff which misses no sample. -/
theorem packet_fourth_of_lt {P m b : ℕ} {A : T → ℝ} {τ : ℝ}
    (h : ∀ v ∈ range m, A (gridPt (P * m) (b + P * v)) < τ) :
    CRTTriangle6.gridPacketL2 P m b A ^ 4 = lowSq P m A τ b ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, CRTTriangle6.gridPacketL2, CRTTriangle6.packetL2_sq,
    lowSq_eq_full_of_lt h]
  rfl

/-- A `pos N`-supported, unit-bounded input has unit-bounded ambiguity amplitude.
This is just the triangle inequality on the `N` possible terms; no Parseval or L² input. -/
theorem norm_W_le_one_of_bounded {N : ℕ} {z : RF} (hs : supp (pos N) z)
    (hz : ∀ n, |z n| ≤ 1) (h : ℤ) (t : T) : ‖W N z h t‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN, W]
  have hsub : pos N ⊆ box N := by
    intro n hn
    simp only [pos, box, mem_Icc] at hn ⊢
    omega
  let f := fun n : ℤ => (z (n + h) * z n : ℝ) * e ((-n) • t)
  have heq : ∑ n ∈ pos N, f n = ∑ n ∈ box N, f n :=
    sum_subset hsub fun n _ hn => by simp [f, hs n hn]
  change ‖(∑ n ∈ box N, f n) / (N : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_natCast, ← heq]
  apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN) : 0 < (N : ℝ))).2
  calc
    _ ≤ ∑ n ∈ pos N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ pos N, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      simp only [f, norm_mul, TorsionKernel.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul (hz (n+h)) (hz n) (abs_nonneg _) zero_le_one
    _ = _ := by simp [pos, Int.card_Icc]

/-- Arbitrary strict cutoff, retaining the actual masked CRT packets. -/
theorem masked_fourth_labels_le {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) {N : ℕ} {P m : Ang → ℕ} {F : Ang → ℤ → T → ℝ} {τ C : ℝ}
    (havg : avg A (fun a => (D a : ℝ) / N * ∑ k ∈ lagFiber R a, ∑ b ∈ range (P a),
      lowSq (P a) (m a) (F a k) τ b ^ 2) ≤ C) :
    (∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * ∑ b ∈ range (P r.1),
      CRTTriangle6.gridPacketL2 (P r.1) (m r.1) b
        (fun t => if F r.1 r.2 t < τ then F r.1 r.2 t else 0) ^ 4) ≤ C := by
  simp_rw [masked_packet_fourth]
  exact sum_labels_le_of_avg hR havg

/-- One can instead use the full packets if the cutoff contains the actual samples
on the retained labels. In particular a consumer may supply its own pointwise cap. -/
theorem full_fourth_labels_le_of_lt {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) {N : ℕ} {P m : Ang → ℕ} {F : Ang → ℤ → T → ℝ} {τ C : ℝ}
    (hpass : ∀ r ∈ R, ∀ b ∈ range (P r.1), ∀ v ∈ range (m r.1),
      F r.1 r.2 (gridPt (P r.1 * m r.1) (b + P r.1 * v)) < τ)
    (havg : avg A (fun a => (D a : ℝ) / N * ∑ k ∈ lagFiber R a, ∑ b ∈ range (P a),
      lowSq (P a) (m a) (F a k) τ b ^ 2) ≤ C) :
    (∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * ∑ b ∈ range (P r.1),
      CRTTriangle6.gridPacketL2 (P r.1) (m r.1) b (F r.1 r.2) ^ 4) ≤ C := by
  refine le_of_eq_of_le (sum_congr rfl fun r hr => ?_) (sum_labels_le_of_avg hR havg)
  exact congrArg (_ * ·) (sum_congr rfl fun b hb => packet_fourth_of_lt (hpass r hr b hb))

/-- The bounded-slot ensemble estimate at cutoff `2`, written as a literal weighted
sum of the fourth powers of the **full** CRT packets on the actual labels. The lag
and the packet dimensions may vary; neither positivity nor a CRT hypothesis is needed. -/
theorem full_fourth_labels_le {A : Finset Ang} {R : Finset (Ang × ℤ)}
    (hR : ∀ r ∈ R, r.1 ∈ A) {N : ℕ} {z : RF} (hs : supp (pos N) z)
    (hz : ∀ n, |z n| ≤ 1) {P m : Ang → ℕ} {lag : Ang → ℤ → ℤ} {C : ℝ}
    (havg : avg A (fun a => (D a : ℝ) / N * ∑ k ∈ lagFiber R a, ∑ b ∈ range (P a),
      lowSq (P a) (m a) (fun x => ‖W N z (lag a k) x‖) 2 b ^ 2) ≤ C) :
    (∑ r ∈ R, (D r.1 : ℝ) / ((N : ℝ) * A.card) * ∑ b ∈ range (P r.1),
      CRTTriangle6.gridPacketL2 (P r.1) (m r.1) b (fun x => ‖W N z (lag r.1 r.2) x‖) ^ 4) ≤ C := by
  apply full_fourth_labels_le_of_lt (P := P) (m := m) (N := N) (τ := 2)
    (F := fun a k x => ‖W N z (lag a k) x‖) hR _ havg
  intro r _ b _ v _
  exact (norm_W_le_one_of_bounded hs hz (lag r.1 r.2) _).trans_lt (by norm_num)

end
end E773.Alias13
