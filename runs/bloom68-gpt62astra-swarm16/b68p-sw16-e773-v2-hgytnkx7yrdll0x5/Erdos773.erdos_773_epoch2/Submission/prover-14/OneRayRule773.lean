import Submission.OneRayFinite773
import Submission.PacketSlow773
import Submission.RayLagDivisor773

/-! # Subpower-cost fixed row-pair rule on the long/short scales -/
namespace Erdos773.OneRay
open Filter PacketSlow Finset RayLag RayPacket

/-- Simultaneous divisor-maximum allowance at every argument up to `4*N`.
The max with one avoids restrictions on finitely many initial cutoffs. -/
theorem slow_dBound {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    NatSlow N (fun k => max 1 (dBound (4*N k))) := by
  constructor
  · refine Eventually.of_forall (fun k => ?_)
    change (1:ℝ) ≤ (max 1 (dBound (4*N k)) : ℕ)
    exact_mod_cast (le_max_left 1 (dBound (4*N k)))
  · intro ε hε
    have ht := hN.eventually (eventually_dBound_scaled_pow 4 1 hε)
    have ho := (Slow.const hN (le_refl (1:ℝ))).bound hε
    filter_upwards [ht,ho] with k ht' ho'
    push_cast; exact max_le ho' (by simpa only [pow_one] using ht')

set_option exponentiation.threshold 2048 in
/-- A common slow budget covers all fixed pairs at once, with the original
integer/circle host and the original `OneRayAt` error `BM²/N`.
The quantification over all possible row inputs is *inside* the eventual. -/
theorem oneRay_rule {M K : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hK : NatSlow (fun k => M k ^ 1000) K) :
    ∃ B : ℕ → ℕ, NatSlow (fun k => M k ^ 1000) B ∧ ∀ᶠ k in atTop,
      OneRayAt (M k) (M k ^ 998) (M k ^ 1000) (K k) (B k) := by
  let m := 499
  let n := 16*m+3
  let N k := M k ^ 1000
  let H k := M k ^ 998
  let L k := ⌈1 + Real.log (4*(M k:ℝ))⌉₊
  let F k := K k ^ 2 + 256*K k ^ 4*L k ^ 2
  let Q k := ReturnRelation.packetCap 4 (F k) 1 n
  let P k := F k + 4*Q k
  let C k := RadixSlope773.slopeCost (8*m) (P k) * ReturnRelation.relCost 4 (F k) 1 n
  let Z k := RadixSlope773.freqCap (8*m) (P k)
  let V k := max 1 (dBound (4*N k))
  let U k := 16*(K k*P k^2)*K k^2*V k*V k
  let B k := Z k + U k + (Z k + 4*C k)*K k
  have hN : Tendsto N atTop atTop := cutoff_tendsto hM
  have hc (c : ℕ) (hc' : 0<c) : NatSlow N (fun _ => c) := PacketSlow.const hN c hc'
  have hL : NatSlow N L := logCap hM
  have hF : NatSlow N F := add hN (pow hK 2) (mul (mul (hc 256 (by decide)) (pow hK 4)) (pow hL 2))
  have hQ : NatSlow N Q := packetCap hN hF n
  have hP : NatSlow N P := add hN hF (mul (hc 4 (by decide)) hQ)
  have hC : NatSlow N C := mul (slopeCost hN hP (8*m)) (relCost hN hF (n:=n) (by dsimp [n]; omega))
  have hZ : NatSlow N Z := freqCap hN hP (8*m)
  have hV : NatSlow N V := slow_dBound hN
  have hG := mul hK (pow hP 2)
  have hU : NatSlow N U := mul (mul (mul (mul (hc 16 (by decide)) hG) (pow hK 2)) hV) hV
  have hB : NatSlow N B := add hN (add hN hZ hU) (mul (add hN hZ (mul (hc 4 (by decide)) hC)) hK)
  refine ⟨B,hB,?_⟩
  filter_upwards [hM.eventually_ge_atTop 4, PacketSlow.pos hK,
    eventually_const_mul_lt hM (pow hQ 2) 16,
    eventually_le hM (pow (heightFactor hN hP (8*m)) 4),
    eventually_const_mul_lt hM hK (64*n),
    eventually_const_mul_lt hM (mul hC hK) 1,
    eventually_const_mul_lt hM hG 2,
    eventually_const_mul_lt hM hK 2] with k hMk hKk rQ rH rW rC rG rK
  change 16*Q k^2<M k at rQ
  change 64*n*K k<M k at rW
  change 1*(C k*K k)<M k at rC
  rw [one_mul] at rC
  change 2*(K k*P k^2)<M k at rG
  have hM0 : 0<M k := by omega
  have hH : M k≤H k := Nat.le_self_pow (by decide : 998 ≠ 0) (M k)
  have hHM : N k = H k * M k^2 := (pow_add (M k) 998 2)
  apply oneRayAt (m:=m) (F:=F k) (P:=P k) (L:=L k) (by decide) hMk hKk
    (by dsimp [H,m]; rw [← pow_mul]) (Nat.pow_le_pow_right hM0 (by decide)) hHM
  have hSF : K k ^ 2 ≤ F k := Nat.le_add_right _ _
  have h1 : dBound (4*M k^2) ≤ V k := (dBound_mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hM0 (by decide : 2≤1000)))).trans (le_max_right _ _)
  have h2 : dBound (H k*(4*M k^2)) ≤ V k := by
    rw [show H k*(4*M k^2)=4*N k by rw [hHM]; ring]; exact le_max_right _ _
  have hUB : U k ≤ B k := le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hlags : 16*(K k*P k^2)*K k^2*dBound (4*M k^2)*dBound (H k*(4*M k^2)) ≤ U k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  exact ⟨by simpa only [←pow_two] using hSF,
    (Nat.le_self_pow (by decide : 2≠0) _).trans hSF,Nat.le_add_left _ _,Nat.le_ceil _,
    Nat.le_add_right _ _,Nat.le_add_left _ _,rQ.le,rH,rW.le,rC.trans_le hH,rG.le.trans hH,rK.le,
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),hlags.trans hUB,Nat.le_add_left _ _⟩

end Erdos773.OneRay
