import Submission.RayPacketCore773
import Submission.PacketLifts773
import Submission.PacketFinish773
import Submission.ReturnRelation773

/-! # A single row pair gives many distinct packets on the unscaled plus host

The two row signs and the shared phase enter through `OneRayAt`. Scaling a
vertical phase need not preserve doubling; the extra factor of `K` is included
in the envelope `F`. Every output is a count of actual signed lags, not pairs.
-/
namespace Erdos773.OneRay
open Finset RowRays RayHost RayLag RadixSlope773 ReturnRelation RayPacket
open scoped Pointwise

/-- Simultaneous envelope for the natural costs in the one-pair construction.
The fields are split so that the three growing geometric scales need not enter
any *subpower* budget. -/
structure Rates (m M H K F P B L : ℕ) : Prop where
  smallHost : K*K ≤ F
  density : K ≤ F
  diff : 256*K^4*L^2 ≤ F
  log : 1 + Real.log (4*(M:ℝ)) ≤ L
  largeP : F ≤ P
  short : 4 * packetCap 4 F 1 (16*m+3) ≤ P
  roomCap : 16 * packetCap 4 F 1 (16*m+3)^2 ≤ M
  roomHeight : heightFactor (8*m) P ^ 4 ≤ M
  roomWindow : 64*(16*m+3)*K ≤ M
  roomSlope : (slopeCost (8*m) P * relCost 4 F 1 (16*m+3))*K < H
  roomBase : 2*(K*P^2) ≤ H
  roomRoot : 2*K ≤ M
  frequency : freqCap (8*m) P ≤ B
  lags : 16*(K*P^2)*K^2*dBound (4*M^2)*dBound (H*(4*M^2)) ≤ B
  width : (freqCap (8*m) P + 4*(slopeCost (8*m) P * relCost 4 F 1 (16*m+3)))*K ≤ B

/-- Finite row-pair synthesis, with an explicit fixed aspect bound `H ≤ (M²)^m`.
The modulus factor `l` may have either sign or be zero. The original signed
horizontal coordinates are never changed. -/
theorem oneRayAt {m M H N K F P B L : ℕ} (hm : 0 < m) (hM : 4 ≤ M) (hK : 0 < K)
    (hcover : H ≤ (M^2)^m) (hH : M^3 ≤ H) (hN : N = H*M^2)
    (rates : Rates m M H K F P B L) : OneRayAt M H N K B := by
  classical
  intro Yp Ym l A T φ hYp _ hAbox hAdens input
  let R (a : ℤ) := squareDiffs (T a)
  let e : ℝ := (K:ℝ)*(M:ℝ)^2/N
  let F₀ := freqCap (8*m) P
  let C := slopeCost (8*m) P * relCost 4 F 1 (16*m+3)
  have hM0 : 0 < M := by omega
  have hD : 16 ≤ M^2 := (by decide : 16 ≤ 4^2).trans (Nat.pow_le_pow_left hM _)
  have hH1 : M ≤ H := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hH
  have hH0 : (0:ℝ)<H := by exact_mod_cast hM0.trans_le hH1
  have hM' : (0:ℝ)<M := by exact_mod_cast hM0
  have hN' : (N:ℝ) = H*(M:ℝ)^2 := by exact_mod_cast hN
  have he : e=(K:ℝ)/H := by dsimp [e]; rw [hN']; field_simp
  have he0 : 0≤e := by dsimp [e]; positivity
  have hA : 2 ≤ A.card := by
    by_contra! h
    have h' := hAdens.trans (Nat.mul_le_mul_left K (show A.card≤1 by omega))
    have := rates.roomRoot; omega
  have hboxA (a) (ha : a ∈ A) := abs_le.mpr (mem_Icc.mp (hAbox ha))
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (by omega : 0<A.card)
  have hTd (a) (ha : a ∈ A) := (input a ha).2.1
  have hTb (a) (ha : a ∈ A) := (input a ha).1
  have hhit (a) (ha : a ∈ A) (r) (hr : r ∈ R a) := (input a ha).2.2 r hr
  have hT0 : 0 < (T a₀).card := by
    by_contra! H₀
    have : (T a₀).card=0 := by omega
    have h0 := hTd a₀ ha₀
    rw [this,Nat.mul_zero] at h0
    omega
  obtain ⟨n,hn⟩ := card_pos.mp hT0
  have hY := (PacketLifts.hosts_nonempty_of_hit
    (hhit a₀ ha₀ 0 (mem_squareDiffs.mpr ⟨n,hn,n,hn,sub_self _⟩))).1
  obtain ⟨hne,hd,hf,hl⟩ := PacketLifts.plus_inputs hY hYp hhit
  have box (a) (ha : a ∈ A) : R a ⊆ Icc (-((4:ℤ)*(M^2:ℕ))) ((4:ℤ)*(M^2:ℕ)) := by
    intro r hr
    exact mem_Icc.mpr (abs_le.mp (by simpa only [Nat.cast_pow] using abs_of_mem_squareDiffs (hTb a ha) hr))
  have den (a) (ha : a ∈ A) : M^2 ≤ F*(R a).card :=
    (rich_squareDiffs_nat hM0 (hTb a ha) (hTd a ha) rates.log).trans
      (Nat.mul_le_mul_right _ rates.diff)
  have window : (M^2:ℕ)*(2*((16*m+3:ℕ):ℝ)*e) ≤ 1/32 := by
    have h := (Nat.mul_le_mul_right (M^2) rates.roomWindow).trans
      (show M*M^2 ≤ H by simpa [pow_succ,mul_comm] using hH)
    have h' : 64*((16*m+3:ℕ):ℝ)*K*(M:ℝ)^2 ≤ H := by exact_mod_cast h
    rw [he]; push_cast; push_cast at h'; field_simp; linarith
  have width : (C:ℝ)*e<1 := by
    rw [he,← mul_div_assoc,div_lt_one hH0]; exact_mod_cast rates.roomSlope
  have room : heightFactor (8*m) P ^ 4 ≤ M^2 :=
    rates.roomHeight.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  obtain ⟨S,v,G,hS,hSF,hG,hc,base⟩ := richRay_slope (C:=4) hA hm
    (hK.trans_le rates.density) rates.largeP (hAdens.trans (Nat.mul_le_mul_right _ rates.density))
    hboxA hcover hD he0 hne (hd.trans (Nat.mul_le_mul_right _ rates.smallHost))
    (fun h => (hf h).trans rates.density) box den hl rates.short
    (by simpa only [pow_two,Nat.sqrt_eq] using rates.roomCap) window room width
  let η : ℝ := (C:ℝ)*e/(M^2:ℕ)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hbase (a) (ha : a ∈ G) : ‖S • φ a - a • (v : Phase)‖ ≤ η :=
    PacketLifts.norm_sub_of_near (base a ha)
  have hdG : H ≤ (K*P^2)*G.card := by
    simpa only [mul_assoc] using hAdens.trans (Nat.mul_le_mul_left K hc)
  obtain ⟨U,hU,hpack⟩ := PacketFinish.rich_square_packets rates.roomBase rates.roomRoot
    hdG (fun a ha => hboxA a (hG ha)) (fun a ha => hTd a (hG ha)) (fun a ha => hTb a (hG ha))
    (fun a ha => hhit a (hG ha)) hbase hη
  refine ⟨S,(v : Phase),U,hS,hSF.trans rates.frequency,hN.le.trans (hU.trans
    (Nat.mul_le_mul_right _ rates.lags)),?_⟩
  intro h hh
  obtain ⟨hb,z,hz,err⟩ := hpack h hh
  refine ⟨by simpa only [hN] using hb,z,hz,err.trans ?_⟩
  have h': (F₀:ℝ) + 4*C ≥ S + 4*(C:ℝ) := by
    gcongr
  have eq : S*e+4*(M:ℝ)^2*η=((S:ℝ)+4*C)*e := by dsimp [η]; push_cast; field_simp
  rw [eq]; calc
    _ ≤ ((F₀:ℝ)+4*C)*e := mul_le_mul_of_nonneg_right h' he0
    _ = (((F₀:ℝ)+4*C)*K)*((M:ℝ)^2/N) := by dsimp [e]; ring
    _ ≤ B*((M:ℝ)^2/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast rates.width) (by positivity)
    _ = _ := by ring

end Erdos773.OneRay
