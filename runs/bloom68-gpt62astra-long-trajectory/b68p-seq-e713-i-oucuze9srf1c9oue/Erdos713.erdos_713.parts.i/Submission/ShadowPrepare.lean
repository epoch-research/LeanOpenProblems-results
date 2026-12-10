import Submission.ShadowPrepareExponent
import Submission.ShadowLiftAPI
import Submission.ShadowSupportScale

/-! # Spanning near-Moore witnesses under a power equivalent

The desired tolerance fixes the degree-stability gap and hence the tolerance
for both the preliminary truncation and support cleaning. Only *then* is the
preliminary degree multiplier `D` chosen. The nonsimple-walk error at this
fixed `D` is absorbed by increasing the order, not by changing the tolerance.
-/

namespace Shadow713
open SimpleGraph Filter Finset
noncomputable section
namespace Prepare
open Support
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem sub_square {H G : SimpleGraph V} (hle : H ≤ G) (h : SquareFree G) : SquareFree H :=
  fun _ _ hab _ _ ax bx ay by' ↦ h hab (hle ax) (hle bx) (hle ay) (hle by')

private theorem sub_hex {H G : SimpleGraph V} (hle : H ≤ G) : (hexPairs H).card ≤ (hexPairs G).card := by
  classical
  apply card_le_card
  rintro ⟨x,y⟩ he
  obtain ⟨p,z,q,i,⟨ap,pz,zq,qb,distinct⟩,xi,yi,fresh⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,p,z,q,i,⟨hle ap,hle pz,hle zq,hle qb,distinct⟩,hle xi,hle yi,fresh⟩

/-- With small first excess, few darts can have an over-cap source in a
near-peak graph. The coefficient on the right does not contain `D`. -/
private theorem heavy_stability (G : SimpleGraph V) {k η D ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hD : 0 < D) (hc : (Fintype.card V : ℝ) = k^3) (hd : ∀ v, (deg G v : ℝ) ≤ D*k)
    (hlarge : 3*D^2 ≤ η*k) (hE : (excess3 G : ℝ) ≤ η*(Fintype.card V : ℝ)^2)
    (hm : (1-2*η)*k^4 ≤ mass G) :
    gap ε * (∑ i ∈ heavy G ((1+ε)*k), (deg G i : ℝ)) ≤ 8*η*k^4 := by
  have h₁ := walk_le_paths G (mul_pos hD hk).le hd
  have h₂ := paths_le_excess G
  have h₃ := walk_energy G hk hε
  rw [hc] at h₁ h₂ h₃ hE
  have hw : walkMass G ≤ (1+2*η)*k^6 := by
    linarith only [h₁,h₂,hE,mul_le_mul_of_nonneg_right hlarge (pow_nonneg hk.le 5)]
  have hw' : walkMass G/k^2 ≤ (1+2*η)*k^4 := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (hw.trans_eq (by ring))
  linarith only [hm,h₃,hw']

end Prepare
open Prepare Support

/-- Under a putative positive power equivalent for `ex(n,J)`, for every fixed
positive tolerance there are prepared graphs at **all sufficiently large
orders**, on the original `Fin n`. No restriction on `α` is needed. -/
theorem prepared_of_law (hSupport : SupportBound) {α c : ℝ} (hc : 0 < c)
    (hlaw : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
      (fun n : ℕ ↦ c * (n:ℝ)^α)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), Prepared G ((n:ℝ)^(1/3:ℝ)) ε := by
  obtain ⟨rfl,hc'⟩ := law_pins hc hlaw
  let η := min (ε/4) (ε*gap ε/32)
  have hg := gap_pos hε
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η ≤ ε/4 := min_le_left ..
  have hη₂ : η ≤ ε*gap ε/32 := min_le_right ..
  obtain ⟨D,hD,hw⟩ := capped_witnesses hlaw (1-η) (by linarith)
  obtain ⟨n₀,hs⟩ := hSupport D η hD hη
  obtain ⟨n₁,hl⟩ := scale_large (3*D^2/η)
  filter_upwards [hw,eventually_ge_atTop n₀,eventually_ge_atTop n₁,eventually_gt_atTop (0:ℕ)] with n hw hn₀ hn₁ hn
  obtain ⟨G,hG,hcap,hm⟩ := hw
  let k := scale n
  have hk : 0 < k := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hk₃ : k^3 = n := scale_cube n
  have hk₄ : k^4 = (n:ℝ)^(4/3:ℝ) := by
    change ((n:ℝ)^(1/3:ℝ))^4 = _; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have hd : ∀ v, (deg G v : ℝ) ≤ D*k := by
    simpa only [k,scale,show (4/3-1:ℝ) = 1/3 by norm_num] using hcap
  obtain ⟨H,hHG,hsq,hhex,hE,hloss⟩ := hs n hn₀ (Fin n) G (by simp) hG hd
  have hmH : (1-2*η)*k^4 ≤ mass H := by
    rw [← hk₄] at hm; change mass G ≤ mass H + η*k^4 at hloss; linarith only [hm,hloss]
  have hheavy := heavy_stability H hk hε hD (by rw [Fintype.card_fin,hk₃])
    (fun v ↦ (Nat.cast_le.mpr (deg_sub hHG v)).trans (hd v)) (by linarith only [(div_le_iff₀ hη).mp (hl n hn₁)])
    (by simpa only [Fintype.card_fin] using hE) hmH
  let L := (1+ε)*k
  have htail : (∑ i ∈ heavy H L, (deg H i : ℝ)) ≤ (ε/4)*k^4 := by
    apply le_of_mul_le_mul_left (a := gap ε) _ hg
    linarith only [hheavy,mul_le_mul_of_nonneg_right hη₂ (pow_nonneg hk.le 4)]
  refine ⟨clip H L,free_sub (free_sub hG hHG) (clip_le ..),sub_square (clip_le ..) hsq,
    (Nat.cast_le.mpr (sub_hex (clip_le H L))).trans ?_,clip_cap _ (by dsimp [L]; positivity),?_⟩
  · exact hhex.trans (mul_le_mul_of_nonneg_right (by linarith only [hη₁,hε] : η ≤ ε) (pow_nonneg hk.le 5))
  · change (1-ε)*k^4 ≤ mass (clip H L)
    linarith only [hmH,clip_cost H L,htail,mul_le_mul_of_nonneg_right hη₁ (pow_nonneg hk.le 4)]

end
end Shadow713
