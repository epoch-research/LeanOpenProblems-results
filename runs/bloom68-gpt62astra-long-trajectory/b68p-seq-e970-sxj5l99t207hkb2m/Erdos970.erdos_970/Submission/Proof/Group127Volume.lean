import Submission.Proof.Group127Cover
import Submission.Proof.Group127Counts

/-! # Sum of full integer-box volumes over numerical group keys -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Real
noncomputable section
variable (F : Family)

@[simp] theorem card_modes (H : ℕ) : (modes H).card = 2*H := by
  have hz : (0:ℤ) ∈ ClassSmooth126.band H := mem_Icc.mpr ⟨by omega,by omega⟩
  rw [modes,card_erase_of_mem hz,ClassSmooth126.band,Int.card_Icc]; omega

@[simp] theorem card_boxes : (boxes F).card = (F.Q.image base).card * (F.S.image base).card^F.r := by
  simp [boxes]

theorem pole_mass {N : ℕ} (cap : F.cap ≤ N) : recip (poles F) ≤ 1+log N := by
  have sub : poles F ⊆ Icc 1 N := by
    intro x hx; obtain ⟨_,hx⟩ := mem_inter.mp hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; exact mem_Icc.mpr ⟨h₁,h₂.trans cap⟩
  apply (recip_mono sub).trans; simpa [recip,harmonic_eq_sum_Icc] using harmonic_le_one_add_log N

theorem volume_sum {N : ℕ} (cap : F.cap ≤ N) (hL : 1≤log N) (H : ℕ) :
    ∑ g ∈ groups F H, (g.1.vol:ℝ) ≤ (boxes F).card * (F.cap:ℝ) * (2*H) *
      (F.X*F.W*(1+log N)) * recip (poles F) := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg (groups_sub F H) (fun g _ _ => Nat.cast_nonneg g.1.vol)).trans
  let Z := F.X*F.W*(1+log N)
  have one (B : Box F.r) (hb : B ∈ boxes F) (t) (ht : t ∈ poles F) : ∑ _ ∈ pairs F B t, (B.vol:ℝ) ≤ Z*(t:ℝ)⁻¹ := by
    rw [pairs,sum_const,nsmul_eq_mul,card_sigma,Nat.cast_sum]
    exact prefix_price hL ((min_le_left ..).trans cap) (mem_Ioc.mp (mem_inter.mp ht).2).1 (length_price F hb ht)
  rw [cover,sum_sigma]
  calc _ ≤ ∑ _B ∈ boxes F, ∑ _ ∈ (Ioc 0 F.cap ×ˢ modes H), ∑ t ∈ poles F, Z*(t:ℝ)⁻¹ := by
             apply sum_le_sum; intro B hB; rw [sum_product]; apply sum_le_sum; intro _ _; rw [sum_sigma]
             exact sum_le_sum fun t ht => one B hB t ht
       _ = _ := by simp [Z,recip,← mul_sum,nsmul_eq_mul]; ring

/-- Box count logarithmic in *log N*, not in N; masks may be arbitrary
subsets of either bank. The statement only needs upper size envelopes. -/
theorem boxes_price {L E : ℝ} (hL : 1≤L) (hE : 0≤E) (qu : ∀ q ∈ F.Q, (q:ℝ) ≤ L^E)
    (su : ∀ s ∈ F.S, (s:ℝ) ≤ L^E) : ((boxes F).card:ℝ) ≤ ((1+E/log 2)*(1+log L))^(F.r+1) := by
  have c := count_bases F.Q hL hE (fun q h => (F.banks.targetPrime q (F.banks.targets h)).pos) qu
  have d := count_bases F.S hL hE (fun s h => (F.banks.slotPrime s h).pos) su
  let A := (1+E/log 2)*(1+log L)
  have hd : 1+E*log L/log 2 ≤ A := by
    dsimp [A]
    have hln := log_nonneg hL
    have he : 0 ≤ E/log 2 := by positivity
    calc _ = 1+(E/log 2)*log L := by ring
         _ ≤ _ := by linarith only [hln,he]

  rw [card_boxes,Nat.cast_mul,Nat.cast_pow,pow_succ']
  exact mul_le_mul (c.trans hd) (pow_le_pow_left₀ (Nat.cast_nonneg _) (d.trans hd) _) (by positivity) ((Nat.cast_nonneg _).trans (c.trans hd))

end
end Erdos970.Research.Group127
