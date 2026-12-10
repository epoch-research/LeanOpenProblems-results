import Submission.NearEntropy3
import Submission.RollBounds20
import Submission.RollBudget30

/-! # Per-slice profile cardinality attached to the rolling width and schedule -/

open Filter Finset
namespace Erdos66.Roll.NearEntropy3
open Schedule20
variable {M : Model}

/-- `micro` may be the full upper bound including carry bits, or any smaller type's cardinality. -/
theorem card_profile_of_rates (H : Rates M) {d : ℕ → ℕ} (hd : width M =ᶠ[atTop] d) :
    ∀ᶠ v : ℕ in atTop, ∀ t s nMax size micro : ℕ, v-1 ≤ min t s → max t s ≤ v → nMax ≤ M.N (v+1) →
      Real.log micro ≤ ell M v / Budget30.depthPenalty (d v) →
      size ≤ M.L (max t s) * (nMax / M.U (min t s)+1) * micro →
      (size:ℝ) ≤ Real.exp (16 * Real.log (M.L v)) := by
  have he : ∀ᶠ v in atTop, Real.log (M.N v) / (256*((width M v:ℝ)+2)^2) ≤ Real.log (M.L v) := by
    obtain ⟨i,hi⟩ := eventually_atTop.mp (remote_gap_lower H)
    filter_upwards [eventually_ge_atTop (i+1)] with v hv
    have h := (hi (v-1) (by omega) v (Nat.sub_le _ _) (by omega)).2
    simpa only [ell,show v-1+1 = v by omega] using h
  have hc := eventually_profile_card M H.mono H.seed_big (ell_succ_small_logL H) _ he
  filter_upwards [hc,hd] with v h heq t s nMax size micro ht hs hn hh hcard
  apply h t s nMax size micro ht hs hn _ hcard
  simpa only [Budget30.depthPenalty,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,ell,heq] using hh

/-- This is the exact product upper bound for a whole-wall root/carry packet with two hues. -/
def packetCard (M : Model) (D : Finset ℕ) (q : ℕ) : ℕ :=
  ∏ c ∈ D, M.b c^2 * (4*M.palette c^2+1)^(8*q)

lemma packetCard_le (D : Finset ℕ) (q : ℕ) : packetCard M D q ≤ ∏ c ∈ D, Budget30.profileFactor M c q := by
  apply prod_le_prod'
  intro c _
  unfold Budget30.profileFactor
  rw [show 1+4*M.palette c^2 = 4*M.palette c^2+1 by omega]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The common numeric interface of the concrete compressed edge estimates and stage budgets. -/
theorem card_packet_of_rates (H : Rates M) {d : ℕ → ℕ} (hd : width M =ᶠ[atTop] d) :
    ∀ᶠ v : ℕ in atTop, ∀ t s nMax size q : ℕ, ∀ D : Finset ℕ,
      v-1 ≤ min t s → max t s ≤ v → nMax ≤ M.N (v+1) →
      Real.log (∏ c ∈ D, Budget30.profileFactor M c q : ℕ) ≤ ell M v / Budget30.depthPenalty (d v) →
      size ≤ M.L (max t s) * (nMax / M.U (min t s)+1) * packetCard M D q →
      (size:ℝ) ≤ Real.exp (16 * Real.log (M.L v)) := by
  filter_upwards [card_profile_of_rates H hd] with v h t s nMax size q D ht hs hn hm hc
  exact h t s nMax size _ ht hs hn hm (hc.trans (Nat.mul_le_mul_left _ (packetCard_le D q)))

/-- An equivalent pointwise input contract using only the actual micro-palette caps and
size parameters provided in the nested stage budget. -/
theorem card_packet_of_stage (H : Rates M) {d : ℕ → ℕ} (hd : width M =ᶠ[atTop] d) :
    ∀ᶠ v : ℕ in atTop, ∀ t s nMax size q j a : ℕ, ∀ D : Finset ℕ,
      v-1 ≤ min t s → max t s ≤ v → nMax ≤ M.N (v+1) →
      Budget30.stageGood a (d v) j (ell M v) → D ⊆ range v → D.card ≤ d v+2 → q ≤ Budget30.Kmax j →
      (∀ c ∈ D, M.palette c ^ Budget30.Hmin j ≤ M.p c ^ a) → (∀ c ∈ D, M.b c ≤ Budget30.Bmax j) →
      size ≤ M.L (max t s) * (nMax / M.U (min t s)+1) * packetCard M D q →
      (size:ℝ) ≤ Real.exp (16 * Real.log (M.L v)) := by
  filter_upwards [card_packet_of_rates H hd] with v h t s nMax size q j a D ht hs hn hg hD hC hk hp hb hc
  apply h t s nMax size q D ht hs hn _ hc
  exact Budget30.stage_profile_log M hg hD hC hk
    (Real.log_le_log (Nat.cast_pos.mpr (M.U_pos _)) (by exact_mod_cast M.U_le_N v)) hp hb

end Erdos66.Roll.NearEntropy3
