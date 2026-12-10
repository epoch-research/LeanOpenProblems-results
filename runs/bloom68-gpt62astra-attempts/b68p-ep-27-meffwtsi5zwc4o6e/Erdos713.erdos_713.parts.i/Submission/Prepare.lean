import Submission.Prep
import Submission.Wedge
import Submission.PrepareFaults
import Submission.PrepareIsolation
import Submission.PrepareScales

/-! Preparation of a near-extremal, degree-capped gate-free host. Both wedge
estimates are applied on the retained graph: deleting edges preserves the
upper degree bound and freeness, but need not preserve external-witness tests. -/
namespace E713
open Filter Finset SimpleGraph Gate
noncomputable section

/-- For each target accuracy, choose the density tolerance before the gate;
the positive external radius may depend on the gate and the input degree cap,
but not on the order or the graph. -/
theorem prepare (β : ℝ) (hβ : 0 < β) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ k : ℕ in atTop, ∀ K : ℝ, 0 < K →
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        (graph k).Free G → (∀ x, ((nb G x).card : ℝ) ≤ K*Real.sqrt n) →
        (1-ξ)*n*Quotient.d0 k n ≤ arcs G → ∃ H : SimpleGraph (Fin n), Prepared H k τ β := by
  let a := min β 1 / 8
  let ξ := a^4 / 100
  have ha : 0 < a := div_pos (lt_min hβ zero_lt_one) (by norm_num)
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith [min_le_right β 1]
  have haβ : 8*a ≤ β := by dsimp [a]; linarith [min_le_left β 1]
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have a₂ : a^2 ≤ a := by simpa using pow_le_pow_of_le_one ha.le ha₁ (show 1 ≤ 2 by decide)
  have a₄ : a^4 ≤ a^2 := pow_le_pow_of_le_one ha.le ha₁ (by decide)
  have he₄ : 40*ξ ≤ a^4 := by dsimp [ξ]; linarith [pow_nonneg ha.le 4]
  have he₂ : 3*ξ ≤ a^2 := by dsimp [ξ]; linarith [sq_nonneg a]
  have he₁ : ξ ≤ a := by linarith
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [Prepare.eventually_gate_bounds hξ] with k hk
  obtain ⟨hk,hr,capLo,capHi,extraHi⟩ := hk
  intro K hK
  obtain ⟨σ,hσ,external⟩ := Wedge.badWedges_estimate k hk hK hξ
  let τ := min σ (1/4)
  refine ⟨τ,lt_min hσ (by norm_num),min_le_right ..,?_⟩
  filter_upwards [Wedge.tail_estimate k hk hK hξ, external, Prepare.eventually_arcs_small (K := K) hξ,
    eventually_ge_atTop 1] with n tails bad diags hn G free deg many
  let m := Quotient.d0 k n
  have rpos : 0 < (r k : ℝ) := by linarith only [hr]
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos rpos npos)
  have hm₂ : m^2 = (r k : ℝ)*n := Real.sq_sqrt (mul_nonneg rpos.le npos.le)
  have bG := Prepare.moment_budget G (cap k) hξ.le (a := 0) le_rfl hr capLo capHi hm₂
    (tails G free deg) (diags G deg)
  obtain ⟨H,hsub,capped,retained⟩ := Prepare.isolate_of_moments G ha ha₁ hm he₄
    (by linarith only [he₂,hξ] : ξ ≤ a^2/2) many (by simpa only [zero_mul,zero_add] using bG)
  have freeH : (graph k).Free H := fun h => free (h.mono_right hsub)
  have degH (x) : ((nb H x).card : ℝ) ≤ K*Real.sqrt n := by
    apply le_trans _ (deg x); apply Nat.cast_le.mpr; apply card_le_card
    exact fun _ hy => (Frame.in_nb G).mpr (hsub ((Frame.in_nb H).mp hy))
  -- Apply both uniform tests anew to H, with the original value of K.
  have lightH := tails H freeH degH
  have badH : (badWedges H τ (extra k) : ℝ) ≤ ξ*n^2 :=
    (Nat.cast_le.mpr (Prepare.badWedges_mono H (min_le_left σ (1/4)) _)).trans (bad H freeH degH)
  have diagH := diags H degH
  have bH := Prepare.moment_budget H (cap k) hξ.le ha.le hr capLo capHi hm₂ lightH diagH
  have lowH := Prepare.lowMass_le H ha he₂ hm.le retained bH
  have splitBound : (1-β)*(r k : ℝ) + extra k ≤ (1-a)*(r k : ℝ) := by
    nlinarith only [extraHi,mul_le_mul_of_nonneg_right (show ξ+a ≤ β by linarith) rpos.le]
  have faultH : ((∑ b, faults H k τ β b : ℕ) : ℝ) ≤
      (arcs H : ℝ) + Prepare.lowMass H ((1-a)*r k) + badWedges H τ (extra k) := by
    exact_mod_cast Prepare.faults_le H splitBound (τ := τ)
  have small : ξ*(n : ℝ)^2 ≤ a*(n*m^2) := by
    have er : ξ ≤ a*r k := he₁.trans (by simpa using mul_le_mul_of_nonneg_left hr ha.le)
    rw [hm₂]; nlinarith only [mul_le_mul_of_nonneg_right er (sq_nonneg (n : ℝ))]
  refine ⟨H,freeH,?_,?_,?_,?_⟩
  · intro x; exact (capped x).trans (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  · apply le_trans _ retained
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) npos.le) hm.le
  · exact lightH.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ)))
  · change _ ≤ β*n*m^2
    nlinarith only [faultH,lowH,diagH,badH,small,
      mul_le_mul_of_nonneg_right (show 5*a ≤ β by linarith) (mul_nonneg npos.le (sq_nonneg m))]

end
end E713
