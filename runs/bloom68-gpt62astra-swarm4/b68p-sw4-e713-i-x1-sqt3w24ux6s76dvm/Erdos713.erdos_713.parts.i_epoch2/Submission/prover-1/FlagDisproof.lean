import Submission.FlagEndpoint
import Submission.FlagEscape
import Submission.FlagInverse
import Submission.FlagBaseBound

/-! # The single forbidden graph has no pure-power asymptotic

At critical density its unrestricted free hosts contain almost all their mass in
full blow-ups, with a base avoiding both the square and the split quadrangle.
The order of that base is at most the comparison order.  On midpoint orders
the normalized bound is strictly below its necessary limit.
-/
noncomputable section
namespace FlagEndpoint
open Filter SimpleGraph FlagGraph713 FlagLower FamilyPhase713 FlagInverse Inv713
open scoped Classical Topology

private theorem lift_density_bound (k j M : ℕ) (D : SimpleGraph (Fin M))
    (hm : cap k * M ≤ order k j) (hj : J.Free D) (h4 : (cycleGraph 4).Free D) :
    (mass (blow D (cap k)) : ℝ) / invP (order k j) ≤
      (2 * Real.sqrt (cap k)) * Family713.r (mid j) := by
  have hMN : M ≤ mid j := Nat.le_of_mul_le_mul_left hm (cap_pos k)
  have he := FlagBaseBound.edgeFinset_le_of_family_free D hMN hj h4
  have hr : (0:ℝ) < cap k := Nat.cast_pos.mpr (cap_pos k)
  have hb : (0:ℝ) < mid j := Nat.cast_pos.mpr (by dsimp [mid, Fano713.nVerts]; positivity)
  have hrp : Real.sqrt (cap k) * (cap k:ℝ) ^ (3/2:ℝ) = (cap k:ℝ)^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]; norm_num
  rw [mass_eq, blow_edgeFinset_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [invP, order, Nat.cast_mul, Real.mul_rpow hr.le hb.le, Family713.r,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * ((cap k:ℝ)^2 * (Family713.g (mid j) : ℝ)) := by gcongr
    _ = _ := by rw [← hrp]; field_simp [(Real.rpow_pos_of_pos hb (3/2:ℝ)).ne']

theorem no_mid_of_counts (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (counts : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), (H k).Free G → FlagTrim.Counts G C) :
    ¬ ∃ G : (j : ℕ) → SimpleGraph (Fin (order k j)), (∀ j, (H k).Free (G j)) ∧
      Tendsto (fun j ↦ ((G j).edgeFinset.card:ℝ)/(order k j:ℝ)^(3/2:ℝ)) atTop (𝓝 (peak k)) := by
  rintro ⟨G, free, hlim⟩
  have hn := tendsto_orders k
  have cts := FlagEscape.hereditary_along counts (order k) G hn (.of_forall free)
  obtain ⟨q,D,hD,hd⟩ := of_counts_edges k (order k) G hn free hC cts hlim
  obtain ⟨η,hη,hg⟩ := Family713.bad_phase_gap
  have ht : Real.sqrt (cap k) ≤ 2 * Real.sqrt (cap k) * (1/2-η) := by
    apply le_of_tendsto hd
    filter_upwards [hg] with j hj
    obtain ⟨hm,_,_,hf,h4⟩ := hD j
    exact (lift_density_bound k j _ (D j) hm hf h4).trans (mul_le_mul_of_nonneg_left hj (by positivity))
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (cap_pos k))
  nlinarith [mul_pos hs hη]

theorem no_universal_power :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n G:ℝ)) (fun n ↦ c*(n:ℝ)^a) := by
  obtain ⟨k,C,hC,counts⟩ := FlagEscape.Counts
  exact disproof_of_no_mid k (no_mid_of_counts k hC counts)
end FlagEndpoint
#print axioms FlagEndpoint.no_universal_power
