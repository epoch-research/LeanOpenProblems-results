import Submission.CapPrepare
import Submission.CapCoarseUpper
import Submission.CapEndpoint
import Submission.CapFertileInputs

/-! # Diagonal selection of prepared midpoint graphs

For each accuracy we first fix its degree window, and only then take the midpoint order
large enough for all three uniform estimates in that window. This allows the degree
windows to vary while the preparation loss tends to zero.
-/

namespace Cap713
open SimpleGraph Filter
open scoped Classical Topology

private lemma open_nonneg {n t : ℕ} (G : Stats.Graph n) : 0 ≤ Stats.openMass t G := by
  unfold Stats.openMass Stats.wedge Stats.avg2
  positivity

private lemma helpers_nonneg {n t : ℕ} (G : Stats.Graph n) (f g : Fin n → Fin n) :
    0 ≤ Stats.helperMass t G f g := by
  unfold Stats.helperMass Stats.avg2
  positivity

/-- An eventual lower bound at the midpoints produces one sequence to which all the
stability estimates apply with vanishing error. -/
theorem prepared_mid_sequence
    (hmid : ∀ c : ℝ, c < Real.sqrt t / 2 → ∀ᶠ k : ℕ in atTop,
      c ≤ (extremalNumber (Mid k) H : ℝ) / (Mid k : ℝ) ^ (3 / 2 : ℝ)) :
    ∃ (k : ℕ → ℕ) (G : (i : ℕ) → Stats.Graph (Mid (k i))),
      Tendsto (fun i ↦ Mid (k i)) atTop atTop ∧ (∀ i, H.Free (G i)) ∧
      (∀ c < Real.sqrt t, ∀ᶠ i in atTop, c ≤ Stats.edgeRatio (G i)) ∧
      (∀ ζ > 0, ∀ᶠ i in atTop, Stats.high t (G i) ≤ 16 * Stats.low (G i) + ζ) ∧
      Tendsto (fun i ↦ Stats.openMass t (G i)) atTop (𝓝 0) ∧
      ∀ u v : (i : ℕ) → Fin (Mid (k i)) → Fin (Mid (k i)),
        Tendsto (fun i ↦ Stats.helperMass t (G i) (u i) (v i)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := coarse_upper
  let ε (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have heps (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hepslim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have step (i : ℕ) : ∃ (k : ℕ) (Y : Stats.Graph (Mid k)), i ≤ k ∧ H.Free Y ∧
      Real.sqrt t - 4 * ε i ≤ Stats.edgeRatio Y ∧
      Stats.high t Y ≤ 16 * Stats.low Y + ε i ∧ Stats.openMass t Y ≤ ε i ∧
      ∀ u v, Stats.helperMass t Y u v ≤ ε i := by
    obtain ⟨a,b,ha,hb,hprep⟩ := general_preparation hC hbound (heps i)
    have hinputs := Sample.eventually_stability_inputs a b (ε i) ha hb (heps i)
    have havail := (tendsto_mid.eventually hprep).and (tendsto_mid.eventually hinputs)
    have havail := havail.and (hmid (Real.sqrt t / 2 - ε i) (sub_lt_self _ (heps i)))
    obtain ⟨k,⟨⟨hp,hi⟩,hk⟩,hik⟩ := (havail.and (eventually_ge_atTop i)).exists
    obtain ⟨Y,hYG,hret,hupper,hlower⟩ := hp (midExtremizer k) (midExtremizer_free k)
    have hf : H.Free Y := fun hc ↦ midExtremizer_free k (hc.mono_right hYG)
    refine ⟨k,Y,hik,hf,?_,hi Y hf hlower hupper⟩
    have hn : 0 < Mid k := by unfold Mid; exact Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have hpw := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < Mid k) (3 / 2 : ℝ)
    rw [midExtremizer_edge_count] at hret
    rw [le_div_iff₀ hpw] at hk
    rw [Stats.edgeRatio, le_div_iff₀ hpw]
    linarith only [hk, hret]
  choose k G hki hfree hρ hbar hop hh using step
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hki tendsto_id
  refine ⟨k,G,tendsto_mid.comp hk,hfree,?_,?_,?_,?_⟩
  · intro c hc
    have hlim : Tendsto (fun i ↦ Real.sqrt t - 4 * ε i) atTop (𝓝 (Real.sqrt t)) := by
      simpa only [mul_zero,sub_zero] using (hepslim.const_mul (4 : ℝ)).const_sub (Real.sqrt t)
    filter_upwards [hlim.eventually_const_lt hc] with i hi
    exact hi.le.trans (hρ i)
  · intro ζ hζ
    filter_upwards [hepslim.eventually_le_const hζ] with i hi
    exact (hbar i).trans (add_le_add_right hi _)
  · exact squeeze_zero (fun i ↦ open_nonneg (G i)) hop hepslim
  · intro u v
    exact squeeze_zero (fun i ↦ helpers_nonneg (G i) (u i) (v i)) (fun i ↦ hh i (u i) (v i)) hepslim

end Cap713
