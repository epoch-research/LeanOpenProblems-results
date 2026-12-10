import Submission.Proof.W14.Center
import Submission.Proof.W31.Compact

/-! # Compact passed-tree estimates at the physical square root

The slab and its weights are those of `W14.Center`, with strict prime cutoffs and real residual
energies. The support and mass constants below are chosen before the exponent `B`.
-/
namespace Pass31.Macro14
noncomputable section
open Filter Finset Real

/-- The slab estimate in the fitted-catalog-to-center implication is unconditional. -/
theorem near_center {a ν : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) (hν : 0 < ν) :
    ∃ ε > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (r : ℕ → ℤ),
      (∀ p ∈ band X a (1/2), (p:ℤ) ∣ A+r p) → Fits X A B ε k → HasCenter X a ν r :=
  near_center_of_fit ha ha' hν (compact_F_lower (5/a) ((le_div_iff₀ ha).2 (by linarith)))

/-- The ceiling in the physical root only **decreases** the shape parameter from two. -/
theorem root_param_le_two {X : ℕ} (hX : 2 ≤ X) : (root X).param ≤ 2 := by
  have hpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := log_le_log (sqrt_pos.2 hpos) (Nat.le_ceil (√(X:ℝ)))
  rw [log_sqrt hpos.le] at h
  rw [State.param, div_le_iff₀ (Good.log_w_pos (root_good_nat hX))]
  change log (X:ℝ) ≤ 2*log (⌈√(X:ℝ)⌉₊ : ℝ)
  linarith

/-- The onset for `t = B log log X` may depend on the positive, fixed `B`. -/
theorem eventually_one_le_slab_time (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ B * log (Sec8.Room.L X) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_micro hB zero_lt_one 1)]
    with X h using h.1

/-- Upper mass of the entire slab of distinct integer products, with an absolute constant. -/
theorem slab_mass_bound : ∃ K₃ > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    (∑ d ∈ slab X B, W (root X) d) ≤ K₃ * (X:ℝ) / (Sec8.Room.L X)^2 := by
  obtain ⟨η,hη,_,_,K,hK,T,h⟩ := compact_F 2 (by norm_num)
  refine ⟨K,hK,?_⟩
  intro B hB
  have htime := tendsto_natCast_atTop_atTop.eventually
    (eventually_micro hB (mul_pos (by norm_num : (0:ℝ)<4) hη) T)
  filter_upwards [eventually_ge_atTop (2:ℕ), htime] with X hX ht
  rw [slab, sum_W_D, mul_div_assoc]
  apply (h _ ht.1 (root X) (root_good_nat hX) (root_param_le_two hX) ?_).2
  change B * log (log (X:ℝ)) ≤ η * log (X:ℝ)
  linarith only [ht.2]

/-- At the actual endpoint of the unique decreasing prime list for `d`, the scale is exactly `W`.
In particular there is no rounding of the residual energy. -/
theorem end_scale_eq_W (s : State) {d : ℕ} (hd : d ≠ 0) :
    (endState s d.primeFactorsList.reverse).E / (endState s d.primeFactorsList.reverse).ell^2 =
      W s d := by simp only [State.ell, endState_E, List.prod_reverse, Nat.prod_primeFactorsList hd, W]

/-- The *same* global support constant controls the strict physical root and every actual
slab endpoint. The cutoff in each terminal path tree is `endState.w`, not a relaxed real bound. -/
theorem root_and_slab_support_bound : ∃ K₂ > (0:ℝ),
    (∀ᶠ X : ℕ in atTop, ((root X).paths.card : ℝ) ≤ K₂ * (X:ℝ) / (Sec8.Room.L X)^2) ∧
    ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ d ∈ slab X B,
      ((endState (root X) d.primeFactorsList.reverse).paths.card : ℝ) ≤ K₂ * W (root X) d := by
  obtain ⟨K,hK,Y,hY,h⟩ := ordinary_path_support_bound
  refine ⟨K,hK,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (2:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop Y] with X hX hXY
    exact h _ (root_good_nat hX) hXY
  · intro B hB
    have htime := tendsto_natCast_atTop_atTop.eventually (eventually_micro hB zero_lt_one (log Y))
    filter_upwards [eventually_ge_atTop (2:ℕ), htime] with X hX ht d hd
    obtain ⟨hd0,hps⟩ := D_spec.mp hd
    obtain ⟨hp,htarget⟩ := mem_targetPaths.mp hps
    let e := endState (root X) d.primeFactorsList.reverse
    have hg : e.Good := hp.endState_good (root_good_nat hX)
    have he : 0 < e.E := (Nat.cast_pos.mpr (show 0 < e.w by have := hg.1; omega)).trans_le hg.2
    have hlevel : Y ≤ e.E := calc
      Y = exp (log Y) := (exp_log (zero_lt_one.trans_le hY)).symm
      _ ≤ exp e.ell := exp_le_exp.mpr (ht.1.trans htarget.le_ell)
      _ = e.E := exp_log he
    simpa only [mul_div_assoc, end_scale_eq_W _ hd0, e] using h e hg hlevel

/-- Projected bound for the global strict square-root path tree. -/
theorem root_support_bound : ∃ K > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    ((root X).paths.card : ℝ) ≤ K * (X:ℝ) / (Sec8.Room.L X)^2 := by
  obtain ⟨K,hK,hr,_⟩ := root_and_slab_support_bound
  exact ⟨K,hK,hr⟩

/-- Projected support bound in the pointwise form used by Markov row selection. -/
theorem slab_support_bound : ∃ K₂ > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ d ∈ slab X B, ((endState (root X) d.primeFactorsList.reverse).paths.card : ℝ) ≤
      K₂ * W (root X) d := by
  obtain ⟨K,hK,_,he⟩ := root_and_slab_support_bound
  exact ⟨K,hK,he⟩

/-- All absolute constants precede `B`; all endpoint bounds hold simultaneously on its slab. -/
theorem markov_scales : ∃ K₂ > (0:ℝ), ∃ K₃ > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    1 ≤ B * log (Sec8.Room.L X) ∧
    ((root X).paths.card : ℝ) ≤ K₂ * (X:ℝ) / (Sec8.Room.L X)^2 ∧
    (∑ d ∈ slab X B, W (root X) d) ≤ K₃ * (X:ℝ) / (Sec8.Room.L X)^2 ∧
    ∀ d ∈ slab X B, ((endState (root X) d.primeFactorsList.reverse).paths.card : ℝ) ≤
      K₂ * W (root X) d := by
  obtain ⟨K₂,h₂,hr,he⟩ := root_and_slab_support_bound
  obtain ⟨K₃,h₃,hm⟩ := slab_mass_bound
  refine ⟨K₂,h₂,K₃,h₃,?_⟩
  intro B hB
  filter_upwards [eventually_one_le_slab_time B hB, hr, hm B hB, he B hB] with X ht hr hm he
  exact ⟨ht,hr,hm,he⟩

end
end Pass31.Macro14
