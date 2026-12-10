import Submission.Proof.W31.Paths
import Submission.Proof.W31.PrimeBoxes
import Submission.Proof.W31.Barrier

/-!
# Uniform upper bound for target paths on a moving slab

The terminal window forces *every* prime on a qualifying path into one
logarithmic box. A decreasing path is determined by its set of primes, so the
reciprocal mass costs at most the Euler product on that box, including the
empty set. Both the constant and the onset are independent of the state.
-/

namespace Pass31

open Filter Finset Real

/-- The endpoint is no larger than any prime traversed on the path. -/
theorem Passes.endState_w_le_of_mem {s : State} {ps : List ℕ} (h : Passes s ps) :
    ∀ p ∈ ps, (endState s ps).w ≤ p := by
  induction ps generalizing s with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨_, ht⟩ := passes_cons.mp h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ht.endState_w_le
    · exact ih ht p hp

private theorem Passes.prod_toFinset_eq {s : State} {ps : List ℕ} (h : Passes s ps) :
    (∏ p ∈ ps.toFinset, p) = ps.prod := by
  simpa using List.prod_toFinset id h.nodup

/-- A set of passed paths supported on `P` costs at most the full squarefree
Euler product on `P`. In particular there is no permutation or length factor. -/
theorem sum_path_reciprocal_le_prod {s : State} (D : Finset (List ℕ)) (P : Finset ℕ)
    (hpass : ∀ ps ∈ D, Passes s ps) (hsupp : ∀ ps ∈ D, ps.toFinset ⊆ P) :
    (∑ ps ∈ D, (1 : ℝ) / ps.prod) ≤ ∏ p ∈ P, (1 + (1 : ℝ) / p) := by
  have hinj : Set.InjOn List.toFinset (D : Set (List ℕ)) := by
    intro ps hp qs hq he
    apply (hpass ps hp).eq_of_prod_eq (hpass qs hq)
    rw [← (hpass ps hp).prod_toFinset_eq, he, (hpass qs hq).prod_toFinset_eq]
  have hsub : D.image List.toFinset ⊆ P.powerset := by
    intro X hX
    obtain ⟨ps, hp, rfl⟩ := mem_image.mp hX
    exact mem_powerset.mpr (hsupp ps hp)
  calc
    _ = ∑ X ∈ D.image List.toFinset, ∏ p ∈ X, (1 : ℝ) / p := by
      rw [sum_image hinj]
      refine sum_congr rfl fun ps hp ↦ ?_
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, (hpass ps hp).prod_toFinset_eq]
    _ ≤ ∑ X ∈ P.powerset, ∏ p ∈ X, (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = _ := (prod_one_add P).symm

/-- Empty paths need no exception: the inclusion is just vacuous for them. -/
theorem targetPath_subset_primeBox {s : State} {ps : List ℕ} {t A : ℝ}
    (hs : s.Good) (ht : 0 < t) (hlevel : s.ell ≤ A*t) (hp : ps ∈ s.targetPaths t) :
    ps.toFinset ⊆ primeBox t 0.43 (A+1) := by
  obtain ⟨h, hT⟩ := mem_targetPaths.mp hp
  intro p hmem
  have hp' := List.mem_toFinset.mp hmem
  refine mem_primeBox.mpr ⟨h.prime p hp', ?_, ?_⟩
  · exact ((exp_lt_exp.mpr (by linarith only [ht] : 0.43*t < 0.44*t)).trans hT.exp_lt_w).trans_le
      (Nat.cast_le.mpr (h.endState_w_le_of_mem p hp'))
  · calc
      (p : ℝ) < s.w := Nat.cast_lt.mpr (h.lt_w p hp')
      _ ≤ s.E := hs.2
      _ = exp s.ell := (exp_log (Good.E_pos hs)).symm
      _ ≤ exp (A*t) := exp_le_exp.mpr hlevel
      _ < _ := exp_lt_exp.mpr (by linarith only [ht])

/-- Before the prime estimate: the exact target weight is at most the root
scale times the exponential of the harmonic mass of one open prime box. -/
theorem F_le_exp_primeBoxMass {s : State} {t A : ℝ} (hs : s.Good) (ht : 0 < t)
    (hlevel : s.ell ≤ A*t) : F t s ≤ s.E/t^2 * exp (primeBoxMass t 0.43 (A+1)) := by
  have hmass := sum_path_reciprocal_le_prod (s := s) (s.targetPaths t) (primeBox t 0.43 (A+1))
    (fun _ h ↦ (mem_targetPaths.mp h).1) (fun _ h ↦ targetPath_subset_primeBox hs ht hlevel h)
  calc
    F t s ≤ ∑ ps ∈ s.targetPaths t, s.E/t^2 * ((1 : ℝ)/ps.prod) := by
      apply sum_le_sum
      intro ps hp
      have he : 0 ≤ (endState s ps).E := by
        rw [endState_E]; exact div_nonneg (Good.E_pos hs).le (Nat.cast_nonneg _)
      calc
        _ ≤ (endState s ps).E / t^2 := div_le_div_of_nonneg_left he (pow_pos ht 2)
          (pow_le_pow_left₀ ht.le (mem_targetPaths.mp hp).2.le_ell 2)
        _ = _ := by rw [endState_E]; ring
    _ = s.E/t^2 * (∑ ps ∈ s.targetPaths t, (1 : ℝ) / ps.prod) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass.trans (Real.prod_one_add_le_exp_sum _
      (fun p : ℕ ↦ by positivity))) (div_nonneg (Good.E_pos hs).le (sq_nonneg _))

/-- Uniform moving-slab upper estimate. The state (including its endpoint and
phase) may depend on `t`; even the lower slab condition is not needed in the proof. -/
theorem eventually_F_slab_upper (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ s : State, s.Good →
      A*t/2 ≤ s.ell → s.ell ≤ A*t → F t s ≤ C*s.E/t^2 := by
  refine ⟨exp (2 * (A+1-0.43) / 0.43), exp_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_primeBoxMass_fixed
    (c := 0.43) (d := A+1) (by norm_num) (by linarith only [hA])] with t ht hmass
  intro s hs _ hhi
  calc
    _ ≤ _ := F_le_exp_primeBoxMass hs ht hhi
    _ ≤ s.E/t^2 * exp (2 * (A+1-0.43) / 0.43) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hmass.2) (div_nonneg (Good.E_pos hs).le (sq_nonneg _))
    _ = _ := by ring

/-- The root of any nonvanishing target sum is already in the indicated log-window
support range, and hence lies in a bounded parameter range below `ell ≤ A*t`. -/
theorem param_le_of_F_ne_zero {s : State} {t A : ℝ} (hs : s.Good) (hA : 0 ≤ A)
    (hlevel : s.ell ≤ A*t) (hf : F t s ≠ 0) : 0.44*t < log s.w ∧ s.param ≤ A/0.44 := by
  have hw : exp (0.44*t) < s.w := lt_of_not_ge fun h ↦ hf (F_eq_zero_of_w_le h)
  have hlog := (lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs.1))).mpr hw
  refine ⟨hlog, (div_le_iff₀ (Good.log_w_pos hs)).mpr (hlevel.trans ?_)⟩
  calc
    A*t = A/0.44 * (0.44*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog.le (by positivity)

/-- Compare to the actual unscaled upper barrier on the entire closed slab.
Only the `b` floor is used: no continuity, positive minimum, or tail assumption on `H`. -/
theorem ProfileLaw.eventually_F_slab_le_barrier {H J : Bool → ℝ → ℝ} {K0 : ℝ}
    (law : ProfileLaw H J K0) (A : ℝ) (hA : 0 < A) (hK : 4*K0 ≤ A) :
    ∃ d > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ s : State, s.Good →
      A*t/2 ≤ s.ell → s.ell ≤ A*t → F t s ≤ d * barrier H J (-t) s := by
  obtain ⟨C, hC, h⟩ := eventually_F_slab_upper A hA
  refine ⟨C*A^3*(1+A/0.44)^2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t hbound ht
  intro s hs hlo hhi
  have hK' := mul_le_mul_of_nonneg_right (by linarith only [hK, law.K_nonneg] : K0 ≤ A/2) ht.le
  have hfloor := law.upper_b hs (by linarith only [hK', hlo] : K0*t ≤ s.ell)
  have he := Good.E_pos hs
  have hl := Good.ell_pos hs
  have hu := Good.one_le_param hs
  have hb := b_pos_of_one_le hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hfloor (by positivity))
  by_cases hf : F t s = 0
  · rw [hf]; positivity
  have hp := (param_le_of_F_ne_zero hs hA.le hhi hf).2
  have hden : 1 ≤ (1+A/0.44)^2*b s.param := by
    rw [b, mul_one_div, one_le_div (sq_pos_of_pos (by linarith only [hu]))]
    exact pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hp]) 2
  have hscale : 1/t^2 ≤ A^3*t/s.ell^3 := by
    rw [div_le_div_iff₀ (pow_pos ht 2) (pow_pos hl 3)]
    linarith only [pow_le_pow_left₀ hl.le hhi 3]
  calc
    _ ≤ C*s.E/t^2 := hbound s hs hlo hhi
    _ = (C*s.E)*(1/t^2)*1 := by ring
    _ ≤ (C*s.E)*(A^3*t/s.ell^3) * ((1+A/0.44)^2*b s.param) := mul_le_mul
      (mul_le_mul_of_nonneg_left hscale (by positivity)) hden zero_le_one (by positivity)
    _ = _ := by ring

end Pass31
