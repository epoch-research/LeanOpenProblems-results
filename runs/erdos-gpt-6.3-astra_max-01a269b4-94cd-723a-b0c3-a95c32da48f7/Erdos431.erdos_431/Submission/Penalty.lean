import Submission.Sections

/-!
# Uniform control of losses in the sieve factors

For a finite sample `U` of one summand the sieve factors `p / s_p - 1` can be
less than one. We bound that loss using a sample of the *other* summand, so
that our estimate holds uniformly, regardless of the size or position of `U`.
-/

namespace Erdos431
open Finset Real Filter
noncomputable section

variable {A B : Set ℕ} {k : ℕ} {U V : Finset ℕ} {p : ℕ}

def penalty (U : Finset ℕ) (p : ℕ) := max 0 (1 - biasFactor U p)

theorem penalty_nonneg (U : Finset ℕ) (p : ℕ) : 0 ≤ penalty U p := le_max_left _ _

theorem penalty_le_one (hu : U.Nonempty) (hp : p.Prime) : penalty U p ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (biasFactor_nonneg hu hp))

theorem Decomposition.bias_pos (h : Decomposition A B k) (hB : B.Infinite)
    (hp : p.Prime) (hu : U.Nonempty) (hU : ∀ u ∈ U, u ∈ A) :
    1 / (p:ℝ) ≤ biasFactor U p := by
  obtain ⟨b,hb,hbp⟩ := hB.exists_gt (p+k)
  have ha (v : ℕ) (hv : v ∈ ({b} : Finset ℕ)) (u : ℕ) (hu : u ∈ U) : ¬ p ∣ v + u := by
    obtain rfl := mem_singleton.mp hv
    exact h.symm.avoid hb (hU u hu) hp.one_lt (by omega) (by omega)
  simpa [occ, residues] using occ_le_bias hu hp ha

private theorem penalty_sq_le (hp : p.Prime) (hu : U.Nonempty)
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) : penalty U p ^ 2 ≤ 4 * imbalance V p := by
  unfold penalty imbalance
  rcases le_total (1 - biasFactor U p) 0 with hl | hl
  · rw [max_eq_left hl, zero_pow (by decide)]; positivity
  rw [max_eq_right hl]
  have ha : (0:ℝ) < #(residues U p) := Nat.cast_pos.mpr (residues_pos hu p)
  have hq : (#(residues U p) : ℝ) + #(residues V p) ≤ p := by
    exact_mod_cast joint_residues hp h
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h1 : 1 - biasFactor U p ≤ 2 * (1 - 2 * (#(residues V p):ℝ) / p) := by
    unfold biasFactor invOcc
    field_simp
    nlinarith only [sq_nonneg ((#(residues U p) : ℝ) - #(residues V p)),
      pow_le_pow_left₀ (by positivity) hq 2]
  linarith only [pow_le_pow_left₀ hl h1 2]

private def cutoff (n : ℕ) : ℕ := 2 ^ (n^6)
private def radius (n : ℕ) : ℕ := (cutoff n * n^48)^2

private theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

private theorem cutoff_mono : Monotone cutoff := fun _ _ h ↦
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 6)

private theorem cutoff_top : Tendsto cutoff atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp
    (tendsto_pow_atTop (n := 6) (by decide))

private theorem cutoff_log (n : ℕ) : log (cutoff n) = (n:ℝ)^6 * log 2 := by
  unfold cutoff; rw [Nat.cast_pow, log_pow]; push_cast; rfl

private theorem radius_log {n : ℕ} (hn : 0 < n) :
    log (radius n) = 2 * (log (cutoff n) + 48 * log n) := by
  have := cutoff_pos n
  unfold radius
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by positivity),
    Nat.cast_pow, log_pow]
  push_cast; rfl

private theorem Decomposition.radius_large (h : Decomposition A B k) (hA : A.Infinite) :
    ∀ᶠ n : ℕ in atTop, 3 * cutoff n ≤ #(sectionLe A (radius n)) := by
  have ht : Tendsto radius atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      (cutoff_top.atTop_mul_atTop₀ (tendsto_pow_atTop (n := 48) (by decide)))
  have ht' : Tendsto (fun n : ℕ ↦ (n:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (h.section_lower hA),
    ht'.eventually (eventually_ge_atTop (12 * sizeBound * 100^7))] with n hn hs hc
  have hc' : 12 * sizeBound * 100^7 ≤ (n:ℝ)^6 := hc
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ (n:ℝ)^6 := le_self_pow₀ hn' (by decide)
  have hl : log (radius n) ≤ 100 * (n:ℝ)^6 := by
    rw [radius_log hn, cutoff_log]
    linarith only [hle,log_le_self (Nat.cast_nonneg n), mul_le_mul_of_nonneg_left
      (log_le_self (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ (n:ℝ)^6 by positivity)]
  have hsq : √(↑(radius n):ℝ) = (cutoff n:ℝ) * (n:ℝ)^48 := by
    unfold radius; rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, sqrt_sq (by positivity)]
  change log 2 / 2 * √(↑(radius n):ℝ) ≤ sizeBound * _ * log (radius n)^7 at hs
  rw [hsq] at hs
  have h2 : (1:ℝ) / 2 ≤ log 2 := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h2 ⊢; exact h2
  have hh := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) hl 7)
    (mul_nonneg sizeBound_pos.le (Nat.cast_nonneg _)))
  suffices 3 * (cutoff n:ℝ) ≤ #(sectionLe A (radius n)) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show 0 < sizeBound * (n:ℝ)^42 by have := sizeBound_pos; positivity)
  linarith only [hh, mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (cutoff n:ℝ) * (n:ℝ)^42),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (cutoff n:ℝ) * (n:ℝ)^48)]

private theorem Decomposition.penalty_bound (h : Decomposition A B k)
    (hA : A.Infinite) (hB : B.Infinite) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset ℕ, U.Nonempty → (∀ u ∈ U, u ∈ A) →
      ∑ p ∈ (cutoff n).primesLE, log p / p * penalty U p ^ 2 ≤ 900 * n := by
  filter_upwards [h.radius_large hA, h.symm.radius_large hB, eventually_gt_atTop 0,
    cutoff_top.eventually (eventually_ge_atTop k)] with n ha hb hn hk
  intro U hu hU
  let F := sectionLe A (radius n)
  let V := sectionLe B (radius n) \ range (cutoff n + 1)
  have hq := cutoff_pos n
  have hx : 0 < radius n := by unfold radius; positivity
  have hF (u : ℕ) (hu : u ∈ F) := (mem_sectionLe.mp hu).symm
  have hV (v : ℕ) (hv : v ∈ V) := (mem_sectionLe.mp (mem_sdiff.mp hv).1).symm
  have hlarge (v : ℕ) (hv : v ∈ V) : cutoff n < v :=
    le_of_not_gt (fun hh ↦ (mem_sdiff.mp hv).2 (mem_range.mpr hh))
  have hv : cutoff n ≤ #V := by
    refine le_trans ?_ (le_card_sdiff (range (cutoff n + 1)) (sectionLe B (radius n)))
    rw [card_range]; omega
  have hs := h.balance hx hq F V (by unfold F; omega) hv hF hV (by
    intro u _ v hv
    have h := hlarge v hv
    change k ≤ cutoff n at hk
    omega)
  have hd : ∑ p ∈ (cutoff n).primesLE, log p / p * penalty U p ^ 2 ≤
      4 * ∑ p ∈ (cutoff n).primesLE, log p / p * (imbalance F p + imbalance V p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpq, hp⟩ := Nat.mem_primesLE.mp hp
    have he : penalty U p ^ 2 ≤ 4 * imbalance V p := by
      refine penalty_sq_le hp hu fun u hu v hv ↦ ?_
      have hg := hlarge v hv
      change k ≤ cutoff n at hk
      exact h.avoid (hU _ hu) (hV _ hv).1 hp.one_lt (by omega) (by omega)
    rw [mul_left_comm 4]
    have hnn : 0 ≤ imbalance F p := by unfold imbalance; positivity
    exact mul_le_mul_of_nonneg_left (by linarith only [he, hnn])
      (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [radius_log hn] at hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hs,hd,hn',log_le_self (Nat.cast_nonneg n),log_le_self (by norm_num : (0:ℝ) ≤ 4)]

private theorem penalty_block {n : ℕ} (hn : 0 < n)
    (hh : ∑ p ∈ (cutoff (n+1)).primesLE, log p / p * penalty U p ^ 2 ≤ 900 * ↑(n+1:ℕ)) :
    ∑ p ∈ (cutoff (n+1)).primesLE \ (cutoff n).primesLE, penalty U p / p ≤
      8000 / (n:ℝ) - 8000 / ↑(n+1:ℕ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp2 : (1:ℝ) / 2 ≤ log 2 := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h2 ⊢; exact h2
  have hs : ∑ p ∈ (cutoff (n+1)).primesLE, log p / p ≤ 132 * (n:ℝ)^6 := by
    refine (prime_weight_upper (cutoff_pos _)).trans ?_
    rw [cutoff_log]
    push_cast
    have hhi := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 ≤ 2*n by linarith) 6
    linarith only [hhi, mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ ((n:ℝ)+1)^6), one_le_pow₀ (n:=6) hn',
      log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  let P := (cutoff (n+1)).primesLE \ (cutoff n).primesLE
  let w (p : ℕ) := log p / p * ((n:ℝ)^6 * penalty U p ^ 2 + 1)
  have hw : (n:ℝ)^9 / 2 * ∑ p ∈ P, penalty U p / p ≤
      ∑ p ∈ (cutoff (n+1)).primesLE, w p := by
    rw [mul_sum]
    apply le_trans (b := ∑ p ∈ P, w p)
    · refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesLE hp
      have hlt : cutoff n < p := lt_of_not_ge (fun h ↦ hp' (Nat.mem_primesLE.mpr ⟨h,hpr⟩))
      have hl := log_le_log (Nat.cast_pos.mpr (cutoff_pos n)) (Nat.cast_le.mpr hlt.le)
      rw [cutoff_log] at hl
      have hw : (n:ℝ)^6 / 2 ≤ log p := by
        linarith only [hl,mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ (n:ℝ)^6)]
      have hl' := log_natCast_nonneg p
      have hq : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
      unfold w
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (n:ℝ)^6 * penalty U p ^ 2 + 1),
        mul_nonneg (by positivity : 0 ≤ (n:ℝ)^6) (sq_nonneg ((n:ℝ)^3 * penalty U p - 1/2)),
        show 0 ≤ (n:ℝ)^6 by positivity]
    · refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ ↦ ?_
      have := log_natCast_nonneg p
      unfold w; positivity
  have hu : ∑ p ∈ (cutoff (n+1)).primesLE, w p ≤ 2000 * (n:ℝ)^7 := by
    have he (p : ℕ) : w p = (n:ℝ)^6 * (log p / p * penalty U p ^ 2) + log p / p := by
      unfold w; ring
    simp only [he, sum_add_distrib, ← mul_sum]
    push_cast at hh
    linarith only [hs,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)^6),
      mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (n:ℝ)^6),
      show 0 ≤ (n:ℝ)^7 by positivity]
  let F := ∑ p ∈ P, penalty U p / p
  have hF : F ≤ 4000 / (n:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)^7)
    change (n:ℝ)^9 / 2 * F ≤ _ at hw
    linarith only [hw,hu]
  refine hF.trans ?_
  push_cast
  field_simp
  linarith

/-- A fixed initial interval suffices to make the tail loss as small as desired,
uniformly in the first sample. -/
theorem Decomposition.penalty_tail (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite)
    {ε : ℝ} (he : 0 < ε) : ∃ r : ℕ, ∀ U : Finset ℕ, U.Nonempty → (∀ u ∈ U, u ∈ A) →
      ∀ q : ℕ, ∑ p ∈ q.primesLE \ r.primesLE, penalty U p / p ≤ ε := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.penalty_bound hA hB)
  obtain ⟨n,hn⟩ := exists_nat_gt (8000 / ε)
  let r := m+n+1
  have hr : 0 < r := by unfold r; omega
  refine ⟨cutoff r, ?_⟩
  intro U hu hU q
  let S (l : ℕ) := ∑ p ∈ (cutoff l).primesLE, penalty U p / p
  have hb (l : ℕ) (hl : r ≤ l) : S l - S r ≤ 8000 / (r:ℝ) - 8000 / (l:ℝ) := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have ht := penalty_block (hr.trans_le hl)
        (hm (l+1) (by unfold r at hl; omega) U hu hU)
      rw [sum_sdiff_eq_sub (Nat.primesLE_mono (cutoff_mono (Nat.le_succ l)))] at ht
      unfold S at *
      linarith only [ih,ht]
  obtain ⟨l,hq,hl⟩ := ((cutoff_top.eventually (eventually_ge_atTop q)).and
    (eventually_ge_atTop r)).exists
  have hg : q.primesLE \ (cutoff r).primesLE ⊆ (cutoff l).primesLE \ (cutoff r).primesLE :=
    sdiff_subset_sdiff (Nat.primesLE_mono hq) (Subset.refl _)
  refine (sum_le_sum_of_subset_of_nonneg hg (fun p _ _ ↦
    div_nonneg (penalty_nonneg U p) (Nat.cast_nonneg p))).trans ?_
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (cutoff_mono hl))]
  refine (hb l hl).trans ((sub_le_self _ (by positivity)).trans ?_)
  have hgr : 8000 / ε ≤ (r:ℝ) := hn.le.trans (Nat.cast_le.mpr (by unfold r; omega))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr), mul_comm]
  exact (div_le_iff₀ he).mp hgr

end
end Erdos431
