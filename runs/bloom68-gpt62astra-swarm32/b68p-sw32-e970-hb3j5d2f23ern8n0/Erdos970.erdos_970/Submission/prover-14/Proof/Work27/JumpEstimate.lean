import Submission.Proof.Work27.PathTransport

/-! Quantitative stability of the signed Rosser main under a change of
level by one unit. All estimates are uniform in the prime cutoff and phase. -/

namespace Pass31.LevelTransport
open Finset Real Filter

/-- An upper bound for the harmonic mass of any set of positive multiples of one divisor. -/
theorem harmonic_multiples_le {S : Finset ℕ} {m a : ℕ} (ha : 0 < a)
    (hs : ∀ d ∈ S, 0 < d ∧ d ≤ m ∧ a ∣ d) :
    (∑ d ∈ S, 1/(d:ℝ)) ≤ (1+log m) / a := by
  have hsub : S ⊆ (Icc 1 m).image (a * ·) := by
    intro d hd
    obtain ⟨h₁,h₂,h₃⟩ := hs d hd
    exact mem_image.mpr ⟨d/a, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ h₃) ha,
      (Nat.div_le_self ..).trans h₂⟩, Nat.mul_div_cancel' h₃⟩
  calc ∑ d ∈ S, 1/(d:ℝ) ≤ ∑ d ∈ (Icc 1 m).image (a * ·), 1/(d:ℝ) :=
         sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
       _ = (∑ k ∈ Icc 1 m, 1/(k:ℝ)) / a := by
         rw [sum_image (by intro i hi j hj h; exact Nat.mul_left_cancel ha h)]
         rw [sum_div]
         simp only [Nat.cast_mul, div_div, mul_comm]
       _ = (harmonic m : ℝ) / a := by
         simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
       _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log m) (Nat.cast_nonneg _)

/-- A product of distinct factors each at least two divides `m`. -/
theorem primeFactors_card_log_le {m : ℕ} (hm : 0 < m) :
    (m.primeFactors.card : ℝ) ≤ log m / log 2 := by
  have hn : 2^m.primeFactors.card ≤ m := calc
    _ = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)
  have hr : (2:ℝ)^m.primeFactors.card ≤ m := by exact_mod_cast hn
  have hlog := log_le_log (by positivity) hr
  exact (le_div_iff₀ (log_pos (by norm_num))).mpr (by simpa only [log_pow] using hlog)

/-- A weighted union bound; no pairwise disjointness of the covering rows. -/
private theorem cover_sum_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (R : β → α → Prop) [∀ i, DecidablePred (R i)]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hc : ∀ a ∈ S, ∃ b ∈ T, R b a) :
    ∑ a ∈ S, f a ≤ ∑ b ∈ T, ∑ a ∈ S with R b a, f a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨b,hb,hr⟩ := hc _ ha
  have h := single_le_sum (s := T) (f := fun b => if R b a then f a else 0)
    (by intro i _; split <;> simp [hf]) hb
  simpa [hr] using h

/-- Explicit bound on the true reciprocal mass born at a single integer boundary. -/
theorem jumpMass_le {m : ℕ} (hm : 0 < m) (w : ℕ) (σ : Bool) :
    jumpMass m w σ ≤ 2 * (log m / log 2) * ((1+log m)/(m:ℝ)^(1/3:ℝ)) := by
  classical
  let S := jumpChanges m w σ
  let T := m.primeFactors ×ˢ ({2,3} : Finset ℕ)
  let a (i : ℕ × ℕ) := m / i.1^(i.2-1)
  let R (i : ℕ × ℕ) (d : ℕ) := a i ∣ d ∧ m ≤ (a i)^3
  have hc (d) (hd : d ∈ S) : ∃ i ∈ T, R i d := by
    obtain ⟨_,_,p,hp,b,hb,hdiv,hle⟩ := jumpChanges_cover hm hd
    exact ⟨(p,b),mem_product.mpr ⟨hp,hb⟩,hdiv,hle⟩
  let B := (1+log m)/(m:ℝ)^(1/3:ℝ)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hB : 0 ≤ B := div_nonneg (by linarith [log_nonneg hm1]) (by positivity)
  have hr (i : ℕ × ℕ) : (∑ d ∈ S with R i d, 1/(d:ℝ)) ≤ B := by
    by_cases hi : m ≤ (a i)^3
    · have ha : 0 < a i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi; omega
      have hh := harmonic_multiples_le (S := S.filter (R i)) (m := m) ha (by
        intro d hd
        obtain ⟨hmem,hfit⟩ := mem_filter.mp hd
        have h := jumpChanges_cover hm hmem
        exact ⟨h.1,h.2.1,hfit.1⟩)
      refine hh.trans (div_le_div_of_nonneg_left (by linarith [log_nonneg hm1]) (by positivity) ?_)
      rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
      exact_mod_cast hi
    · have he : S.filter (R i) = ∅ := filter_eq_empty_iff.mpr fun _ _ hr => hi hr.2
      simpa [he] using hB
  calc jumpMass m w σ ≤ ∑ i ∈ T, ∑ d ∈ S with R i d, 1/(d:ℝ) :=
           cover_sum_le S T R (fun d => 1/(d:ℝ)) (by intros; positivity) hc
       _ ≤ ∑ _i ∈ T, B := sum_le_sum fun i _ => hr i
       _ = (2*m.primeFactors.card:ℝ)*B := by
         simp [T, card_product, mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [primeFactors_card_log_le hm]) hB

/-- The unsigned ordinary main itself has only logarithmic size. -/
theorem abs_normalizedMain_le {c : ℕ → ℝ} {s : State} (hE : 1 ≤ s.E)
    (hc : ∀ d, |c d| ≤ 1/(d:ℝ)) : |normalizedMain c s| ≤ 1+log s.E := by
  have hs (d) (hd : d ∈ s.pathProducts) : 0<d ∧ d ≤ ⌊s.E⌋₊ ∧ 1 ∣ d := by
    obtain ⟨ps,hp,rfl⟩ := mem_image.mp hd
    have hps := mem_paths.mp hp
    exact ⟨hps.prod_pos,Nat.le_floor (hps.prod_le hE), one_dvd _⟩
  have hb := harmonic_multiples_le (a := 1) (by decide) hs
  rw [Nat.cast_one, div_one] at hb
  have hp : (0:ℝ) < (⌊s.E⌋₊ : ℕ) := by exact_mod_cast Nat.floor_pos.mpr hE
  exact ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => hc d)).trans
    (hb.trans (by linarith [log_le_log hp (Nat.floor_le (zero_le_one.trans hE))]))

/-- Shape of the bound with constants and logarithms expressed entirely at the
*real* length D, not the unknown integer floor or physical length. -/
theorem jumpMass_floor_add_one_le {D : ℝ} (hD : exp 1 ≤ D) (w : ℕ) (σ : Bool) :
    jumpMass (⌊D⌋₊+1) w σ ≤ (12/log 2) * (log D)^2 / D^(1/3:ℝ) := by
  let m := ⌊D⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  have hD' : 1 ≤ D := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD'
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hh₀ : D ≤ (m:ℝ) := by simpa [m] using (Nat.lt_floor_add_one D).le
  have hh₁ : (m:ℝ) ≤ 2*D := by dsimp only [m]; push_cast; linarith [Nat.floor_le hDpos.le]
  have hMpos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hlog : log m ≤ 2*log D := by
    have hl := Real.log_le_log hMpos hh₁
    rw [Real.log_mul (by norm_num) hDpos.ne'] at hl
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (h₂.trans hD)]
  have hlog1 : 1 ≤ log D := by simpa only [log_exp] using (log_le_log (exp_pos 1) hD)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hmp : D^(1/3:ℝ) ≤ (m:ℝ)^(1/3:ℝ) := rpow_le_rpow hDpos.le hh₀ (by norm_num)
  have hnn : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast hm)
  have hA : log m / log 2 ≤ 2*log D / log 2 := by gcongr
  have hB : (1+log m) / (m:ℝ)^(1/3:ℝ) ≤ 3*log D / D^(1/3:ℝ) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity) hmp
  calc jumpMass m w σ ≤ _ := jumpMass_le hm w σ
       _ ≤ 2*(2*log D / log 2) * (3*log D/D^(1/3:ℝ)) := by gcongr
       _ = _ := by ring

/-- For every requested precision and every fixed log power n, at one uniform
onset the normalized change for *all* cutoffs, phases and physical cofactor
lengths is at most η/(log D)^n. -/
theorem eventually_row_relevel (n : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ D : ℝ in atTop,
    ∀ (M w : ℕ) (σ : Bool) (c : ℕ → ℝ), |(M:ℝ)-D|<1 → (∀ d, |c d| ≤ 1/(d:ℝ)) →
    |normalizedMain c ⟨(M:ℝ),w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤ η/(log D)^n := by
  have hC : 0 < 12/log 2 := div_pos (by norm_num) (log_pos (by norm_num))
  have ho := (isLittleO_log_rpow_rpow_atTop ((n+2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/3)).def (div_pos hη hC)
  filter_upwards [eventually_ge_atTop (exp 1),ho] with D hD hsmall
  have hp : 1 < D := (one_lt_exp_iff.mpr (by norm_num)).trans_le hD
  have hlog := log_pos hp
  have hDpos := zero_lt_one.trans hp
  have hrpos : 0 < D^(1/3:ℝ) := rpow_pos_of_pos hDpos _
  change ‖(log D)^((n+2:ℕ):ℝ)‖ ≤ η/(12/log 2) * ‖D^(1/3:ℝ)‖ at hsmall
  rw [rpow_natCast,Real.norm_of_nonneg (pow_nonneg hlog.le _), Real.norm_of_nonneg hrpos.le] at hsmall
  have hsmall' : (12/log 2) * (log D)^(n+2) ≤ η*D^(1/3:ℝ) := by
    calc _ ≤ (12/log 2) * (η/(12/log 2) * D^(1/3:ℝ)) := by gcongr
         _ = _ := by field_simp
  intro M w σ c hclose hc
  refine (abs_main_sub_le_of_row_close hDpos.le hclose hc).trans ((jumpMass_floor_add_one_le hD w σ).trans ?_)
  apply (div_le_div_iff₀ hrpos (pow_pos hlog n)).mpr
  convert! hsmall' using 1; ring

/-- The same transfer for the unnormalized main, allowing the row multiplier
to change from its real length to its true integer count. -/
theorem eventually_scaled_row_relevel (n : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ D : ℝ in atTop,
    ∀ (M w : ℕ) (σ : Bool) (c : ℕ → ℝ), |(M:ℝ)-D|<1 → (∀ d, |c d| ≤ 1/(d:ℝ)) →
    |(M:ℝ)*normalizedMain c ⟨(M:ℝ),w,σ⟩ - D*normalizedMain c ⟨D,w,σ⟩| ≤ η*D/(log D)^n := by
  have haux := (isLittleO_log_rpow_rpow_atTop ((n+1:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < η/4 by positivity)
  filter_upwards [eventually_ge_atTop (exp 1),eventually_row_relevel n (show 0<η/4 by positivity),haux]
    with D hD hmain hh
  have hD1 : 1 ≤ D := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hlog : 1 ≤ log D := by simpa only [log_exp] using (log_le_log (exp_pos 1) hD)
  have hl : 0 < (log D)^n := pow_pos (by linarith) n
  change ‖(log D)^((n+1:ℕ):ℝ)‖ ≤ η/4 * ‖D^(1:ℝ)‖ at hh
  rw [rpow_natCast,rpow_one,Real.norm_of_nonneg (pow_nonneg (by linarith) _),Real.norm_of_nonneg hDpos.le,
     pow_succ] at hh
  intro M w σ c hclose hc
  let a := normalizedMain c ⟨(M:ℝ),w,σ⟩
  let b := normalizedMain c ⟨D,w,σ⟩
  have hM : (M:ℝ) ≤ 2*D := by linarith [(abs_lt.mp hclose).2]
  have hd : |a-b| ≤ (η/4)/(log D)^n := hmain _ _ _ _ hclose hc
  have hb : |b| ≤ 1+log D := abs_normalizedMain_le (s := ⟨D,w,σ⟩) hD1 hc
  calc |(M:ℝ)*a - D*b| = |(M:ℝ)*(a-b)+(M-D)*b| := by congr 1; ring
       _ ≤ _ := abs_add_le ..
       _ = (M:ℝ) * |a-b| + |(M:ℝ)-D| * |b| := by rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg M)]
       _ ≤ (2*D)*((η/4)/(log D)^n) + 1*(1+log D) := by gcongr
       _ ≤ _ := by
         apply (le_div_iff₀ hl).mpr
         have hpp := mul_le_mul_of_nonneg_left hlog hl.le
         have ht : 2*D*(η/4/log D^n)*(log D)^n = η*D/2 := by
           field_simp; ring
         rw [add_mul,ht]
         nlinarith

/-- Complete micro-decoder transport: the precision constant precedes the
(level-independent) metadata. `H` is typically `log(log X)`; it need not be a
function of `D`. This changes *both* occurrences of the real length in the
independent main and transfers the original excess to the new row scale. -/
theorem eventually_excess_at_length : ∀ᶠ D : ℝ in atTop,
    ∀ (M w : ℕ) (σ : Bool) (c : ℕ → ℝ) (S A H : ℝ),
    |(M:ℝ)-D|<1 → (∀ d, |c d| ≤ 1/(d:ℝ)) → 0≤A → 1≤H →
    S ≤ D*normalizedMain c ⟨D,w,σ⟩ + A*H*(D/(log D)^2) →
    S ≤ M*normalizedMain c ⟨(M:ℝ),w,σ⟩ + 8*(A+1)*H*(M/(log M)^2) := by
  filter_upwards [eventually_ge_atTop 3,eventually_scaled_row_relevel 2 (by norm_num : (0:ℝ)<1)] with D hD herr
  intro M w σ c S A H hM hc hA hH hs
  have h₁ := abs_lt.mp hM
  have h₂ : (1:ℝ)<M := by linarith
  have hpD : 1<D := by linarith
  have hld := log_pos hpD
  have hlm := log_pos h₂
  have hM' : (M:ℝ) ≤ 2*D := by linarith
  have hscl : log M ≤ 2*log D := by
    have h := log_le_log (zero_lt_one.trans h₂) hM'
    rw [log_mul (by norm_num) (zero_lt_one.trans hpD).ne'] at h
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ D)]
  have hw : D/(log D)^2 ≤ 8*(M/(log M)^2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity : 0 < (log D)^2) (by positivity)]
    have hi : (log (M:ℝ))^2 ≤ (2*log D)^2 := pow_le_pow_left₀ hlm.le hscl _
    calc D*(log M)^2 ≤ (2*M)*(2*log D)^2 := by gcongr; linarith
         _ = 8*M*log D^2 := by ring
  have hh := (abs_le.mp (herr M w σ c hM hc)).1
  have hnonneg : 0 ≤ D/(log D)^2 := by positivity
  have hb : D/(log D)^2 ≤ H*(D/(log D)^2) := by simpa using mul_le_mul_of_nonneg_right hH hnonneg
  calc S ≤ M*normalizedMain c ⟨(M:ℝ),w,σ⟩ + ((A+1)*H)*(D/(log D)^2) := by
         rw [add_mul,one_mul,add_mul]
         simp only [one_mul] at hh
         linarith only [hs, hh, hb]
       _ ≤ M*normalizedMain c ⟨(M:ℝ),w,σ⟩ + ((A+1)*H)*(8*(M/(log M)^2)) := by gcongr
       _ = _ := by ring

end Pass31.LevelTransport
