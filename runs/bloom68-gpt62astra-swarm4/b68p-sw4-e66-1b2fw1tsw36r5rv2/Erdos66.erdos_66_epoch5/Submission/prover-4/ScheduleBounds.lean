import Submission.ScheduleRadix

/-! # Quantitative consequences of the prime-radix scheduler

`ladder_nonempty` and `ladder_ap` build the data used here. `B j` includes
factor `j` (in particular the seed `B 0` is a genuine factor). A window
consists of `b j < f ≤ j`; the stage with lag `d` has endpoints `B (j+d)`
and `B (j+d+1)`. Set the clock lookahead to at least `d+2` when also using
the previous stage. The main estimates have pointwise, finite hypotheses.
-/

namespace Erdos66.Schedule
open Finset Filter Topology

/-- Telescope uniform bounds on a finite interval; no product/filter exchange. -/
theorem increment_bounds (g : ℕ → ℝ) (b m : ℕ) (x y : ℝ)
    (h : ∀ i, b ≤ i → i < b+m → x ≤ g (i+1)-g i ∧ g (i+1)-g i ≤ y) :
    (m:ℝ)*x ≤ g (b+m)-g b ∧ g (b+m)-g b ≤ (m:ℝ)*y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hl,hu⟩ := ih fun i hi hj ↦ h i hi (by omega)
    obtain ⟨hl',hu'⟩ := h (b+m) (by omega) (by omega)
    simp only [Nat.cast_add_one,← Nat.add_assoc]
    constructor <;> linarith

namespace Ladder
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {padded : Bool} (S : Ladder P a r F c padded)

abbrev A := offset S.T
abbrev k := S.W.k
abbrev R (j : ℕ) := guard r S.k S.A j padded
abbrev K (j : ℕ) : ℕ := 2^(a (S.k j))
abbrev M (j : ℕ) := (S.p j * S.R j)^2
abbrev D (j : ℕ) := S.B (S.W.b j)
noncomputable abbrev L (j : ℕ) : ℝ := Real.log (S.B j)
/-- Product of the tags up to and including `j`. -/
def U (j : ℕ) := ∏ h ∈ range (j+1), S.K h

lemma offset_ge : 64 ≤ S.A := by dsimp [A,offset]; omega

lemma money (j : ℕ) : 64*S.k j + a (S.k j) + r (S.k j) + F (S.k j) ≤ j+S.A :=
  (S.covers _).trans ((S.W.budget j).trans (by dsimp [A,offset]; omega))

lemma K_le (j : ℕ) (hj : S.T 1 ≤ j) : S.K j ≤ 2^j := by
  have h := (S.covers (S.k j)).trans (S.W.budget j)
  rw [max_eq_right hj] at h
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_formula (j : ℕ) : S.B j = ∏ i ∈ range (j+1), S.M i := by
  induction j with
  | zero => simpa using S.initial
  | succ j ih => rw [prod_range_succ,← ih]; exact S.next j

lemma L_pos (j : ℕ) : 0 < S.L j := by
  have h : (0:ℝ) < (j:ℝ)+S.A := by exact_mod_cast (show 0 < j+S.A by have := S.offset_ge; omega)
  exact (pow_pos h 4).trans_le (S.large j)

lemma B_pos (j : ℕ) : 0 < S.B j := by
  by_contra! h
  have := S.L_pos j
  simp [L,show S.B j = 0 by omega] at this

lemma L_strict : StrictMono S.L := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := S.L_pos j
  have hk : 0 < (S.k (j+1):ℝ) := by exact_mod_cast S.W.positive (j+1)
  exact lt_of_lt_of_le (by nlinarith [mul_pos (by positivity : (0:ℝ) < 2/(S.k (j+1):ℝ)) hp]) (S.gain j).1

lemma B_strict : StrictMono S.B := by
  intro i j hij
  by_contra! h
  exact (S.L_strict hij).not_ge (Real.log_le_log (by exact_mod_cast S.B_pos j) (by exact_mod_cast h))

/-- Every sufficiently large integer belongs to exactly one (fixed-lag) stage. -/
theorem stage_unique (d n : ℕ) (hn : S.B d ≤ n) :
    ∃! j : ℕ, S.B (j+d) ≤ n ∧ n < S.B (j+d+1) := by
  let j := Nat.findGreatest (fun i ↦ S.B (i+d) ≤ n) n
  have hj : S.B (j+d) ≤ n := Nat.findGreatest_spec (P := fun i ↦ S.B (i+d) ≤ n) (Nat.zero_le n) (by simpa using hn)
  have hj' : n < S.B (j+d+1) := by
    by_contra! h
    have he : S.B ((j+1)+d) ≤ n := by simpa only [add_right_comm] using h
    have hx := Nat.le_findGreatest (P := fun i ↦ S.B (i+d) ≤ n)
      (show j+1 ≤ n by have hh : (j+1)+d ≤ S.B ((j+1)+d) := S.B_strict.id_le _; exact (Nat.le_add_right ..).trans (hh.trans he)) he
    exact Nat.not_succ_le_self j hx
  refine ⟨j,⟨hj,hj'⟩,?_⟩
  intro i ⟨hi,hi'⟩
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((S.B_strict.monotone (show i+d+1 ≤ j+d by omega)).not_gt (hj.trans_lt hi'))
  · exact h
  · exact False.elim ((S.B_strict.monotone (show j+d+1 ≤ i+d by omega)).not_gt (hi.trans_lt hj'))

lemma cost_le (j : ℕ) : (F (S.k j):ℝ) ≤ S.L j / S.k j := by
  have h := S.money j
  have hf : (F (S.k j):ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show F (S.k j) ≤ j+S.A by omega)
  have hk : (S.k j:ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show S.k j ≤ j+S.A by omega)
  have hq : (1:ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show 1 ≤ j+S.A by have := S.offset_ge; omega)
  apply (le_div_iff₀ (by exact_mod_cast S.W.positive j)).2
  calc
    _ ≤ ((j:ℝ)+S.A)^2 := by rw [sq]; gcongr
    _ ≤ ((j:ℝ)+S.A)^4 := pow_le_pow_right₀ hq (by decide)
    _ ≤ _ := S.large j

/-- Uniform additive increments of the *double* log make telescoping easy. -/
lemma log_increment (j : ℕ) :
    1/(S.k (j+1):ℝ) ≤ Real.log (S.L (j+1)) - Real.log (S.L j) ∧
    Real.log (S.L (j+1)) - Real.log (S.L j) ≤ 16/(S.k (j+1):ℝ) := by
  let k : ℝ := S.k (j+1)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast (show 1 ≤ S.W.k (j+1) from S.W.positive _)
  have hk' : 0 < k := by linarith
  have h₁ := Real.log_le_log (mul_pos (by positivity : (0:ℝ) < 1+2/k) (S.L_pos j)) (S.gain j).1
  have h₂ := Real.log_le_log (S.L_pos (j+1)) (S.gain j).2
  change Real.log (S.L (j+1)) ≤ Real.log ((1+16/k)*S.L j) at h₂
  rw [Real.log_mul (by positivity) (S.L_pos j).ne'] at h₁ h₂
  have hh : 1/k ≤ Real.log (1+2/k) := calc
    _ ≤ 2/(1+k) := (div_le_div_iff₀ hk' (by positivity)).2 (by linarith)
    _ = 2*(2/k)/(2/k+2) := by field_simp
    _ ≤ _ := Real.le_log_one_add_of_nonneg (by positivity)
  change 1/k ≤ _ ∧ _ ≤ 16/k
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+16/k)]

/-- Finite version of the polynomial bottom squeeze. In particular it is uniform
right at a tier promotion, not just in the middle of plateaus. -/
theorem bottom_sandwich (j : ℕ) (hk : 8 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) :
    (S.k j:ℝ)^2 * Real.log (S.D j) ≤ S.L j ∧ S.L j ≤ (S.k j:ℝ)^96 * Real.log (S.D j) := by
  let k : ℝ := S.k j
  have hk' : 0 < k := by dsimp [k]; exact_mod_cast S.W.positive j
  have h := increment_bounds (fun i ↦ Real.log (S.L i)) (S.W.b j) (S.W.m j) (1/k) (32/k) (by
    intro i hi hj
    rw [S.W.cut] at hj
    have h₁ : (S.k (i+1):ℝ) ≤ k := by dsimp [k]; exact_mod_cast S.W.mono (show i+1 ≤ j by omega)
    have hi' := S.W.positive (i+1)
    have hiR : 0 < (S.k (i+1):ℝ) := by exact_mod_cast hi'
    have h₂ := S.W.adjacent (i := i+1) (j := j) (t := j) (by omega) (by omega)
    have hkr : k ≤ 2*(S.k (i+1):ℝ) := by dsimp [k]; exact_mod_cast (show S.W.k j ≤ 2*S.W.k (i+1) by omega)
    exact ⟨(one_div_le_one_div_of_le hiR h₁).trans (S.log_increment i).1,
      (S.log_increment i).2.trans ((div_le_div_iff₀ hiR hk').2 (by linarith))⟩)
  rw [S.W.cut] at h
  obtain ⟨hm,hm'⟩ := S.W.width j hk hl
  have hlo : 2*Real.log k ≤ (S.W.m j:ℝ)*(1/k) := by
    rw [mul_one_div,le_div_iff₀ hk']; linarith only [hm]
  have hhi : (S.W.m j:ℝ)*(32/k) ≤ 96*Real.log k := by
    rw [← mul_div_assoc,div_le_iff₀ hk']; linarith only [hm']
  obtain ⟨h1,h2⟩ := h
  constructor
  · apply (Real.log_le_log_iff (mul_pos (pow_pos hk' _) (S.L_pos _)) (S.L_pos _)).1
    rw [Real.log_mul (pow_ne_zero _ hk'.ne') (S.L_pos _).ne',Real.log_pow]
    change 2*Real.log k + Real.log (S.L (S.W.b j)) ≤ Real.log (S.L j)
    linarith
  · apply (Real.log_le_log_iff (S.L_pos _) (mul_pos (pow_pos hk' _) (S.L_pos _))).1
    rw [Real.log_mul (pow_ne_zero _ hk'.ne') (S.L_pos _).ne',Real.log_pow]
    change Real.log (S.L j) ≤ 96*Real.log k + Real.log (S.L (S.W.b j))
    linarith

theorem bottom_ratio : ∀ᶠ j in atTop,
    1/(S.k j:ℝ)^96 ≤ Real.log (S.D j)/S.L j ∧ Real.log (S.D j)/S.L j ≤ 1/(S.k j:ℝ)^2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp S.W.divergent)
  filter_upwards [S.W.divergent.eventually_ge_atTop 8, ht.eventually_ge_atTop 8] with j hj hl
  have hk : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  obtain ⟨h1,h2⟩ := S.bottom_sandwich j hj hl
  exact ⟨(div_le_div_iff₀ (pow_pos hk _) (S.L_pos j)).2 (by linarith),
    (div_le_div_iff₀ (S.L_pos j) (pow_pos hk _)).2 (by linarith)⟩

/-- The total number of tag bits (not the product of the tags). -/
def bits (j : ℕ) := ∑ h ∈ range (j+1), a (S.k h)

theorem U_eq (j : ℕ) : S.U j = 2^(S.bits j) := prod_pow_eq_pow_sum ..

theorem bits_le (j : ℕ) : S.bits j ≤ (j+S.A)^2 := by
  have hA := S.offset_ge
  calc
    _ ≤ ∑ _h ∈ range (j+1), (j+S.A) := sum_le_sum fun h hh ↦ by
      have := S.money h; have := mem_range.mp hh; omega
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,sq,Nat.cast_id]; gcongr; omega

theorem R_dvd_B (j : ℕ) : S.R j ∣ S.B j := by
  have h : S.R j ∣ S.M j := (dvd_mul_left .. : S.R j ∣ S.p j * S.R j).trans (dvd_pow_self _ (by decide))
  cases j with
  | zero => rw [S.initial]; exact h
  | succ j => rw [S.next]; exact h.trans (dvd_mul_left ..)

theorem guard_sizing (S : Ladder P a r F c) (j : ℕ) : r (S.k j) ∣ S.R j ∧ 2^j ≤ S.R j := by
  change _ ∣ r (S.k j)*2^((2*(j+S.A))^2) ∧ _
  refine ⟨dvd_mul_right ..,?_⟩
  have h : j ≤ (2*(j+S.A))^2 := (show j ≤ 2*(j+S.A) by omega).trans (Nat.le_self_pow (by decide) _)
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.le_mul_of_pos_left _ (S.r_pos _))

/-- One guard in the bottom is already enough for the entire cumulative tag. -/
theorem U_dvd_guard (S : Ladder P a r F c) {j f : ℕ} (h : j ≤ 2*f+1) : S.U j ∣ S.R f := by
  rw [S.U_eq]
  apply dvd_trans (pow_dvd_pow 2 ((S.bits_le j).trans (show (j+S.A)^2 ≤ (2*(f+S.A))^2 by
    apply Nat.pow_le_pow_left; have := S.offset_ge; omega)))
  exact dvd_mul_left ..

theorem K_double_dvd (S : Ladder P a r F c) (j : ℕ) : S.K (2*j) ∣ S.R j :=
  (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self (2*j))) : S.K (2*j) ∣ S.U (2*j)).trans
    (S.U_dvd_guard (by omega))

theorem U_dvd_previous (S : Ladder P a r F c) (j : ℕ) : S.U j ∣ S.D (j-1) :=
  (S.U_dvd_guard (by have := S.W.half (j-1); omega)).trans (S.R_dvd_B _)

lemma logU_le (j : ℕ) : Real.log (S.U j) ≤ ((j:ℝ)+S.A)^2 := by
  rw [S.U_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h : (S.bits j:ℝ) ≤ ((j:ℝ)+S.A)^2 := by exact_mod_cast S.bits_le j
  linarith [mul_nonneg (Nat.cast_nonneg (S.bits j) : (0:ℝ) ≤ S.bits j)
    (show 0 ≤ 1-Real.log 2 by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])]

/-- An explicit bound that works with either near bottom, including the previous one. -/
theorem tag_ratio_le {j f : ℕ} (h : j ≤ 2*f+1) :
    Real.log (S.U j)/S.L f ≤ 8/((j:ℝ)+S.A) := by
  have hA := S.offset_ge
  have hq : (0:ℝ) < (j:ℝ)+S.A := by exact_mod_cast (show 0 < j+S.A by omega)
  have h₁ : (1:ℝ) ≤ (f:ℝ)+S.A := by exact_mod_cast (show 1 ≤ f+S.A by omega)
  have h₂ : (j:ℝ)+S.A ≤ 2*((f:ℝ)+S.A) := by exact_mod_cast (show j+S.A ≤ 2*(f+S.A) by omega)
  apply (div_le_div_iff₀ (S.L_pos f) hq).2
  calc
    Real.log (S.U j)*((j:ℝ)+S.A) ≤ ((j:ℝ)+S.A)^2*((j:ℝ)+S.A) := by gcongr; exact S.logU_le j
    _ = ((j:ℝ)+S.A)^3 := by ring
    _ ≤ (2*((f:ℝ)+S.A))^3 := by gcongr
    _ = 8*((f:ℝ)+S.A)^3 := by ring
    _ ≤ 8*((f:ℝ)+S.A)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide : 3 ≤ 4)) (by norm_num)
    _ ≤ _ := by gcongr; exact S.large f

theorem tendsto_tag_ratio : Tendsto (fun j ↦ Real.log (S.U j)/Real.log (S.D j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun j ↦ div_nonneg (Real.log_natCast_nonneg _) (S.L_pos _).le)
    (fun j ↦ S.tag_ratio_le (j := j) (f := S.W.b j) (by have := S.W.half j; omega))
  exact (tendsto_atTop_add_const_right atTop (S.A:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 8

/-- Finite lag estimates in units of the two endpoint logs. -/
theorem lag_band (j d : ℕ) (hd : d ≤ c) :
    (d:ℝ)*(2/((S.k j:ℝ)+1)*S.L j) ≤ S.L (j+d)-S.L j ∧
      S.L (j+d)-S.L j ≤ (d:ℝ)*(16/(S.k j:ℝ)*S.L (j+d)) := by
  apply increment_bounds
  intro i hi hj
  have hlo : (S.k j:ℝ) ≤ S.k (i+1) := by exact_mod_cast S.W.mono (show j ≤ i+1 by omega)
  have hhi : (S.k (i+1):ℝ) ≤ (S.k j:ℝ)+1 := by exact_mod_cast S.W.span j (i+1) (by omega)
  have hk : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hk' : 0 < (S.k (i+1):ℝ) := by exact_mod_cast S.W.positive (i+1)
  have h₁ : 2/((S.k j:ℝ)+1)*S.L j ≤ 2/(S.k (i+1):ℝ)*S.L i := by
    gcongr; exact S.L_strict.monotone hi
  have h₂ : 16/(S.k (i+1):ℝ)*S.L i ≤ 16/(S.k j:ℝ)*S.L (j+d) := by
    gcongr; exact S.L_strict.monotone hj.le
  obtain ⟨hl,hu⟩ := S.gain i
  change (1+2/(S.k (i+1):ℝ))*S.L i ≤ S.L (i+1) at hl
  change S.L (i+1) ≤ (1+16/(S.k (i+1):ℝ))*S.L i at hu
  constructor <;> linarith

/-- Lower slack in the actual target log, for every `n` above the stage start.
For lag 32 this gives at least `32 log(n)/k`, not just an unspecified constant. -/
theorem lag_gap (j d n : ℕ) (hd : d ≤ c) (hk : 2*d+1 ≤ S.k j) (hn : S.B (j+d) ≤ n) :
    (d:ℝ)/(S.k j:ℝ)*Real.log n ≤ Real.log ((n:ℝ)/S.B j) := by
  let k : ℝ := S.k j
  have hk0 : 0 < k := by dsimp [k]; exact_mod_cast S.W.positive j
  have hkd : 2*(d:ℝ)+1 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (S.B_pos _).trans_le hn
  have hlog : S.L (j+d) ≤ Real.log n := Real.log_le_log (by exact_mod_cast S.B_pos _) (by exact_mod_cast hn)
  have hb := (S.lag_band j d hd).1
  have hg : (1 + 2*(d:ℝ)/(k+1))*S.L j ≤ Real.log n := by
    change (d:ℝ)*(2/(k+1)*S.L j) ≤ _ at hb
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb,hlog]
  have hnon : 0 ≤ 1-(d:ℝ)/k := sub_nonneg.mpr ((div_le_one hk0).2 (by linarith [Nat.cast_nonneg d (α := ℝ)]))
  have hm : 1 ≤ (1-(d:ℝ)/k)*(1+2*d/(k+1)) := by
    field_simp [show 0 < k+1 by linarith]
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (sub_nonneg.2 hkd)]
  have h : 1*S.L j ≤ (1-(d:ℝ)/k)*Real.log n := (mul_le_mul_of_nonneg_right hm (S.L_pos j).le).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hnon)
  rw [Real.log_div hn0.ne' (by exact_mod_cast (S.B_pos j).ne')]
  change (d:ℝ)/k * Real.log n ≤ Real.log n - S.L j
  linarith only [h]

/-- Companion upper slack bound; together they bound the high-quotient entropy. -/
theorem lag_gap_upper (j e n : ℕ) (he : e ≤ c) (hk : 16*e ≤ S.k j)
    (hn : 0 < n) (hu : n ≤ S.B (j+e)) :
    Real.log ((n:ℝ)/S.B j) ≤ (16*(e:ℝ)/(S.k j:ℝ))*Real.log n := by
  have hk0 : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hke : 16*(e:ℝ) ≤ S.k j := by exact_mod_cast hk
  have hlog : Real.log n ≤ S.L (j+e) := Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hu)
  have hm := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ((div_le_one hk0).2 hke))
  have h := (S.lag_band j e he).2
  rw [Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast (S.B_pos j).ne')]
  change Real.log n - S.L j ≤ _
  simp only [div_eq_mul_inv] at h hm ⊢
  linarith only [h,hm]

/-- The version of the gain bounds indexed by the *old* tier. -/
theorem gain_current (j : ℕ) : (1+1/(S.k j:ℝ))*S.L j ≤ S.L (j+1) ∧
    S.L (j+1) ≤ (1+16/(S.k j:ℝ))*S.L j := by
  have h := S.W.step j
  have hp := S.W.positive j
  have h₂ : (S.k (j+1):ℝ) ≤ 2*(S.k j:ℝ) := by exact_mod_cast (show S.W.k (j+1) ≤ 2*S.W.k j by omega)
  have h₁ : (S.k j:ℝ) ≤ S.k (j+1) := by exact_mod_cast S.W.mono (Nat.le_succ j)
  have hk : 0 < (S.k j:ℝ) := by exact_mod_cast hp
  have hk' : 0 < (S.k (j+1):ℝ) := by exact_mod_cast S.W.positive (j+1)
  have h₃ : 1/(S.k j:ℝ) ≤ 2/(S.k (j+1):ℝ) := (div_le_div_iff₀ hk hk').2 (by linarith)
  exact ⟨(mul_le_mul_of_nonneg_right (add_le_add_right h₃ 1) (S.L_pos j).le).trans (S.gain j).1,
    (S.gain j).2.trans (by change (1+16/(S.k (j+1):ℝ))*S.L j ≤ _; gcongr)⟩

lemma R_pos (j : ℕ) : 0 < S.R j := by
  cases padded
  · exact S.r_pos _
  · exact Nat.mul_pos (S.r_pos _) (pow_pos (by decide) _)

lemma M_pos (j : ℕ) : 0 < S.M j := pow_pos (Nat.mul_pos (S.p_pos _) (S.R_pos j)) _

/-- No very old digit can violate the stage slack, even when its own tier was small. -/
theorem max_factor_log {i j : ℕ} (hi : i ≤ j) (hk : 8 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) :
    Real.log (S.M i) ≤ 24/(S.k j:ℝ)*S.L j := by
  have hk0 : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  by_cases hb : i ≤ S.W.b j
  · have hdvd : S.M i ∣ S.B i := by rw [S.product_formula]; exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self i))
    have h₁ : Real.log (S.M i) ≤ S.L (S.W.b j) :=
      (Real.log_le_log (by exact_mod_cast S.M_pos i) (by exact_mod_cast Nat.le_of_dvd (S.B_pos i) hdvd)).trans
        (S.L_strict.monotone hb)
    have h₂ := (S.bottom_sandwich j hk hl).1
    have h₃ : (S.k j:ℝ) ≤ (S.k j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (S.k j)
    rw [div_mul_eq_mul_div,le_div_iff₀ hk0]
    calc
      _ ≤ S.L (S.W.b j)*(S.k j:ℝ)^2 := mul_le_mul h₁ h₃ hk0.le (S.L_pos _).le
      _ ≤ S.L j := by simpa only [mul_comm] using h₂
      _ ≤ _ := by linarith [S.L_pos j]
  · obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hf := S.W.adjacent (i := f+1) (j := j) (t := j) (by omega) (by omega)
    change S.k j ≤ S.k (f+1)+1 at hf
    have hf' : 2*(S.k j:ℝ) ≤ 3*(S.k (f+1):ℝ) := by exact_mod_cast (show 2*S.k j ≤ 3*S.k (f+1) by omega)
    have hp : 0 < (S.k (f+1):ℝ) := by exact_mod_cast S.W.positive _
    have hdiv : 16/(S.k (f+1):ℝ) ≤ 24/(S.k j:ℝ) := (div_le_div_iff₀ hp hk0).2 (by linarith)
    have hg := (S.gain f).2
    change S.L (f+1) ≤ (1+16/(S.k (f+1):ℝ))*S.L f at hg
    have he : S.L (f+1) = S.L f + Real.log (S.M (f+1)) := by
      change Real.log (S.B (f+1)) = _; rw [S.next,Nat.cast_mul,Real.log_mul (by exact_mod_cast (S.B_pos f).ne') (by exact_mod_cast (S.M_pos (f+1)).ne')]
    calc
      _ ≤ 16/(S.k (f+1):ℝ)*S.L f := by linarith
      _ ≤ _ := mul_le_mul hdiv (S.L_strict.monotone (by omega)) (S.L_pos f).le (by positivity)

/-- Even storing *all* guard digits through the current stage costs `o(L j)` in log. -/
theorem guard_entropy (j : ℕ) :
    (∑ i ∈ range (j+1), Real.log (S.R i)) / S.L j ≤ 5/((j:ℝ)+S.A) := by
  have hA := S.offset_ge
  have hq : (1:ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show 1 ≤ j+S.A by omega)
  have hq₂ : (j:ℝ)+S.A ≤ ((j:ℝ)+S.A)^2 := le_self_pow₀ hq (by decide)
  have hsum : (∑ i ∈ range (j+1), Real.log (S.R i)) ≤ 5*((j:ℝ)+S.A)^3 := calc
    _ ≤ ∑ _i ∈ range (j+1), (5*((j:ℝ)+S.A)^2) := sum_le_sum fun i hi ↦ by
      have hij := mem_range.mp hi
      have him : (i:ℝ)+S.A ≤ (j:ℝ)+S.A := by exact_mod_cast (show i+S.A ≤ j+S.A by omega)
      have hr : (r (S.k i):ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show r (S.k i) ≤ j+S.A by have := S.money i; omega)
      have he := guard_log r S.k S.r_pos S.A i padded
      change Real.log (S.R i) ≤ _ at he
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+S.A) him 2]
    _ = ((j:ℝ)+1)*(5*((j:ℝ)+S.A)^2) := by simp
    _ ≤ ((j:ℝ)+S.A)*(5*((j:ℝ)+S.A)^2) := by gcongr; exact_mod_cast (show 1 ≤ S.A by omega)
    _ = _ := by ring
  apply (div_le_div_iff₀ (S.L_pos j) (by linarith : 0 < (j:ℝ)+S.A)).2
  calc
    _ ≤ 5*((j:ℝ)+S.A)^3*((j:ℝ)+S.A) := by gcongr
    _ = 5*((j:ℝ)+S.A)^4 := by ring
    _ ≤ _ := by gcongr; exact S.large j

end Ladder
end Erdos66.Schedule
