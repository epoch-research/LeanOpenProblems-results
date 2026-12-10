import Submission.Proof.Profile4.Quadrature

/-!
# The local signed Rosser residual

The Euler product in a prediction always has a strict cutoff. Its constant-profile
part telescopes *exactly*, including when the cutoff is itself a prime. Only the
profile deviations from one need to be transferred through Mertens quadrature.

`main_residual` allows a closed child sum on the clamped branch, including at the
junction. Above the junction the child sum must be strict.
-/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Finset

/-- The prefix product at a prime stops before that prime. -/
lemma V_log_natCast {n : ℕ} (hn : 0 < n) :
    V (log n) = ∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ)) := by
  simp [V, exp_log (Nat.cast_pos.mpr hn)]

/-- The discrete Euler telescope, before passing to a real cutoff. -/
theorem primesBelow_V_telescope (n : ℕ) :
    (∏ p ∈ Nat.primesBelow n, (1 - 1 / (p : ℝ))) =
      1 - ∑ p ∈ Nat.primesBelow n, V (log p) / p := by
  induction n with
  | zero => simp [Nat.primesBelow_zero]
  | succ n ih =>
    rw [Nat.primesBelow_succ]
    split_ifs with hp
    · rw [prod_insert (Nat.notMem_primesBelow _), sum_insert (Nat.notMem_primesBelow _),
        V_log_natCast hp.pos, ih]
      ring
    · exact ih

/-- Strict-cut Euler telescope: even a prime exactly equal to `exp U` is excluded. -/
theorem V_telescope (U : ℝ) : V U = 1 - ∑ p ∈ primeCut false U, V (log p) / p :=
  primesBelow_V_telescope _

lemma V_le_one (U : ℝ) : V U ≤ 1 := by
  rw [V_telescope]
  exact sub_le_self _ (sum_nonneg fun p _ ↦ div_nonneg (V_pos _).le (Nat.cast_nonneg p))

/-- Fourth-order vanishing of the opposite-profile error in the prime coordinate. -/
theorem G_recip_fourth : ∃ K ≥ (0 : ℝ), ∀ b {v : ℝ}, 0 < v → v ≤ 1/2 →
    |G b (v⁻¹-1)-1| ≤ K*v^4 := by
  obtain ⟨K,hK,hr⟩ := regular_gtest_half
  refine ⟨K,hK,fun b v hv hv' ↦ ?_⟩
  have h := (hr b v hv.le hv').1
  rw [gtest, abs_div, abs_of_nonneg (sq_nonneg v), div_le_iff₀ (sq_pos_of_pos hv)] at h
  calc _ ≤ K*v^2*v^2 := h
       _ = _ := by ring

/-- Both endpoint conventions have logarithmic prime mass `O(U)`, with no
additive constant: a nonempty cut necessarily has `log 2 ≤ U`. -/
theorem primeCut_log_mass_le : ∃ M ≥ (0 : ℝ), ∀ (cl : Bool) {U : ℝ}, 0 ≤ U →
    (∑ p ∈ primeCut cl U, log p / p) ≤ M*U := by
  obtain ⟨A,hA,ha⟩ := prime_log_mass_discrepancy
  obtain ⟨B,_,hb⟩ := prime_log_mass_discrepancy_open
  let M := max A B
  have hM : 0 ≤ M := hA.trans (le_max_left ..)
  have h2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨1 + M/log 2, by positivity, ?_⟩
  intro cl U hU
  by_cases hu : log 2 ≤ U
  · have hd : |(∑ p ∈ primeCut cl U, log p / p) - U| ≤ M := by
      cases cl
      · exact (hb _ hU).trans (le_max_right ..)
      · exact (ha _ hU).trans (le_max_left ..)
    calc _ ≤ U + M := by linarith only [(abs_le.mp hd).2]
         _ = U + M/log 2 * log 2 := by rw [div_mul_cancel₀ _ h2.ne']
         _ ≤ U + M/log 2 * U := by gcongr
         _ = _ := by ring
  · have hempty : primeCut cl U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp',hep⟩ := mem_primeCut.mp hp
      have hpe : (p : ℝ) ≤ exp U := by
        cases cl
        · exact le_of_lt hep
        · exact hep
      exact hu ((log_le_iff_le_exp zero_lt_two).2
        (le_trans (by exact_mod_cast hp'.two_le : (2:ℝ) ≤ p) hpe))
    rw [hempty, sum_empty]
    positivity

/-- Second moment of scaled logarithms with reciprocal-prime weights. -/
theorem primeCut_second_moment : ∃ M ≥ (0 : ℝ), ∀ (cl : Bool) {L r : ℝ},
    0 < L → 0 ≤ r → (∑ p ∈ primeCut cl (L*r), (vprime L p)^2 / p) ≤ M*r^2 := by
  obtain ⟨M,hM,hm⟩ := primeCut_log_mass_le
  refine ⟨M,hM,fun cl L r hL hr ↦ ?_⟩
  calc _ ≤ ∑ p ∈ primeCut cl (L*r), r/L * (log p / p) := by
            apply sum_le_sum
            intro p hp
            obtain ⟨_, hv, hvr⟩ := mem_vprime hL hp
            calc _ ≤ (r * vprime L p) / p := by
                       rw [sq]
                       gcongr
                 _ = _ := by unfold vprime; ring
       _ = r/L * ∑ p ∈ primeCut cl (L*r), log p / p := (mul_sum ..).symm
       _ ≤ r/L * (M*(L*r)) := mul_le_mul_of_nonneg_left (hm cl (mul_nonneg hL.le hr))
         (div_nonneg hr hL.le)
       _ = _ := by field_simp

/-- The Mertens model of the child deviation is exactly a scaled quadrature;
there is no approximate change of variables at the prime nodes. -/
theorem sum_log_model_eq_quad (a : ℝ) (b cl : Bool) {L r : ℝ} (hL : 0 < L) :
    (∑ p ∈ primeCut cl (L*r), (a / log p) / p * (G b ((vprime L p)⁻¹-1)-1)) =
      (a/L) * quad cl L r (gtest b) := by
  rw [quad, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp' := (mem_primeCut.mp hp).1
  have hup : 0 < log p := log_pos (by exact_mod_cast hp'.one_lt)
  simp only [gtest, vprime]
  field_simp

/-- Replacing the Euler products *only on the deviations* costs `O(r²/L²)`.
The Mertens coefficient `a` here and in the parent must be the same. -/
theorem sum_V_deviation_error {a E : ℝ} (hE : 0 ≤ E)
    (hV : ∀ u : ℝ, log 2 ≤ u → |V u - a/u| ≤ E/u^2) :
    ∃ C ≥ (0 : ℝ), ∀ (b cl : Bool) {L r : ℝ}, 0 < L → 0 ≤ r → r ≤ 1/2 →
    |(∑ p ∈ primeCut cl (L*r), V (log p) / p * (G b ((vprime L p)⁻¹-1)-1)) -
      (a/L)*quad cl L r (gtest b)| ≤ C*r^2/L^2 := by
  obtain ⟨K,hK,hg⟩ := G_recip_fourth
  obtain ⟨M,hM,hm⟩ := primeCut_second_moment
  refine ⟨E*K*M,by positivity,fun b cl L r hL hr hhalf ↦ ?_⟩
  let S := primeCut cl (L*r)
  let d (p : ℕ) := G b ((vprime L p)⁻¹-1)-1
  rw [← sum_log_model_eq_quad a b cl hL, ← sum_sub_distrib]
  calc _ ≤ ∑ p ∈ S, |V (log p) / p * d p - (a / log p) / p * d p| := abs_sum_le_sum_abs ..
       _ ≤ ∑ p ∈ S, (E*K/L^2) * ((vprime L p)^2 / p) := by
          refine sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp',hv,hvr⟩ := mem_vprime hL hp
          have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'.pos
          have hu : log 2 ≤ log p := log_le_log zero_lt_two (by exact_mod_cast hp'.two_le)
          have hu0 : 0 < log p := (log_pos one_lt_two).trans_le hu
          rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hp0]
          calc _ ≤ (E/(log p)^2 / p) * (K*(vprime L p)^4) := mul_le_mul
                     (div_le_div_of_nonneg_right (hV _ hu) hp0.le) (hg b hv (hvr.trans hhalf))
                     (abs_nonneg _) (by positivity)
               _ = _ := by unfold vprime; field_simp
       _ = (E*K/L^2) * ∑ p ∈ S, (vprime L p)^2 / p := (mul_sum ..).symm
       _ ≤ (E*K/L^2) * (M*r^2) := mul_le_mul_of_nonneg_left (hm cl hL hr) (by positivity)
       _ = _ := by ring

/-- The same fourth-order bound at the parent shape `r⁻¹`. -/
theorem G_inv_fourth : ∃ K ≥ (0 : ℝ), ∀ b {r : ℝ}, 0 < r → r ≤ 1/2 →
    |G b r⁻¹-1| ≤ K*r^4 := by
  obtain ⟨K,hK,hg⟩ := G_recip_fourth
  refine ⟨K,hK,fun b r hr hhalf ↦ ?_⟩
  have hv : 0 < (r⁻¹+1)⁻¹ := by positivity
  have hvr : (r⁻¹+1)⁻¹ ≤ r := by
    simpa using inv_anti₀ (inv_pos.mpr hr) (show r⁻¹ ≤ r⁻¹+1 by linarith)
  have h := hg b hv (hvr.trans hhalf)
  simp only [inv_inv, add_sub_cancel_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvr _) hK)

/-- Sum of the predictions of the children of state `b`, with their prime weights. -/
def rosserPrimeSum (b cl : Bool) (L r : ℝ) : ℝ :=
  ∑ p ∈ primeCut cl (L*r), V (log p) / p * G (!b) ((vprime L p)⁻¹-1)

/-- Peeling off the constant profile at a strict cutoff leaves just `V` and a
sum of rapidly vanishing deviations. -/
theorem rosserPrimeSum_strict_split (b : Bool) (L r : ℝ) :
    rosserPrimeSum b false L r = (1 - V (L*r)) +
      ∑ p ∈ primeCut false (L*r), V (log p) / p * (G (!b) ((vprime L p)⁻¹-1)-1) := by
  rw [V_telescope, sub_sub_cancel, rosserPrimeSum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by ring

/-- Natural strict cutoff: this estimate needs no large-`L` threshold beyond
`log 2 ≤ L*r`. In particular it applies when `r⁻¹ = cut b`. -/
theorem main_residual_strict : ∃ C ≥ (0 : ℝ), ∀ (b : Bool) {L r : ℝ},
    0 < L → 0 < r → r ≤ (cut b)⁻¹ → log 2 ≤ L*r →
    |1 - rosserPrimeSum b false L r - V (L*r)*G b r⁻¹| ≤ C*r^2/L^2 := by
  obtain ⟨a,ha,E,hE,hV⟩ := mertens_euler_product
  obtain ⟨B,hB,hchild⟩ := sum_V_deviation_error hE hV
  obtain ⟨K,hK,hparent⟩ := G_inv_fourth
  obtain ⟨T,hT,hq⟩ := quad_gtest_error
  refine ⟨B+a*T+E*K,by positivity,fun b L r hL hr hc hU ↦ ?_⟩
  have hhalf := hc.trans (show (cut b)⁻¹ ≤ 1/2 by cases b <;> norm_num)
  let U := L*r
  let d := G b r⁻¹-1
  let q := quad false L r (gtest (!b))
  let D := ∑ p ∈ primeCut false U, V (log p) / p * (G (!b) ((vprime L p)⁻¹-1)-1)
  have hD : |D - (a/L)*q| ≤ B*r^2/L^2 := hchild (!b) false hL hr.le hhalf
  have hQ : |(a/L)*(q + r⁻¹*d)| ≤ a*T*r^2/L^2 := calc
    _ = (a/L)*|q + r⁻¹*d| := by rw [abs_mul, abs_of_pos (div_pos ha hL)]
    _ ≤ (a/L)*(T*r^2/L) := mul_le_mul_of_nonneg_left (hq b false hL hr hc) (by positivity)
    _ = _ := by ring
  have hP : |(V U - a/U)*d| ≤ E*K*r^2/L^2 := calc
    _ ≤ (E/U^2)*(K*r^4) := by
      rw [abs_mul]
      exact mul_le_mul (hV _ hU) (hparent b hr hhalf) (abs_nonneg _) (by positivity)
    _ = _ := by dsimp only [U]; field_simp
  have hid : 1 - rosserPrimeSum b false L r - V U * G b r⁻¹ =
      -((D-(a/L)*q) + (a/L)*(q+r⁻¹*d) + (V U-a/U)*d) := by
    have hs : rosserPrimeSum b false L r = (1-V U)+D := rosserPrimeSum_strict_split ..
    have he : a/U = a/L*r⁻¹ := by dsimp only [U]; rw [div_mul_eq_div_div, div_eq_mul_inv _ r]
    rw [hs, he]
    dsimp only [d]
    ring
  change |1 - rosserPrimeSum b false L r - V U * G b r⁻¹| ≤ _
  rw [hid, abs_neg]
  calc _ ≤ (|D-(a/L)*q| + |(a/L)*(q+r⁻¹*d)|) + |(V U-a/U)*d| :=
             (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
       _ ≤ (B*r^2/L^2 + a*T*r^2/L^2) + E*K*r^2/L^2 := add_le_add (add_le_add hD hQ) hP
       _ = _ := by ring

private lemma abs_G_le_four (b : Bool) (x : ℝ) : |G b x| ≤ 4 := by
  obtain ⟨h,h'⟩ := G_bounds b x
  rw [abs_of_nonneg h]
  exact h'.trans ((div_le_iff₀ c_pos).2 (by linarith [half_le_c]))

/-- The atom that can distinguish the two sums costs at most `4 exp(-L*r)`.
This bound is independent of the endpoint being prime. -/
theorem rosserPrimeSum_endpoint_error (b cl : Bool) (L r : ℝ) :
    |rosserPrimeSum b cl L r - rosserPrimeSum b false L r| ≤ 4 / exp (L*r) := by
  cases cl
  · rw [sub_self, abs_zero]; positivity
  · apply prime_sum_endpoint_error (fun p ↦ V (log p) / p * G (!b) ((vprime L p)⁻¹-1))
      (exp_pos _).le (by positivity)
    intro p hp hpx
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [abs_mul, abs_div, abs_of_pos (V_pos _), abs_of_pos hp0]
    calc _ ≤ (1 / (p:ℝ)) * 4 := mul_le_mul
               (div_le_div_of_nonneg_right (V_le_one _) hp0.le) (abs_G_le_four ..)
               (abs_nonneg _) (by positivity)
         _ = _ := by rw [hpx]; ring

private lemma log_two_le_scale {L x : ℝ} (hL : 3*log 2 ≤ L) (hx : 0 < x) (hx' : x ≤ 3) :
    log 2 ≤ L/x := by
  apply (le_div_iff₀ hx).2
  calc _ ≤ log 2 * 3 := mul_le_mul_of_nonneg_left hx' (log_pos one_lt_two).le
       _ ≤ L := mul_comm (log 2) 3 ▸ hL

/-- The leading term of the prediction on the base interval is independent of
shape: it is zero in the lower state and `2a/(Lc)` in the upper state. -/
private lemma clamped_prediction_error {a E L x : ℝ} (hE : 0 ≤ E)
    (hV : ∀ u : ℝ, log 2 ≤ u → |V u - a/u| ≤ E/u^2) (b : Bool)
    (hL : 3*log 2 ≤ L) (hx : 1 ≤ x) (hc : x ≤ cut b) :
    |V (L/x)*G b x - (a/L)*((if b then 2 else 0)/c)| ≤ 36*E/L^2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx3 := hc.trans (show cut b ≤ 3 by cases b <;> norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have he : a/(L/x)*G b x = (a/L)*((if b then 2 else 0)/c) := by
    rw [G_of_le_cut b hx hc]
    field_simp [c_pos.ne']
  rw [← he, ← sub_mul, abs_mul]
  calc _ ≤ (E/(L/x)^2) * 4 := mul_le_mul (hV _ (log_two_le_scale hL hx0 hx3))
             (abs_G_le_four ..) (abs_nonneg _) (by positivity)
       _ = (4*E)*x^2/L^2 := by field_simp
       _ ≤ (4*E)*(3:ℝ)^2/L^2 := by gcongr
       _ = _ := by ring

/-- On the clamped branch both endpoint conventions are admissible, even at
`s = cut b`. Here `s ≤ 3`, so a single endpoint prime is exponentially cheap. -/
theorem main_residual_clamped : ∃ C ≥ (0 : ℝ), ∀ (b cl : Bool) {L s : ℝ},
    3*log 2 ≤ L → 1 ≤ s → s ≤ cut b →
    |1 - rosserPrimeSum b cl L (cut b)⁻¹ - V (L/s)*G b s| ≤ C/L^2 := by
  obtain ⟨A,hA,hn⟩ := main_residual_strict
  obtain ⟨a,_,E,hE,hV⟩ := mertens_euler_product
  refine ⟨A+72+72*E,by positivity,fun b cl L s hL hs hc ↦ ?_⟩
  let k := cut b
  have hk1 : 1 ≤ k := by cases b <;> norm_num [k]
  have hk3 : k ≤ 3 := by cases b <;> norm_num [k]
  have hk : 0 < k := zero_lt_one.trans_le hk1
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hU := log_two_le_scale hL hk hk3
  have hstrict : |1 - rosserPrimeSum b false L k⁻¹ - V (L/k)*G b k| ≤ A/L^2 := by
    have h := hn b hL0 (inv_pos.mpr hk) le_rfl (show log 2 ≤ L*k⁻¹ from hU)
    rw [inv_inv, ← div_eq_mul_inv] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_of_le_one_right hA (pow_le_one₀ (inv_pos.mpr hk).le ((inv_le_one₀ hk).2 hk1))
  have hend : |rosserPrimeSum b false L k⁻¹ - rosserPrimeSum b cl L k⁻¹| ≤ 72/L^2 := by
    rw [abs_sub_comm]
    apply (rosserPrimeSum_endpoint_error b cl L k⁻¹).trans
    have h3 : L/3 ≤ L*k⁻¹ := div_le_div_of_nonneg_left hL0.le hk hk3
    have he := (quadratic_le_exp_of_nonneg (x := L/3) (by positivity)).trans (exp_le_exp.mpr h3)
    apply (div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos hL0)).2
    nlinarith only [he, hL0.le]
  have hdiff : |V (L/k)*G b k - V (L/s)*G b s| ≤ 72*E/L^2 := calc
    _ ≤ |V (L/k)*G b k - (a/L)*((if b then 2 else 0)/c)| +
        |(a/L)*((if b then 2 else 0)/c) - V (L/s)*G b s| := abs_sub_le ..
    _ ≤ 36*E/L^2 + 36*E/L^2 := add_le_add (clamped_prediction_error hE hV b hL hk1 le_rfl)
        (by rw [abs_sub_comm]; exact clamped_prediction_error hE hV b hL hs hc)
    _ = _ := by ring
  let N := rosserPrimeSum b false L k⁻¹
  let S := rosserPrimeSum b cl L k⁻¹
  let P := V (L/k)*G b k
  let Y := V (L/s)*G b s
  calc |1-S-Y| = |(1-N-P)+(N-S)+(P-Y)| := by ring_nf
       _ ≤ (|1-N-P| + |N-S|) + |P-Y| := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
       _ ≤ (A/L^2 + 72/L^2) + 72*E/L^2 := add_le_add (add_le_add hstrict hend) hdiff
       _ = _ := by ring

private lemma inv_sq_le_four_bar {s : ℝ} (hs : 1 ≤ s) : (s⁻¹)^2 ≤ 4*bar s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hpos : 0 < 1+s := by linarith
  rw [bar, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos), ← mul_pow]
  have h : s⁻¹*(1+s) ≤ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hs0]
    linarith
  calc _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hs0).le hpos.le) h 2
       _ = 4 := by norm_num

private lemma one_le_sixteen_bar {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 3) : 1 ≤ 16*bar s := by
  have hpos : 0 < 1+s := by linarith
  rw [bar, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos), one_mul]
  have h := pow_le_pow_left₀ hpos.le (show 1+s ≤ 4 by linarith) 2
  norm_num at h
  exact h

/-- **Local signed Rosser comparison.** `false` is the lower state (`β=2`),
`true` the upper state (`β=3`). The parent prediction uses the strict product
at `L/s`. A closed child sum is allowed up to and including the junction, but
never above it. The constants are independent of both states and the shape. -/
theorem main_residual : ∃ C ≥ (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ L ≥ L0,
    ∀ (b cl : Bool) (s : ℝ), lo b ≤ s → log 2 ≤ L/s → (cl = true → s ≤ cut b) →
    let r := (max s (cut b))⁻¹
    |1 - (∑ p ∈ primeCut cl (L*r), V (log p) / p * G (!b) ((vprime L p)⁻¹-1)) -
      V (L/s)*G b s| ≤ C*bar s/L^2 := by
  obtain ⟨A,hA,hn⟩ := main_residual_strict
  obtain ⟨B,hB,hc⟩ := main_residual_clamped
  refine ⟨4*A+16*B,by positivity,3*log 2,by positivity,fun L hL b cl s hlo hy hcl ↦ ?_⟩
  have hs : 1 ≤ s := le_trans (by cases b <;> norm_num : 1 ≤ lo b) hlo
  have hs0 := zero_lt_one.trans_le hs
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hbar : 0 ≤ bar s := by unfold bar; positivity
  change |1 - rosserPrimeSum b cl L (max s (cut b))⁻¹ - V (L/s)*G b s| ≤ _
  by_cases hcut : s ≤ cut b
  · rw [max_eq_right hcut]
    apply (hc b cl hL hs hcut).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h := one_le_sixteen_bar hs (hcut.trans (by cases b <;> norm_num))
    nlinarith only [mul_le_mul_of_nonneg_left h hB, mul_nonneg hA hbar]
  · have hcl' : cl = false := by cases cl <;> simp_all
    have hcs := le_of_lt (lt_of_not_ge hcut)
    have hk : 0 < cut b := by cases b <;> norm_num
    rw [hcl', max_eq_left hcs]
    have h := hn b hL0 (inv_pos.mpr hs0) (inv_anti₀ hk hcs) (show log 2 ≤ L*s⁻¹ from hy)
    rw [inv_inv, ← div_eq_mul_inv] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left (inv_sq_le_four_bar hs) hA, mul_nonneg hB hbar]

end Profile4
