import Submission.Proof.Profile4.Quadrature
/-! # Quantitative comparison for the moving slab in the Rosser tree -/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Finset Filter
open scoped Topology

/-- The correction to the critical transfer eigenprofile. -/
def J (A B : ℝ) (b : Bool) (s : ℝ) : ℝ := A*Hc b s - B*bar s

lemma radius_sq_le_four_bar (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    ((max s (cut b))⁻¹)^2 ≤ 4*bar s := by
  have hm : 0 < max s (cut b) := (zero_lt_one.trans_le hs).trans_le (le_max_left ..)
  have hpos : 0 < 1+s := by linarith
  rw [bar, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos), ← mul_pow]
  have h : (max s (cut b))⁻¹*(1+s) ≤ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hm]
    linarith only [hs, le_max_left s (cut b)]
  calc _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hm).le hpos.le) h 2
       _ = 4 := by norm_num

/-- The cap may sit on the plateau, but the parent in this estimate is always
at the original shape `s`. -/
lemma Q_two_Hc_error_shape : ∃ K ≥ (0 : ℝ), ∀ (b cl : Bool) {L s : ℝ},
    0 < L → 1 ≤ s → let r := (max s (cut b))⁻¹
    |Q 2 cl L r (Hc (!b)) - Hc b s| ≤ K*bar s/L := by
  obtain ⟨C,hC,hq⟩ := Q_two_Hc_error
  refine ⟨C*4, by positivity, ?_⟩
  intro b cl L s hL hs r
  have hk : 0 < cut b := by cases b <;> norm_num
  have hr : 0 < r := inv_pos.mpr (hk.trans_le (le_max_right ..))
  have hc : r ≤ (cut b)⁻¹ := inv_anti₀ hk (le_max_right ..)
  have he : Hc b r⁻¹ = Hc b s := by simp only [r, inv_inv, Hc, Raw.H_at_max]
  have h := hq b cl hL hr hc
  rw [he] at h
  apply h.trans (div_le_div_of_nonneg_right _ hL.le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_sq_le_four_bar b hs) hC

private lemma Q_three_bar_bounded : ∃ D ≥ (0 : ℝ), ∀ (cl : Bool) {L r : ℝ},
    1 ≤ L → 0 ≤ r → r ≤ 1/2 → Q 3 cl L r bar ≤ D := by
  obtain ⟨C, hC, hq⟩ := Q_bar_upper
  refine ⟨2+C, by positivity, ?_⟩
  intro cl L r hL hr hhalf
  have hLpos := zero_lt_one.trans_le hL
  have hw : 0 < 1-r := by linarith
  apply (hq 3 (by decide) cl hLpos hr hhalf).trans (add_le_add ?_ ?_)
  · apply (div_le_iff₀ (by positivity : 0 < 2*(1-r)^2)).2
    calc r^2 ≤ (1-r)^2 := pow_le_pow_left₀ hr (by linarith) 2
         _ ≤ _ := by linarith only [sq_nonneg (1-r)]
  · exact (div_le_iff₀ hLpos).2 (mul_le_mul_of_nonneg_left (by linarith) hC)


lemma Q_J_eq (A B : ℝ) (b cl : Bool) (L r : ℝ) :
    Q 3 cl L r (J A B b) = A*Q 3 cl L r (Hc b) - B*Q 3 cl L r bar := by
  simp only [Q, J, mul_sum, ←sum_sub_distrib]
  exact sum_congr rfl fun p _ ↦ by ring

lemma Q_three_ge_two (cl : Bool) {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1/2)
    (h : ℝ → ℝ) (hn : ∀ x, 0 ≤ h x) : Q 2 cl L r h ≤ Q 3 cl L r h := by
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hv,hv'⟩ := mem_vprime hL hp
  have hp' : 0 < 1-vprime L p := by linarith
  have hinv : ((1-vprime L p)^2)⁻¹ ≤ ((1-vprime L p)^3)⁻¹ := by
    apply inv_anti₀ (pow_pos hp' 3)
    rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (hn _)

/-- At every ordinary state whose absolute prime cap exceeds a fixed threshold,
the gain in the third-degree transfer pays both the quadrature error in the
critical degree-two transfer (at its natural scale `L`) and a signed positive
barrier. This statement is uniform over both conventions at the boundary. -/
theorem step_barrier : ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L0 > (0 : ℝ), ∃ W0 > (0 : ℝ),
    ∀ L ≥ L0, ∀ (b cl : Bool) (s : ℝ), 1 ≤ s → let r := (max s (cut b))⁻¹
      W0 ≤ L*r → bar s + L * |Q 2 cl L r (Hc (!b)) - Hc b s| ≤
        Q 3 cl L r (J A B (!b)) - J A B b s := by
  obtain ⟨K, hK, hqH⟩ := Q_two_Hc_error_shape
  obtain ⟨D, hD, hqBar⟩ := Q_three_bar_bounded
  obtain ⟨W0, hW0, hcontract⟩ := Q_bar_contraction
  obtain ⟨η, hη, T, _, hslack⟩ := compact_Hc_slack 16 (by norm_num)
  let B := 4*(K+2)
  have hB : 0 < B := by dsimp only [B]; positivity
  let A := (B*D+K+2)/η
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAη : A*η = B*D+K+2 := div_mul_cancel₀ _ hη.ne'
  refine ⟨A, hA, B, hB, max 1 (max T (A*K)), zero_lt_one.trans_le (le_max_left ..), W0, hW0, ?_⟩
  intro L hL b cl s hs r hU
  have hL1 : 1 ≤ L := (le_max_left ..).trans hL
  have hLpos := zero_lt_one.trans_le hL1
  have hTE := (le_max_right 1 (max T (A*K))).trans hL
  have hk : 0 < cut b := by cases b <;> norm_num
  have hmax := hk.trans_le (le_max_right s (cut b))
  have hr : 0 < r := inv_pos.mpr hmax
  have hrhalf : r ≤ 1/2 := (inv_anti₀ hk (le_max_right s _)).trans (by cases b <;> norm_num)
  have hbar : 0 < bar s := inv_pos.mpr (sq_pos_of_pos (by linarith : 0 < 1+s))
  have hk16 : cut b ≤ 16 := by cases b <;> norm_num
  have herr : L * |Q 2 cl L r (Hc (!b)) - Hc b s| ≤ K*bar s := by
    rw [mul_comm L]; exact (le_div_iff₀ hLpos).mp (hqH b cl hLpos hs)
  have herr' : A*(Hc b s-Q 2 cl L r (Hc (!b))) ≤ bar s := calc
    _ ≤ A * (K * bar s / L) := mul_le_mul_of_nonneg_left
      (le_trans (by rw [←abs_sub_comm]; exact le_abs_self _) (hqH b cl hLpos hs)) hA.le
    _ = (A*K/L)*bar s := by ring
    _ ≤ 1 * bar s := mul_le_mul_of_nonneg_right ((div_le_one hLpos).2 ((le_max_right T (A*K)).trans hTE)) hbar.le
    _ = _ := one_mul _
  rw [Q_J_eq, J]
  suffices hstep : (K+2)*bar s ≤ A*(Q 3 cl L r (Hc (!b)) - Q 2 cl L r (Hc (!b))) +
      B*(bar s - Q 3 cl L r bar) by linarith only [herr', herr, hstep]
  by_cases h16 : 16 ≤ s
  · have hc : r⁻¹ = s := by simp only [r,inv_inv,max_eq_left (hk16.trans h16)]
    have hrsmall : r ≤ 1/16 := by rw [one_div]; exact inv_anti₀ (by norm_num) (h16.trans (le_max_left ..))
    have hd := hcontract 3 (by decide) cl hLpos hr hrsmall hU
    rw [hc] at hd
    have hdelta : Q 2 cl L r (Hc (!b)) ≤ Q 3 cl L r (Hc (!b)) :=
      Q_three_ge_two cl hLpos hrhalf (Hc (!b)) (fun _ ↦ (Hc_pos ..).le)
    have hB' : B/4 = K+2 := by dsimp only [B]; ring
    linarith only [mul_nonneg hA.le (sub_nonneg.mpr hdelta), mul_le_mul_of_nonneg_left hd hB.le,
      congrArg (· * bar s) hB']
  · have hr16 : 1/16 ≤ r := by rw [one_div]; exact inv_anti₀ hmax (max_le (le_of_not_ge h16) hk16)
    have hdelta := (hslack L ((le_max_left T (A*K)).trans hTE) b cl r ⟨hr16,hrhalf⟩).1
    have hpay := mul_le_mul_of_nonneg_left hdelta hA.le
    rw [hAη] at hpay
    have hbar1 : bar s ≤ 1 := (inv_le_one₀ (sq_pos_of_pos (by linarith : 0 < 1+s))).2
      (one_le_pow₀ (by linarith : 1 ≤ 1+s))
    linarith only [hpay, mul_le_mul_of_nonneg_left (hqBar cl hL1 hr.le hrhalf) hB.le,
      mul_le_of_le_one_right (show 0 ≤ K+2 by linarith) hbar1, mul_nonneg hB.le hbar.le]

/-- The version with normalized auxiliary coefficient `J = K H - bar`, convenient
for the natural moving-base comparison. -/
theorem pass_bounds : ∃ K > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ c₃ > (0:ℝ), ∃ L0 > (0:ℝ), ∃ W0 > (0:ℝ),
    ∀ L ≥ L0, ∀ (b cl : Bool) (s : ℝ), 1 ≤ s → let r := (max s (cut b))⁻¹
      W0 ≤ L*r → |Q 2 cl L r (Hc (!b)) - Hc b s| ≤ C*bar s/L ∧
      c₃*bar s ≤ Q 3 cl L r (J K 1 (!b)) - J K 1 b s := by
  obtain ⟨C,hC,hq⟩ := Q_two_Hc_error_shape
  obtain ⟨A,hA,B,hB,L0,hL0,W0,hW0,hstep⟩ := step_barrier
  refine ⟨A/B,div_pos hA hB,C,hC,B⁻¹,inv_pos.mpr hB,L0,hL0,W0,hW0,?_⟩
  intro L hL b cl s hs r hU
  have hLpos := hL0.trans_le hL
  refine ⟨hq b cl hLpos hs,?_⟩
  have h := hstep L hL b cl s hs hU
  have h' : bar s ≤ Q 3 cl L r (J A B (!b)) - J A B b s :=
    (le_add_of_nonneg_right (mul_nonneg hLpos.le (abs_nonneg _))).trans h
  rw [Q_J_eq,J] at h' ⊢
  simp only [one_mul] at *; field_simp; linarith only [h']

/-- Comparison weight per unit of level, with positive `t` for the lower trial
function and negative `t` for the upper trial function. -/
def movingWeight (A B t : ℝ) (b : Bool) (L s : ℝ) : ℝ :=
  (Hc b s + (t/L)*J A B b s)/L^2

lemma movingWeight_sum_sq (A B t : ℝ) (b cl : Bool) {L r : ℝ}
    (hL : 0 < L) (hr : r ≤ 1/2) :
    (∑ p ∈ primeCut cl (L*r), (1/(p:ℝ))*movingWeight A B t (!b)
      (L*(1-vprime L p)) ((vprime L p)⁻¹-1)) * L^2 =
      Q 2 cl L r (Hc (!b)) + (t/L)*Q 3 cl L r (J A B (!b)) := by
  simp only [Q, sum_mul, mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp',_,hvr⟩ := mem_vprime hL hp
  have hw : 0 < 1-vprime L p := by linarith
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
  rw [movingWeight]; field_simp [hL.ne',hw.ne',hp0]

/-- Simultaneous strict upper and lower comparisons for actual prime children
at any moving scale `t≥1`. No upper bound on `t` is needed here. -/
theorem moving_barrier : ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ L0 > (0 : ℝ), ∃ W0 > (0 : ℝ),
    ∀ L ≥ L0, ∀ (b cl : Bool) (s t : ℝ), 1 ≤ s → 1 ≤ t → let r := (max s (cut b))⁻¹
      W0 ≤ L*r → let next := fun (u : ℝ) ↦ ∑ p ∈ primeCut cl (L*r), (1/(p : ℝ))*
        movingWeight A B u (!b) (L*(1-vprime L p)) ((vprime L p)⁻¹-1)
      movingWeight A B t b L s + t*bar s/L^3 ≤ next t ∧
      next (-t) + t*bar s/L^3 ≤ movingWeight A B (-t) b L s := by
  obtain ⟨A,hA,B,hB,L0,hL0,W0,hW0,hq⟩ := step_barrier
  refine ⟨A,hA,B,hB,L0,hL0,W0,hW0,?_⟩
  intro L hL b cl s t hs ht r hU next
  have hLpos := hL0.trans_le hL
  have hr : r ≤ 1/2 := (inv_anti₀ (by cases b <;> norm_num : 0 < cut b) (le_max_right s _)).trans (by cases b <;> norm_num)
  have h := hq L hL b cl s hs hU
  let dx := Q 2 cl L r (Hc (!b)) - Hc b s
  let dj := Q 3 cl L r (J A B (!b)) - J A B b s
  change bar s + L*|dx| ≤ dj at h
  have htpos : 0 ≤ t := by linarith
  have hpay : t * bar s + L * |dx| ≤ t * dj := by
    linarith only [mul_le_mul_of_nonneg_left h htpos,
      mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hLpos.le (abs_nonneg dx))]
  have h1 : t * bar s ≤ -L * dx + t * dj := by
    linarith only [hpay,mul_le_mul_of_nonneg_left (le_abs_self dx) hLpos.le]
  have h2 : t * bar s ≤ L * dx + t * dj := by
    linarith only [hpay,mul_le_mul_of_nonneg_left (neg_le_abs dx) hLpos.le]
  dsimp only [dx,dj] at h1 h2
  have hc (u) : next u * L^3 = L*Q 2 cl L r (Hc (!b)) + u*Q 3 cl L r (J A B (!b)) := by
    have he : next u * L^2 = _ := movingWeight_sum_sq A B u b cl hLpos hr
    rw [pow_succ,←mul_assoc,he]; field_simp
  have hbase (u) : movingWeight A B u b L s * L^3 = L*Hc b s + u*J A B b s := by
    simp only [movingWeight]; field_simp
  constructor <;> apply le_of_mul_le_mul_right _ (pow_pos hLpos 3) <;>
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hLpos.ne'),hbase,hc] <;> linarith

/-- Positivity of the upper weight, including all large shapes. -/
theorem movingWeight_upper_floor {A B t L : ℝ} (b : Bool) (s : ℝ)
    (hL : 0 < L) (hAt : A*t ≤ L) :
    B*t*bar s / L^3 ≤ movingWeight A B (-t) b L s := by
  rw [movingWeight,J]
  field_simp; nlinarith only [mul_nonneg (sub_nonneg.mpr hAt) (Hc_pos b s).le]

end Profile4
