import Submission.MDBins
import Submission.Primes

/-!
# The coefficient error of the binned prime average

Each prime now tests membership in a slightly shifted dyadic interval. All such
intervals are contained in `(N,4N]`, and they agree with `(N,2N]` outside two
short strips. This allows a single variance estimate for the whole error.
-/

noncomputable section
namespace ET.MD
open Finset Real

private lemma width {L : ℝ} (hL : 2 ≤ L) : exp (1 / L^16) ≤ 1 + 1/L := by
  have h₁ : 1 ≤ L := by linarith
  have h : 0 < 1 + 1/L := by positivity
  have hp : L + 1 ≤ L^16 :=
    le_trans (show L + 1 ≤ L^2 by nlinarith) (pow_le_pow_right₀ h₁ (by decide))
  apply (le_log_iff_exp_le h).mp
  refine le_trans ?_ (one_sub_inv_le_log_of_pos h)
  calc
    _ ≤ 1 / (L + 1) := one_div_le_one_div_of_le (by positivity) hp
    _ = _ := by field_simp; ring

private def shift (L N : ℝ) (p : ℕ) := (p:ℝ) * (N / base L p)

private lemma shift_bounds {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) {p : ℕ} (hp : p ∈ band L) :
    N ≤ shift L N p ∧ shift L N p ≤ N + N/L := by
  have hP := base_pos L p
  have h := base_bounds (by linarith : 0 < L) hp
  have h' : 0 ≤ N / base L p := by positivity
  constructor
  · exact (mul_div_cancel₀ N hP.ne').symm.le.trans (mul_le_mul_of_nonneg_right h.1 h')
  · calc
      _ ≤ base L p * exp (1 / L^16) * (N / base L p) := mul_le_mul_of_nonneg_right h.2 h'
      _ = exp (1 / L^16) * N := by
        rw [mul_comm (base L p), mul_assoc, mul_div_cancel₀ _ hP.ne']
      _ ≤ (1 + 1/L) * N := mul_le_mul_of_nonneg_right (width hL) hN
      _ = _ := by ring

private lemma dyad_sub {N X : ℝ} (hN : 0 ≤ N) (h₁ : N ≤ X) (h₂ : X ≤ 2*N) :
    dyad X ⊆ box N (4*N) := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_dyad (hN.trans h₁)).mp hn
  exact (mem_box hN).mpr ⟨h₁.trans_lt hl, by linarith⟩

/-- Count the prime divisors retained in the shifted intervals. -/
private def tally (L N : ℝ) (n : ℕ) :=
  ∑ p ∈ band L, if p ∣ n ∧ n ∈ dyad (shift L N p) then (1:ℝ) else 0

private lemma part_eq {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) (F : ℕ → ℂ) (t : ℤ)
    {p : ℕ} (hp : p ∈ band L) :
    part L N F t p = ∑ n ∈ box N (4*N),
      if p ∣ n ∧ n ∈ dyad (shift L N p) then F n * chi t n else 0 := by
  have hp₀ := (mem_band.mp hp).2.pos
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp₀
  have hP := div_nonneg hN (base_pos L p).le
  have hiff (m : ℕ) : m ∈ dyad (N / base L p) ↔ p * m ∈ dyad (shift L N p) := by
    rw [shift, mem_dyad hP, mem_dyad (mul_nonneg hp'.le hP), Nat.cast_mul,
      mul_lt_mul_iff_right₀ hp', mul_left_comm (2:ℝ) (p:ℝ), mul_le_mul_iff_right₀ hp']
  obtain ⟨ha, hb⟩ := shift_bounds hL hN hp
  have hsub := dyad_sub hN ha (by linarith [div_le_self hN (show 1 ≤ L by linarith)])
  rw [← sum_filter]
  refine sum_bij (fun m _ ↦ p*m) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp₀ h)
    ?_ (fun _ _ ↦ rfl)
  · intro m hm
    have h := (hiff m).mp hm
    exact mem_filter.mpr ⟨hsub h, dvd_mul_right _ _, h⟩
  · intro n hn
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := mem_filter.mp hn
    exact ⟨m, (hiff m).mpr hm, rfl⟩

private lemma tally_dp {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) (F : ℕ → ℂ) (t : ℤ) :
    dp (box N (4*N)) (fun n ↦ (tally L N n : ℂ) * F n) t =
      ∑ p ∈ band L, part L N F t p := by
  simp only [dp, tally, Complex.ofReal_sum, sum_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ hp ↦ (part_eq hL hN F t hp).symm

/-- The target times the mass, minus the shifted prime average, coefficientwise. -/
def err (L N : ℝ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((if n ∈ dyad N then mass (band L) else 0) - tally L N n : ℝ) : ℂ) * F n

lemma factor_identity {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) (F : ℕ → ℂ) (t : ℤ) :
    (mass (band L):ℂ) * scaled N (dyad N) F t = scaled N (box N (4*N)) (err L N F) t +
      (∑ p ∈ band L, part L N F t p) / (N:ℂ) := by
  have hsub : dyad N ⊆ box N (4*N) := dyad_sub hN le_rfl (by linarith)
  rw [scaled, scaled, mul_div, ← add_div, ← tally_dp hL hN]
  refine congrArg (· / (N:ℂ)) ?_
  rw [dp, dp, dp, mul_sum, ← sum_add_distrib]
  have hr (n : ℕ) : err L N F n * chi t n + (tally L N n:ℂ) * F n * chi t n =
      if n ∈ dyad N then (mass (band L):ℂ) * (F n * chi t n) else 0 := by
    rw [err, Complex.ofReal_sub, sub_mul, sub_mul, sub_add_cancel, mul_assoc]
    split <;> simp
  simp_rw [hr]
  rw [sum_ite_mem, inter_eq_right.mpr hsub]

/-- Only these two boundary strips can see the shift. -/
private def strips (L N : ℝ) := box N (N + N/L) ∪ box (2*N) (2*N + 2*(N/L))

private lemma tally_eq {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) {n : ℕ} (hn : n ∉ strips L N) :
    tally L N n = if n ∈ dyad N then hits (band L) n else 0 := by
  have hiff (p : ℕ) (hp : p ∈ band L) : n ∈ dyad (shift L N p) ↔ n ∈ dyad N := by
    obtain ⟨ha, hb⟩ := shift_bounds hL hN hp
    rw [mem_dyad (hN.trans ha), mem_dyad hN]
    constructor
    · rintro ⟨hl, hu⟩
      refine ⟨ha.trans_lt hl, le_of_not_gt fun h ↦ hn (mem_union.mpr (.inr ?_))⟩
      exact (mem_box (by positivity)).mpr ⟨h, by linarith only [hu, hb]⟩
    · rintro ⟨hl, hu⟩
      refine ⟨lt_of_not_ge fun h ↦ hn (mem_union.mpr (.inl ?_)), by linarith only [hu, ha]⟩
      exact (mem_box hN).mpr ⟨hl, h.trans hb⟩
  by_cases h : n ∈ dyad N
  · rw [if_pos h, hits, tally]
    exact sum_congr rfl fun p hp ↦ by simp only [hiff p hp, h, and_true]
  · rw [if_neg h, tally]
    exact sum_eq_zero fun p hp ↦ by simp [hiff p hp, h]

private lemma tally_bounds (L N : ℝ) (n : ℕ) :
    0 ≤ tally L N n ∧ tally L N n ≤ hits (band L) n := by
  refine ⟨sum_nonneg fun _ _ ↦ by split <;> simp, sum_le_sum fun p _ ↦ ?_⟩
  by_cases h : p ∣ n
  · simp only [h, true_and, if_true]
    split <;> simp
  · simp [h]

private lemma edge_error {a x y H : ℝ} (ha : 0 ≤ a) (haH : a ≤ H) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (a - x)^2 ≤ 2*(y-H)^2 + 2*H^2 := by
  have hb : |a-x| ≤ |y-H| + H := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [abs_nonneg (y-H)], by linarith [le_abs_self (y-H)]⟩
  calc
    _ = |a-x|^2 := (sq_abs _).symm
    _ ≤ (|y-H| + H)^2 := pow_le_pow_left₀ (abs_nonneg _) hb _
    _ ≤ _ := by
      have h := sq_nonneg (|y-H| - H)
      rw [sub_sq, sq_abs] at h
      rw [add_sq, sq_abs]
      linarith only [h]

private lemma err_bound {L N : ℝ} (hL : 2 ≤ L) (hN : 0 ≤ N) {F : ℕ → ℂ}
    (hF : ∀ n, ‖F n‖ ≤ 1) (n : ℕ) : ‖err L N F n‖^2 ≤
      2*(hits (band L) n - mass (band L))^2 + (if n ∈ strips L N then 2*mass (band L)^2 else 0) := by
  rw [err, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hF n))).trans ?_
  by_cases hn : n ∈ strips L N
  · rw [if_pos hn]
    obtain ⟨hx, hxy⟩ := tally_bounds L N n
    refine edge_error ?_ ?_ hx hxy <;> split
    exacts [EP.mass_nonneg _, le_rfl, le_rfl, EP.mass_nonneg _]
  · rw [if_neg hn, add_zero, tally_eq hL hN hn]
    split
    · linarith only [sq_nonneg (hits (band L) n - mass (band L))]
    · rw [sub_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity

private lemma box_card {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    ((box x (x + d)).card:ℝ) ≤ d + 1 := by
  rw [box, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (le_add_of_nonneg_right hd))]
  linarith only [Nat.floor_le (add_nonneg hx hd), Nat.lt_floor_add_one x]

private lemma strips_card {L N : ℝ} (hL : 0 < L) (hN : L ≤ N) :
    ((strips L N).card:ℝ) ≤ 5*(N/L) := by
  have hN₀ := hL.trans_le hN
  have hw : 0 ≤ N/L := by positivity
  unfold strips
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (box_card hN₀.le hw) (box_card (by positivity) (by positivity))).trans ?_
  linarith only [(one_le_div hL).mpr hN]

lemma le_scale {L N : ℝ} (hL : 2 ≤ L) (hN : exp (L^3) ≤ N) : L ≤ N := by
  have h : L ≤ L^3 := le_self_pow₀ (by linarith) (by decide)
  linarith only [h, add_one_le_exp (L^3), hN]

private lemma band_card_sq {L N : ℝ} (hL : 2 ≤ L) (hN : exp (L^3) ≤ N) :
    ((band L).card:ℝ)^2 ≤ N := by
  have hc : (band L).card ≤ ⌊exp (L^2)⌋₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [box, Nat.card_Ioc]
    exact Nat.sub_le _ _
  calc
    _ ≤ (exp (L^2))^2 := pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)) _
    _ = exp (2*L^2) := by rw [sq, ← exp_add, two_mul]
    _ ≤ exp (L^3) := exp_le_exp.mpr (by
      rw [pow_succ' L 2]; exact mul_le_mul_of_nonneg_right hL (sq_nonneg _))
    _ ≤ _ := hN

private lemma variance {L N : ℝ} (hL : 2 ≤ L) (hN : exp (L^3) ≤ N) (hm : 1 ≤ mass (band L)) :
    (∑ n ∈ box N (4*N), (hits (band L) n - mass (band L))^2) ≤ 8*N*mass (band L) := by
  have hN₀ := (exp_pos _).le.trans hN
  have hs : box N (4*N) ⊆ box 0 (4*N) := by
    intro n hn
    obtain ⟨hl, hu⟩ := (mem_box hN₀).mp hn
    exact (mem_box le_rfl).mpr ⟨hN₀.trans_lt hl, hu⟩
  have hv := hits_variance (band L) (fun _ hp ↦ (mem_band.mp hp).2) (4*N) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _)).trans (hv.trans ?_)
  linarith only [band_card_sq hL hN, le_mul_of_one_le_right hN₀ hm]

/-- Variance and the total size of the strips control the error, with no loss
from the number of bins. -/
lemma error_sq {L N : ℝ} (hL : 2 ≤ L) (hN : exp (L^3) ≤ N) (hm : 1 ≤ mass (band L))
    (hm' : mass (band L) ≤ 2*L) {F : ℕ → ℂ} (hF : ∀ n, ‖F n‖ ≤ 1) :
    (∑ n ∈ box N (4*N), ‖err L N F n‖^2) ≤ 36*N*mass (band L) := by
  have hL₀ : 0 < L := by linarith
  have hN₀ := (exp_pos _).trans_le hN
  have hs : ((box N (4*N) ∩ strips L N).card:ℝ) ≤ 5*(N/L) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (strips_card hL₀ (le_scale hL hN))
  have he : ((box N (4*N) ∩ strips L N).card:ℝ) * (2*mass (band L)^2) ≤ 20*N*mass (band L) := by
    calc
      _ ≤ 5*(N/L) * (2*mass (band L)^2) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 10*(N/L)*mass (band L)*mass (band L) := by ring
      _ ≤ 10*(N/L)*mass (band L)*(2*L) := mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = _ := by field_simp; ring
  refine (sum_le_sum fun n _ ↦ err_bound hL hN₀.le hF n).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul]
  linarith only [he, variance hL hN hm]

end ET.MD
