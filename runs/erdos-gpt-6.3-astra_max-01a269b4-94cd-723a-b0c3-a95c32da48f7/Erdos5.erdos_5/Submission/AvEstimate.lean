import Submission.AvSmall
import Submission.AvLarge
import Submission.Middle

/-!
# Averaging a family of primitive tests over primes

Split at a power of the logarithm of the modulus bound. On the small side
we use the pointwise saving in the full-period second moment; on the large
side the size of the prime factors gives a saving in the first moment.
-/

open Finset Real Filter

namespace Erdos5.Av

/-- An Euler product majorant for the two moment bounds. -/
private lemma euler_sum {S : Finset (Finset ℕ)} {Y : ℕ} (hy : 1 < Y)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Y) (a : ℕ) :
    ∑ s ∈ S, (a : ℝ)^s.card / (md s : ℝ) ≤ (56 * log Y)^a := by
  have hi : S ⊆ (Sift.small Y).powerset := by
    intro s h
    obtain ⟨hp, hd⟩ := hs s h
    exact mem_powerset.mpr fun p h' => Sift.mem_small.mpr ⟨hp p h',
      (Nat.le_of_dvd hp.pos (dvd_prod_of_mem (fun q => q) h')).trans hd⟩
  have hu : ∏ p ∈ Sift.small Y, (1 + 1 / (p : ℝ)) ≤ 56 * log Y := by
    apply (mul_le_mul_iff_left₀ (Sift.den_pos Y)).mp
    refine le_trans ?_ (Sift.den_log hy).1
    rw [Sift.den, ← prod_mul_distrib]
    refine prod_le_one ?_ (fun p _ => by nlinarith [sq_nonneg (1 / (p : ℝ))])
    intro p hp
    have h : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Sift.mem_small.mp hp).1.pos
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity)))
  calc
    _ = ∑ s ∈ S, ∏ p ∈ s, (a : ℝ) / p := by
      simp only [prod_div_distrib, prod_const, md, Nat.cast_prod]
    _ ≤ ∑ s ∈ (Sift.small Y).powerset, ∏ p ∈ s, (a : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => by positivity
    _ = ∏ p ∈ Sift.small Y, (1 + (a : ℝ) / p) := (prod_one_add _).symm
    _ ≤ (∏ p ∈ Sift.small Y, (1 + 1 / (p : ℝ)))^a := by
      rw [← prod_pow]
      refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
      have h : -2 ≤ 1 / (p : ℝ) := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
      simpa only [← mul_div_assoc, mul_one] using one_add_mul_le_pow h a
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu _

private lemma energy_bound {S : Finset (Finset ℕ)} {Z b : ℕ} (hz : 1 < Z)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Z) (f : Finset ℕ → ℕ → ℝ) {T : ℝ}
    (h1 : ∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ (b : ℝ)^s.card)
    (h2 : ∀ s ∈ S, ∀ m, |f s m| * T ≤ (b : ℝ)^s.card) :
    (∑ s ∈ S, (∑ x ∈ range (md s), (f s x)^2) / (md s : ℝ)) * T ≤
      (56 * log Z)^(b^2) := by
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (euler_sum hz hs (b^2))
  intro s h
  rw [div_mul_eq_mul_div, Nat.cast_pow, ← pow_mul, mul_comm 2, pow_mul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ = ∑ x ∈ range (md s), |f s x| * (|f s x| * T) := by
      simp_rw [sum_mul, ← mul_assoc, ← sq, sq_abs]
    _ ≤ ∑ x ∈ range (md s), |f s x| * (b : ℝ)^s.card :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 s h x) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, sq]
      exact mul_le_mul_of_nonneg_right (h1 s h) (by positivity)

private lemma small_family {S : Finset (Finset ℕ)} {Q Z b : ℕ} {δ T : ℝ}
    (hz : 6 ≤ Z) (hzq : Z ≤ Q) (ht : 0 < T) (hδ : 0 ≤ δ)
    (hnum : 1000000000 * log Z * (56 * log Z)^(b^2) ≤ δ^2 * T)
    (hpi : (↑(((Ioc (Q^150) (Q^200)).filter Nat.Prime).card) : ℝ) ≤ 4 * (Q:ℝ)^200 / log Q)
    (hs : ∀ s ∈ S, Primes s ∧ md s ≤ Z) (f : Finset ℕ → ℕ → ℝ)
    (hf : ∀ s ∈ S, Test s (f s))
    (h1 : ∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ (b:ℝ)^s.card)
    (h2 : ∀ s ∈ S, ∀ m, |f s m| * T ≤ (b:ℝ)^s.card) :
    |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p| ≤
      δ * (Q:ℝ)^200 := by
  let E := ∑ s ∈ S, (∑ x ∈ range (md s), (f s x)^2) / (md s : ℝ)
  have he : E * T ≤ (56 * log Z)^(b^2) := energy_bound (by omega) hs f h1 h2
  have hl := log_natCast_nonneg Z
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  refine (small_est hz hzq hs f (fun s h => (hf s h).center) hpi).trans ?_
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    _ = ((Q:ℝ)^200)^2 * (1000000000 * log Z * (E * T)) := by unfold E; ring
    _ ≤ ((Q:ℝ)^200)^2 * (1000000000 * log Z * (56 * log Z)^(b^2)) := by gcongr
    _ ≤ ((Q:ℝ)^200)^2 * (δ^2 * T) := mul_le_mul_of_nonneg_left hnum (sq_nonneg _)
    _ = _ := by ring

/-- Both factors on the left of the cross-multiplied inequality are at most
`sqrt (md s)`. -/
private lemma large_size {s : Finset ℕ} {L b : ℕ} (hl : 0 < L)
    (hs : ∀ p ∈ s, b^2 ≤ p) (hd : L^(2*b+20) ≤ md s) :
    (b:ℝ)^s.card ≤ 1 / (L:ℝ)^(b+10) * md s := by
  have hb : (b^s.card)^2 ≤ md s := by
    rw [← pow_mul, mul_comm s.card, pow_mul, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hs
  have hl' : (L^(b+10))^2 ≤ md s := by
    rw [← pow_mul, show (b+10)*2 = 2*b+20 by omega]
    exact hd
  have h : b^s.card * L^(b+10) ≤ md s := by
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    rw [mul_pow, sq (md s)]
    exact Nat.mul_le_mul hb hl'
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast h

private lemma prime_bound : ∀ᶠ Q : ℕ in atTop,
    (↑(((Ioc (Q^150) (Q^200)).filter Nat.Prime).card) : ℝ) ≤ 4 * (Q:ℝ)^200 / log Q := by
  filter_upwards [(tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually Sift.small_bound,
    eventually_gt_atTop 1] with Q h hq
  have hi : (Ioc (Q^150) (Q^200)).filter Nat.Prime ⊆ Sift.small (Q^200) := fun p hp =>
    Sift.mem_small.mpr ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans (h.trans ?_)
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  have hl : 0 < log Q := log_pos (Nat.one_lt_cast.mpr hq)
  exact div_le_div_of_nonneg_left (by positivity) hl (by linarith)

private lemma dyadic_size {Q L : ℕ} (hq : 2 ≤ Q) (hl : log Q ≤ L) :
    Q^200 ≤ 2^(400*L) := by
  have hq' : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  suffices (Q : ℝ)^200 ≤ 2^(400*L) by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  have h : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)]

private lemma log_top : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma ceil_sq {x : ℝ} (hx : 2 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x^2 := by
  refine (Nat.ceil_lt_add_one (show 0 ≤ x by linarith)).le.trans ?_
  nlinarith

private lemma log_cutoff (n : ℕ) : ∀ᶠ Q : ℕ in atTop, ⌈log Q⌉₊^n ≤ Q := by
  have he := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_pow_log_id_atTop (n := 2*n)).def (by norm_num : (0 : ℝ) < 1))
  filter_upwards [he, log_top.eventually_ge_atTop 2] with Q h hq
  have hn := log_natCast_nonneg Q
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn (2*n)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q), one_mul] at h
  rw [pow_mul] at h
  have : (⌈log Q⌉₊:ℝ)^n ≤ Q := (pow_le_pow_left₀ (by positivity) (ceil_sq hq) _).trans h
  exact_mod_cast this

/-- The extra factor `log Z` in the small-modulus estimate still leaves two
powers of `log (log Q)` to spare. -/
private lemma small_error (a n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, let Z := ⌈log Q⌉₊^n
      1000000000 * log Z * (56 * log Z)^a ≤ δ^2 * (log (log Q))^(a+3) := by
  let k := (n : ℝ) * 2
  have hc : Tendsto (fun Q : ℕ => δ^2 * (log (log Q))^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp log_top)).const_mul_atTop
      (sq_pos_of_pos hd)
  filter_upwards [log_top.eventually_ge_atTop 2,
    hc.eventually_ge_atTop (1000000000 * k * (56*k)^a)] with Q hq h
  let L := ⌈log Q⌉₊
  let Z := L^n
  have hl : (0 : ℝ) < L := lt_of_lt_of_le (by linarith : 0 < log Q) (Nat.le_ceil _)
  have hz : log Z ≤ k * log (log Q) := by
    have h' := log_le_log hl (ceil_sq hq)
    rw [log_pow, Nat.cast_ofNat] at h'
    unfold Z k
    rw [Nat.cast_pow, log_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
  have ht := log_pos (by linarith : 1 < log Q)
  have hz0 := log_natCast_nonneg Z
  change 1000000000 * log Z * (56 * log Z)^a ≤ _
  calc
    _ ≤ 1000000000 * (k * log (log Q)) * (56 * (k * log (log Q)))^a := by gcongr
    _ = 1000000000 * k * (56*k)^a * (log (log Q))^(a+1) := by
      rw [← mul_assoc 56, mul_pow (56*k), pow_succ]; ring
    _ ≤ δ^2 * (log (log Q))^2 * (log (log Q))^(a+1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- With `J = l^(b+5)` the first term saves three powers of `l` after the
logarithmic losses. The second term can be bounded using `l^(b+2) ≤ Q`. -/
private lemma large_error (b : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, ∀ l : ℝ, log Q ≤ l → l^(b+2) ≤ Q →
      100 * (400*l+1) * (Q:ℝ)^200 * (200 * log Q) *
        (10 * (1/l^(b+10)) * l^(b+5) + (56 * log Q)^b / l^(b+5)) +
      200 * (Q:ℝ)^151 * (56 * log Q)^b * (1 + 200 * log Q)^2 ≤ δ * (Q:ℝ)^200 := by
  have hm : Tendsto (fun Q : ℕ => δ / 2 * (log Q)^3) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp log_top).const_mul_atTop (half_pos hd)
  have hr : Tendsto (fun Q : ℕ => δ / 2 * (Q:ℝ)^48) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 48 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hd)
  filter_upwards [log_top.eventually_ge_atTop 1,
    hm.eventually_ge_atTop (100 * 401 * 200 * (10 + 56^b)),
    hr.eventually_ge_atTop (200 * 56^b * 201^2)] with Q hq hmain hrest
  intro l ht hl
  have ht0 := log_natCast_nonneg Q
  have hl0 : 0 < l := by linarith
  have hu : 10 * (1/l^(b+10)) * l^(b+5) + (56 * log Q)^b / l^(b+5) ≤ (10 + 56^b)/l^5 := by
    calc
      _ ≤ 10 * (1/l^(b+10)) * l^(b+5) + (56*l)^b / l^(b+5) := by gcongr
      _ = _ := by rw [pow_add l b 10, pow_add l b 5, mul_pow]; field_simp
  rw [show δ * (Q:ℝ)^200 = δ/2 * (Q:ℝ)^200 + δ/2 * (Q:ℝ)^200 by ring]
  refine add_le_add ?_ ?_
  · have h : 400*l+1 ≤ 401*l := by linarith
    calc
      _ ≤ 100 * (401*l) * (Q:ℝ)^200 * (200*l) * ((10 + 56^b)/l^5) := by gcongr
      _ = 100 * 401 * 200 * (10 + 56^b) / l^3 * (Q:ℝ)^200 := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
        exact hmain.trans (by gcongr)
  · have h : 1 + 200 * log Q ≤ 201*l := by linarith
    calc
      _ ≤ 200 * (Q:ℝ)^151 * (56*l)^b * (201*l)^2 := by gcongr
      _ = 200 * 56^b * 201^2 * l^(b+2) * (Q:ℝ)^151 := by rw [mul_pow 56, pow_add]; ring
      _ ≤ δ / 2 * (Q:ℝ)^48 * Q * (Q:ℝ)^151 := by gcongr
      _ = _ := by ring

theorem estimate {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ S : Finset (Finset ℕ), ∀ f : Finset ℕ → ℕ → ℝ,
    (∀ s ∈ S, Primes s ∧ s.Nonempty ∧ md s ≤ Q ∧ ∀ p ∈ s, b^2 ≤ p) →
    (∀ s ∈ S, Test s (f s)) →
    (∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ (b:ℝ)^s.card) →
    (∀ s ∈ S, ∀ m, |f s m| * (log (log Q))^(b^2+3) ≤ (b:ℝ)^s.card) →
    |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p| ≤ ε * (Q:ℝ)^200 := by
  filter_upwards [prime_bound, log_cutoff (2*b+20), log_top.eventually_ge_atTop 6,
    small_error (b^2) (2*b+20) (half_pos he), large_error b (half_pos he)] with Q hpi hzq hlog hsm hla
  intro S f hs hf h1 h2
  let L := ⌈log Q⌉₊
  let Z := L^(2*b+20)
  let J := L^(b+5)
  change Z ≤ Q at hzq
  have hL : log Q ≤ (L : ℝ) := Nat.le_ceil _
  have hL6 : 6 ≤ L := by exact_mod_cast (hlog.trans hL)
  have hL1 : 1 ≤ L := by omega
  have hz : 6 ≤ Z := hL6.trans (Nat.le_self_pow (by omega) _)
  have hq : 2 ≤ Q := by omega
  have hj : 1 ≤ J := one_le_pow₀ hL1
  have hjq : J ≤ Q^20 := calc
    J ≤ Z := pow_le_pow_right₀ hL1 (by omega)
    _ ≤ Q^20 := hzq.trans (Nat.le_self_pow (by decide) _)
  have hlq : L^(b+2) ≤ Q := (pow_le_pow_right₀ hL1 (by omega : b+2 ≤ 2*b+20)).trans hzq
  let U := S.filter fun s => md s ≤ Z
  let V := S.filter fun s => ¬ md s ≤ Z
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have hsmall : |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ U, f s p| ≤
      ε/2 * (Q:ℝ)^200 := by
    have ht := log_pos (show 1 < log Q by linarith)
    exact small_family (b := b) (T := (log (log Q))^(b^2+3)) hz hzq (pow_pos ht _)
      (half_pos he).le hsm hpi (fun s h => ⟨(hs s (hu h)).1, (mem_filter.mp h).2⟩) f
      (fun s h => hf s (hu h)) (fun s h => h1 s (hu h)) (fun s h => h2 s (hu h))
  have hlarge : |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ V, f s p| ≤
      ε/2 * (Q:ℝ)^200 := by
    have hq0 := log_natCast_nonneg Q
    have hs' (s) (h : s ∈ V) : Primes s ∧ s.Nonempty ∧ md s ≤ Q := by
      obtain ⟨hp, hn, hd, _⟩ := hs s (hv h)
      exact ⟨hp, hn, hd⟩
    refine (large_est hq hj hjq (dyadic_size hq hL) hs' f (fun s h => hf s (hv h))
      (A := 1/(L:ℝ)^(b+10)) (C := (56 * log Q)^b) (by positivity) (by positivity) ?_ ?_).trans ?_
    · intro s h
      exact (h1 s (hv h)).trans (large_size hL1 (hs s (hv h)).2.2.2 (le_of_not_ge (mem_filter.mp h).2))
    · refine le_trans (sum_le_sum ?_) (euler_sum hq (fun s h => ⟨(hs' s h).1, (hs' s h).2.2⟩) b)
      exact fun s h => div_le_div_of_nonneg_right (h1 s (hv h)) (Nat.cast_nonneg _)
    · unfold J
      push_cast
      exact hla L hL (by exact_mod_cast hlq)
  have split (p : ℕ) : (∑ s ∈ S, f s p) = (∑ s ∈ U, f s p) + ∑ s ∈ V, f s p :=
    (sum_filter_add_sum_filter_not S (fun s => md s ≤ Z) (fun s => f s p)).symm
  simp_rw [split, mul_add]
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add hsmall hlarge).trans_eq ?_)
  ring

end Erdos5.Av
