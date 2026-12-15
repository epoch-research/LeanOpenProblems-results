import Submission.PtBase

/-! # Moments of singular factors and the cost of removing primes from the extra sieve -/

open Finset Real
namespace Erdos5.Av

private lemma singDen_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (Nat.one_lt_cast.mpr hp.one_lt))

private lemma singTerm_eq {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  field_simp
  ring

theorem sing_pos (n : ℕ) : 0 < sing n :=
  prod_pos fun _ hp => inv_pos.mpr (singDen_pos (Nat.prime_of_mem_primeFactors hp))

private lemma singTerm_pow (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime →
    (1 - 1 / (p : ℝ))⁻¹ ^ m ≤ 1 + C / p := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 + 2*C, by positivity, fun p hp => ?_⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hf : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 2 / (p : ℝ) := by
      rw [singTerm_eq hp, add_le_add_iff_left]
      field_simp
      linarith
    rw [pow_succ]
    refine (mul_le_mul (h p hp) hf (inv_pos.mpr (singDen_pos hp)).le (by positivity)).trans ?_
    field_simp
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hp2)]

-- Each subset contributes only at multiples of the product of its primes.
private lemma subset_count (L : ℕ) (A : Finset ℕ) :
    (#{h ∈ Icc 1 L | A ⊆ h.primeFactors} : ℝ) ≤ L / (∏ p ∈ A, (p : ℝ)) := by
  rw [← Nat.cast_prod]
  refine le_trans ?_ Nat.cast_div_le
  apply Nat.cast_le.mpr
  rw [← Nat.card_multiples']
  apply card_le_card
  intro h hh
  obtain ⟨hh, hA⟩ := mem_filter.mp hh
  obtain ⟨h1, hL⟩ := mem_Icc.mp hh
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hL), Nat.ne_of_gt h1,
    (prod_dvd_prod_of_subset _ _ (fun p => p) hA).trans h.prod_primeFactors_dvd⟩

private lemma sing_pow_sum_le (m L : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ p : ℕ, p.Prime → (1 - 1 / (p : ℝ))⁻¹ ^ m ≤ 1 + C / p) :
    ∑ h ∈ Icc 1 L, sing h ^ m ≤ L * ∏ p ∈ Icc 1 L, (1 + C / (p : ℝ) ^ 2) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 L, ∑ A ∈ h.primeFactors.powerset, ∏ p ∈ A, C / p := by
      refine sum_le_sum fun h _ => ?_
      rw [sing, ← prod_pow, ← prod_one_add]
      refine prod_le_prod ?_ (fun p hp => hf p (Nat.prime_of_mem_primeFactors hp))
      exact fun p hp => pow_nonneg (inv_pos.mpr (singDen_pos (Nat.prime_of_mem_primeFactors hp))).le _
    _ = ∑ A ∈ (Icc 1 L).powerset, ∑ h ∈ Icc 1 L with A ⊆ h.primeFactors,
        ∏ p ∈ A, C / p := by
      refine sum_comm' ?_
      intro h A
      simp only [mem_powerset, mem_filter, iff_self_and]
      rintro ⟨hh, hA⟩
      exact hA.trans fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hh).2⟩
    _ ≤ _ := by
      rw [prod_one_add, mul_sum]
      refine sum_le_sum fun A _ => ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (subset_count L A) (by positivity)).trans_eq ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, ← prod_div_distrib]
      simp_rw [div_div, sq]

/-- Every fixed moment of `sing` has bounded mean on initial intervals. -/
private lemma sing_moment (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ,
    (∑ h ∈ Icc 1 L, sing h ^ m) ≤ K * L := by
  obtain ⟨C, hC, hf⟩ := singTerm_pow m
  have hs : Summable (fun n : ℕ => C / (n : ℝ) ^ 2) := by
    simpa only [← mul_div_assoc, mul_one] using
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  refine ⟨exp (∑' n : ℕ, C / (n : ℝ) ^ 2), exp_pos _, fun L => ?_⟩
  rw [mul_comm]
  refine (sing_pow_sum_le m L hC hf).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (exp_monotone (hs.sum_le_tsum (Icc 1 L) (fun _ _ => by positivity)))
  rw [exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  rw [add_comm]
  exact add_one_le_exp _

-- Bound every factor by the largest, then retain its power in the sum.
private lemma star_le (k : ℕ) (W : ℕ → ℕ) (t h : ℕ) :
    star k W t h ≤ sing h ^ (k+1) +
      ∑ i : Fin k, sing (Nat.dist h (W i.val * t)) ^ (k+1) := by
  let d := Fin.cons (α := fun _ : Fin (k+1) => ℕ) h (fun i => Nat.dist h (W i.val * t))
  let f (i : Fin (k+1)) := sing (d i)
  have hf (i) : 0 ≤ f i := (sing_pos _).le
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ f univ_nonempty
  have hb : ∏ j, f j ≤ ∑ j, f j ^ (k+1) := calc
    _ ≤ ∏ _j : Fin (k+1), f i := prod_le_prod (fun j _ => hf j) hmax
    _ = f i ^ (k+1) := by simp
    _ ≤ _ := single_le_sum (fun j _ => pow_nonneg (hf j) _) hi
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ] at hb
  simpa only [star, f, d, Fin.cons_zero, Fin.cons_succ] using hb

-- On each side of the marked position the distance map is injective.
private lemma sum_dist_le {S : Finset ℕ} {a L : ℕ} (ha : a ≤ L)
    (hS : ∀ h ∈ S, h ≤ L ∧ h ≠ a) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ h ∈ S, f (Nat.dist h a)) ≤ 2 * ∑ n ∈ Icc 1 L, f n := by
  let d (h : ℕ) := Nat.dist h a
  have half {T : Finset ℕ} (hs : T ⊆ S) (hi : Set.InjOn d T) :
      ∑ h ∈ T, f (d h) ≤ ∑ n ∈ Icc 1 L, f n := by
    rw [← sum_image hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
    intro n hn
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    obtain ⟨hL, hne⟩ := hS h (hs hh)
    rw [mem_Icc]
    unfold d Nat.dist
    omega
  rw [← sum_filter_add_sum_filter_not S (· ≤ a), two_mul]
  refine add_le_add (half (filter_subset _ _) ?_) (half (filter_subset _ _) ?_)
  all_goals
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    unfold d Nat.dist at he
    omega

theorem star_sum (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℕ → ℕ) (t L : ℕ),
    (∀ i : Fin k, W i.val * t ≤ L) → ∑ h ∈ skips k W t L, star k W t h ≤ C * L := by
  obtain ⟨K, hK, hsum⟩ := sing_moment (k+1)
  refine ⟨(1 + 2*(k:ℝ)) * K, by positivity, fun W t L hw => ?_⟩
  have hn (n) : 0 ≤ sing n ^ (k+1) := pow_nonneg (sing_pos n).le _
  calc
    _ ≤ ∑ h ∈ skips k W t L, (sing h ^ (k+1) +
        ∑ i : Fin k, sing (Nat.dist h (W i.val * t)) ^ (k+1)) :=
      sum_le_sum fun h _ => star_le k W t h
    _ ≤ K * L + ∑ _i : Fin k, 2 * (K * L) := by
      rw [sum_add_distrib, sum_comm]
      refine add_le_add (le_trans ?_ (hsum L)) (sum_le_sum fun i _ => ?_)
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hn n)
      · refine (sum_dist_le (S := skips k W t L) (hw i) ?_ _ hn).trans
          (mul_le_mul_of_nonneg_left (hsum L) (by norm_num))
        intro h hh
        obtain ⟨hh, hne⟩ := mem_filter.mp hh
        exact ⟨(mem_Icc.mp hh).2, hne i⟩
    _ = _ := by simp [nsmul_eq_mul]; ring

private lemma fullY_eq_inv {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    fullY P = ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ :=
  prod_congr rfl fun p hp => (singTerm_eq (hP p hp)).symm

private lemma zone_full {w z l : ℕ} (hw : 2 ≤ w) (hz : w ≤ z) :
    log z * Sift.den w ≤ fullY (zone w z l) := by
  let u := z^(2^l)
  have hzu : z ≤ u := Nat.le_self_pow (by positivity) z
  have hwu := hz.trans hzu
  have hs : Sift.small w ⊆ Sift.small u := fun p hp => Sift.mem_small.mpr
    ⟨(Sift.mem_small.mp hp).1, (Sift.mem_small.mp hp).2.trans hwu⟩
  have hp (p) (h : p ∈ zone w z l) : p.Prime := (Sift.mem_small.mp (mem_sdiff.mp h).1).1
  let D := ∏ p ∈ zone w z l, (1 - 1 / (p : ℝ))
  have hD : 0 < D := prod_pos fun p h => singDen_pos (hp p h)
  have he : D * Sift.den w = Sift.den u := prod_sdiff hs
  rw [fullY_eq_inv hp, prod_inv_distrib, ← one_div, le_div_iff₀ hD,
    mul_assoc, mul_comm (Sift.den w), he]
  have hlog : log z ≤ log u := log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hzu)
  exact (mul_le_mul_of_nonneg_right hlog (Sift.den_pos u).le).trans
    (Sift.den_log (show 1 < u from hw.trans hwu)).2

private lemma one_le_singTerm {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ :=
  (one_le_inv₀ (singDen_pos hp)).mpr (sub_le_self _ (by positivity))

/-- Charging a prime to every distance divisible by it can only increase the product. -/
private lemma covered_prod {k : ℕ} (d : Fin k → ℕ) {P : Finset ℕ}
    (hc : ∀ p ∈ P, ∃ i, p ∈ (d i).primeFactors) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) ≤ ∏ i, sing (d i) := by
  let a (i : Fin k) (p : ℕ) := if p ∈ (d i).primeFactors then (1 - 1 / (p : ℝ))⁻¹ else 1
  have ha (i p) : 1 ≤ a i p := by
    unfold a
    split_ifs with hp
    · exact one_le_singTerm (Nat.prime_of_mem_primeFactors hp)
    · exact le_rfl
  calc
    _ ≤ ∏ p ∈ P, ∏ i, a i p := by
      refine prod_le_prod ?_ ?_
      · intro p hp
        obtain ⟨i, hi⟩ := hc p hp
        exact zero_le_one.trans (one_le_singTerm (Nat.prime_of_mem_primeFactors hi))
      intro p hp
      obtain ⟨i, hi⟩ := hc p hp
      calc
        _ = ∏ j ∈ ({i} : Finset (Fin k)), a j p := by simp only [prod_singleton, a, if_pos hi]
        _ ≤ _ := prod_le_prod_of_subset_of_one_le (subset_univ _)
          (fun j _ => zero_le_one.trans (ha j p)) (fun j _ _ => ha j p)
    _ ≤ _ := by
      rw [prod_comm]
      refine prod_le_prod (fun i _ => zero_le_one.trans (one_le_prod fun p _ => ha i p)) ?_
      intro i _
      unfold a sing
      rw [prod_ite_mem]
      refine prod_le_prod_of_subset_of_one_le inter_subset_right ?_ ?_
      · intro p hp
        exact zero_le_one.trans (one_le_singTerm (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2))
      · exact fun p hp _ => one_le_singTerm (Nat.prime_of_mem_primeFactors hp)

private lemma fullY_fresh {P : Finset ℕ} {k t h : ℕ} {W : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hh : ∀ i : Fin k, h ≠ W i.val * t) :
    fullY P ≤ fullY (fresh P k W t h) * ∏ i : Fin k, sing (Nat.dist h (W i.val * t)) := by
  have hs : fresh P k W t h ⊆ P := filter_subset _ _
  have hf (p) (hp : p ∈ fresh P k W t h) := hP p (hs hp)
  rw [fullY_eq_inv hP, fullY_eq_inv hf, ← prod_sdiff hs, mul_comm]
  refine mul_le_mul_of_nonneg_left (covered_prod _ ?_)
    (prod_nonneg fun p hp => (inv_pos.mpr (singDen_pos (hf p hp))).le)
  intro p hp
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
  have hm : ¬ (∀ i : Fin k, ¬ h ≡ W i.val * t [MOD p]) :=
    fun he => hn (mem_filter.mpr ⟨hp, he⟩)
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, Nat.mem_primeFactors.mpr ⟨hP p hp, ?_, ?_⟩⟩
  · rcases le_total h (W i.val * t) with e | e
    · rw [Nat.dist_eq_sub_of_le e]
      exact (Nat.modEq_iff_dvd' e).mp hi
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le e]
      exact (Nat.modEq_iff_dvd' e).mp hi.symm
  · have := hh i
    unfold Nat.dist
    omega

theorem full_inv {k l z w t h : ℕ} {W : ℕ → ℕ} (hw : 2 ≤ w) (hz : w ≤ z)
    (hh : ∀ i : Fin k, h ≠ W i.val * t) :
    log z * Sift.den w * sing h ≤ fullY (fresh (zone w z l) k W t h) * star k W t h := by
  have hp (p) (h : p ∈ zone w z l) : p.Prime := (Sift.mem_small.mp (mem_sdiff.mp h).1).1
  refine (mul_le_mul_of_nonneg_right ((zone_full hw hz).trans (fullY_fresh hp hh))
    (sing_pos h).le).trans_eq ?_
  rw [star, mul_assoc, mul_comm _ (sing h)]

end Erdos5.Av
