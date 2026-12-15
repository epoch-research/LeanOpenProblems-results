import Submission.Stock
import Submission.Diagonal
import Submission.Last

/-! A lower bound for the number of primes with smooth shifts from the sieve weights. -/
namespace E821.Frame
open Finset Real
open scoped ArithmeticFunction

variable {a : Frame} {D : Finset ℕ}

/-- A cover for the nonprime prime powers up to `X`. -/
private def powerBox (a : Frame) : Finset ℕ :=
  (Icc 1 a.X.sqrt ×ˢ Icc 1 a.K).image fun z => z.1 ^ z.2

private lemma mem_powerBox {n : ℕ} (hn : n ≤ a.X) (h : IsPrimePow n) (hnot : ¬ n.Prime) :
    n ∈ powerBox a := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
  have hk₂ : 2 ≤ k := by
    have : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at hnot
      exact hnot hp
    omega
  have hbase : p ≤ a.X.sqrt := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hk₂).trans hn)
  have hexp : k ≤ a.K := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le k).trans (hn.trans a.xk.le))
  exact mem_image.mpr ⟨(p, k), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.pos, hbase⟩, mem_Icc.mpr ⟨hk, hexp⟩⟩, rfl⟩

private lemma powerBox_small (a : Frame) : (powerBox a).card * a.K^40 ≤ a.X := by
  have hk : a.K^41 ≤ a.X.sqrt := by
    rw [Nat.le_sqrt', ← pow_mul]
    calc
      _ ≤ a.K^200000 := Nat.pow_le_pow_right a.kpos (by decide)
      _ ≤ a.U := a.kU
      _ ≤ a.X := a.ux'
  have hc : (powerBox a).card ≤ a.X.sqrt * a.K := by
    unfold powerBox
    refine le_trans card_image_le ?_
    rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  calc
    _ ≤ a.X.sqrt * a.K * a.K^40 := Nat.mul_le_mul_right _ hc
    _ = a.X.sqrt * a.K^41 := by rw [mul_assoc, ← pow_succ']
    _ ≤ _ := (Nat.mul_le_mul_left _ hk).trans (Nat.sqrt_le _)

private lemma discard_powers {T G : Finset ℕ} (hT : a.X ≤ T.card * a.K^21)
    (hsub : T ⊆ G ∪ powerBox a) : a.X ≤ G.card * a.K^40 := by
  have hk : 2 * a.K^21 ≤ a.K^40 := calc
    _ ≤ a.K * a.K^21 := Nat.mul_le_mul_right _ (le_trans (by decide) a.kbig)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right a.kpos (by decide)
  refine Nat.le_of_add_le_add_right (b := a.X) ?_
  calc
    a.X + a.X = 2 * a.X := (two_mul _).symm
    _ ≤ 2 * (T.card * a.K^21) := Nat.mul_le_mul_left _ hT
    _ = T.card * (2 * a.K^21) := mul_left_comm ..
    _ ≤ (G.card + (powerBox a).card) * a.K^40 :=
      Nat.mul_le_mul ((card_le_card hsub).trans (card_union_le _ _)) hk
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add le_rfl (powerBox_small a)

/-- The main term has density at least `1/K^3`; it dominates the error in `primeSum`. -/
private lemma weighted_lower (hd : 1/(a.K:ℝ) ≤ harm D)
    (hl : (a.X:ℝ)/a.K^2 ≤ ∑ n ∈ a.patch, Λ n)
    (hp : |a.primeSum D| ≤ (a.X:ℝ)/a.K^100) :
    (a.X:ℝ)/a.K^6 ≤ ∑ n ∈ a.patch, Λ n * a.weight D (n-1) := by
  have hk := a.kr
  have hx := a.xpos
  have hm : 1/(a.K:ℝ)^3 ≤ a.mass D := by
    have hb := (exp_pos _).le.trans a.b.main_bounds.1
    calc
      _ = 1/(a.K:ℝ) * (1/a.K) * (1/a.K) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul a.labelmass hd (by positivity) hb)
        a.supply (by positivity) (mul_nonneg hb (harm_nn _))
  have hmain : 2 * ((a.X:ℝ)/a.K^6) ≤ (∑ n ∈ a.patch, Λ n) * a.mass D := by
    refine le_trans ?_ (mul_le_mul hl hm (by positivity)
      (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    grow [a.k2]
  have herr : |a.primeSum D| ≤ (a.X:ℝ)/a.K^6 := hp.trans (by grow [a.k2])
  simp only [primeSum, delta, mul_sub, sum_sub_distrib, ← sum_mul] at herr
  linarith only [hmain, neg_le_of_abs_le herr]

/-- The square of the divisor weight costs a fourth moment at the shifted argument. -/
private lemma weighted_square (a : Frame) (D : Finset ℕ) :
    (∑ n ∈ a.patch, (Λ n * a.weight D (n-1))^2) ≤ (a.X:ℝ) * a.K^9 := by
  classical
  have hlo {n : ℕ} (hn : n ∈ a.patch) : 1 < n := a.zone_low (mem_filter.mp hn).1
  have hhi {n : ℕ} (hn : n ∈ a.patch) : n ≤ a.X := (a.zone_x (mem_filter.mp hn).1).le
  have hm : (∑ n ∈ a.patch, tau (n-1)^4) ≤ (a.X:ℝ) * a.K := by
    have hs : a.patch.image (· - 1) ⊆ Icc 1 a.X := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hlo hn), (Nat.sub_le ..).trans (hhi hn)⟩
    refine le_trans ?_ (a.moments.sum a.X a.x8 4 (by decide))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => pow_nonneg (tau_nonneg _) _)
    rw [sum_image (fun _ hi _ hj h => (tsub_left_inj (hlo hi).le (hlo hj).le).mp h)]
  calc
    _ ≤ (a.K:ℝ)^8 * ∑ n ∈ a.patch, tau (n-1)^4 := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hΛ : |Λ n| ≤ a.K := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (a.log_le ((hhi hn).trans a.x8))
      have hw : |a.weight D (n-1)| ≤ (a.K:ℝ)^3 * tau (n-1)^2 :=
        a.val_bound D (fun _ => 1) (fun _ _ => by rw [abs_one]; exact one_le_pow₀ a.moments.pos)
          _ (Nat.sub_pos_of_lt (hlo hn))
      rw [← sq_abs, abs_mul]
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul hΛ hw (abs_nonneg _) a.kr.le) 2).trans_eq
        (by ring)
    _ ≤ (a.K:ℝ)^8 * ((a.X:ℝ) * a.K) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- Cauchy–Schwarz on the nonzero terms converts the moments into a count. -/
private lemma support_bound (a : Frame) (f : ℕ → ℝ)
    (hl : (a.X:ℝ)/a.K^6 ≤ ∑ n ∈ a.patch, f n)
    (hu : (∑ n ∈ a.patch, f n ^ 2) ≤ (a.X:ℝ) * a.K^9) :
    a.X ≤ {n ∈ a.patch | f n ≠ 0}.card * a.K^21 := by
  let T := {n ∈ a.patch | f n ≠ 0}
  have h : (a.X:ℝ)/a.K^6 ≤ ∑ n ∈ T, f n :=
    hl.trans_eq (sum_filter_ne_zero (f := f) a.patch).symm
  have hsq : ((a.X:ℝ)/a.K^6)^2 ≤ (T.card:ℝ) * ((a.X:ℝ) * a.K^9) := by
    refine (pow_le_pow_left₀ (by positivity) h 2).trans ((rs_card T f).trans ?_)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hu) (Nat.cast_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hk := a.kr
  have hx : 0 < (a.X:ℝ) := by exact_mod_cast a.xpos
  rw [div_pow, div_le_iff₀ (by positivity)] at hsq
  have hc : (a.X:ℝ) ≤ (T.card:ℝ) * a.K^21 := by
    refine le_of_mul_le_mul_left ?_ hx
    rw [← sq]
    exact hsq.trans_eq (by ring)
  exact_mod_cast hc

private lemma exists_dvd_of_weight_ne {u : ℕ} (h : a.weight D u ≠ 0) : ∃ d ∈ D, d ∣ u := by
  rw [weight, val] at h
  obtain ⟨d, hd, hsum⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hdj : d*j ∣ u := by simpa using hj
  exact ⟨d, hd, (dvd_mul_right ..).trans hdj⟩

/-- The sieve supplies many primes whose shifts have only small prime factors. -/
theorem abundant (a : Frame) (D : Finset ℕ) (r : ℕ)
    (hs : ∀ d ∈ D, ∀ u : ℕ, 0 < u → u ≤ a.X → d ∣ u → ∀ q ∈ u.primeFactors, q^r ≤ a.X)
    (hd : 1/(a.K:ℝ) ≤ harm D)
    (hl : (a.X:ℝ)/a.K^2 ≤ ∑ n ∈ a.patch, Λ n)
    (hp : |a.primeSum D| ≤ (a.X:ℝ)/a.K^100) :
    a.X ≤ (Good r a.X).card * a.K^40 := by
  classical
  have hT := support_bound a (fun n => Λ n * a.weight D (n-1))
    (weighted_lower hd hl hp) (weighted_square a D)
  refine discard_powers hT ?_
  intro n hn
  obtain ⟨hn, hw⟩ := mem_filter.mp hn
  have hx := (a.zone_x (mem_filter.mp hn).1).le
  rw [mem_union]
  by_cases hprime : n.Prime
  · left
    obtain ⟨d, hd', hdiv⟩ := exists_dvd_of_weight_ne (right_ne_zero_of_mul hw)
    simp only [Good, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hx, hprime, hs d hd' _ (Nat.sub_pos_of_lt hprime.one_lt)
      ((Nat.sub_le ..).trans hx) hdiv⟩
  · exact Or.inr (mem_powerBox hx
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hw)) hprime)

end E821.Frame
