import Submission.Local126
import Submission.Pair126
import Submission.Gram126
import Submission.Diag126
import Submission.Cluster126

/-! We compare two estimates on the sum of the pairwise logarithmic heights. The signed
kernels bound it above in terms of the diameter, whereas projective clustering forces
almost every point to be far from each given center. -/
namespace Erdos126

private theorem ht_pos {a : ℕ} (b : ℕ) (ha : 0 < a) : 0 < ht a b :=
  (Nat.div_gcd_pos_of_pos_left b ha).trans_le (le_max_left ..)

private theorem log_two_le_lh {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.log 2 ≤ lh a b := by
  have hu := Nat.div_gcd_pos_of_pos_left b ha
  have hv := Nat.div_gcd_pos_of_pos_right a hb
  have h : 2 ≤ ht a b := by
    by_contra! ht'
    have h₁ : a / a.gcd b ≤ ht a b := le_max_left ..
    have h₂ : b / a.gcd b ≤ ht a b := le_max_right ..
    have hdiv : a / a.gcd b = b / a.gcd b := by omega
    exact hne (by simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using congrArg (· * a.gcd b) hdiv)
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h)

private theorem ht_scale (a b : ℕ) {m : ℕ} (hm : 0 < m) : ht (a*m) (b*m) = ht a b := by
  simp only [ht, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hm]

/-- The reduced pair for `a,b` can be obtained by multiplying the numerator of `a/c`
by the denominator of `b/c`, and conversely, and then reducing. -/
private theorem ht_tri (a b : ℕ) {c : ℕ} (hc : 0 < c) : ht a b ≤ ht a c * ht b c := by
  let g := a.gcd c
  let h := b.gcd c
  let u := a / g
  let v := c / g
  let r := b / h
  let t := c / h
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hc
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hc
  have hu : u*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hv : v*g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hr : r*h = b := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have ht' : t*h = c := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cac : u*t*(g*h) = a*c := by rw [← hu, ← ht']; ac_rfl
  have cbc : v*r*(g*h) = b*c := by rw [← hr, ← hv]; ac_rfl
  calc
    ht a b = ht (a*c) (b*c) := (ht_scale a b hc).symm
    _ = ht (u*t) (v*r) := by rw [← cac, ← cbc, ht_scale _ _ (Nat.mul_pos hg hh)]
    _ ≤ max (u*t) (v*r) := max_le_max (Nat.div_le_self ..) (Nat.div_le_self ..)
    _ ≤ ht a c * ht b c := max_le
      (Nat.mul_le_mul (le_max_left u v) (le_max_right r t))
      (Nat.mul_le_mul (le_max_right u v) (le_max_left r t))

private theorem lh_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lh a b ≤ lh a c + lh b c := by
  have h := ht_tri a b hc
  unfold lh
  rw [← Real.log_mul (Nat.cast_ne_zero.mpr (ht_pos _ ha).ne') (Nat.cast_ne_zero.mpr (ht_pos _ hb).ne')]
  exact Real.log_le_log (by exact_mod_cast ht_pos b ha) (by exact_mod_cast h)

private theorem weight_nonneg (A : Finset ℕ) (p a b : ℕ) : 0 ≤ weight A p a b := by
  apply mul_nonneg (Real.log_natCast_nonneg _)
  exact Finset.sum_nonneg fun k _ => by unfold shared; split <;> norm_num

/-- Upper bound coming from the mixed residue classes. -/
private theorem sum_height_le {A S : Finset ℕ} {H : ℝ}
    (hA : ∀ x ∈ A, 0 < x) (hS : ∀ p ∈ S, Nat.Prime p) (hsup : SumSupported A S)
    (h2 : Real.log 2 ≤ H) (hH : ∀ x ∈ A, ∀ y ∈ A, lh x y ≤ H) :
    (∑ a ∈ A, ∑ b ∈ A, lh a b) ≤ 8 * (A.card : ℝ) * (S.card : ℝ)^2 * H := by
  have hgram := gram_mass_le hS (fun a ha b hb hne =>
    pair_kernel_nonpos residueRules hS hsup ha hb (hA a ha) (hA b hb) hne)
  have hpair (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      lh a b ≤ 2 * ∑ p ∈ S, weight A p a b := by
    rcases eq_or_ne a b with rfl | hne
    · have he : lh a a = 0 := by simp [lh, ht, Nat.div_self (hA a ha)]
      rw [he]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => weight_nonneg _ _ _ _)
    · exact pair_height_le residueRules hS hsup ha hb (hA a ha) (hA b hb) hne
  have hdiag : (∑ a ∈ A, ∑ p ∈ S, weight A p a a) ≤ A.card * (S.card * (2*H)) := calc
    _ ≤ ∑ _a ∈ A, ∑ _p ∈ S, 2*H := Finset.sum_le_sum fun a ha => Finset.sum_le_sum
      fun p hp => diag_weight_le (hS p hp) ha hA h2 hH
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, 2 * ∑ p ∈ S, weight A p a b :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hpair a ha)
    _ = 2 * (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, weight A p a b) := by simp only [Finset.mul_sum]
    _ ≤ 2 * (2 * S.card * (∑ a ∈ A, ∑ p ∈ S, weight A p a a)) := by gcongr
    _ ≤ 2 * (2 * S.card * (A.card * (S.card * (2*H)))) := by gcongr
    _ = _ := by ring

/-- If `x,y` realize the diameter `H`, no ball of radius `r = H / (8*(s+1))`
can contain more than `s` points. Otherwise the clustering bound puts both `x`
and `y` within `H/4` of its center. -/
private theorem small_ball_card {A S : Finset ℕ} {x y c : ℕ} {r H : ℝ}
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, Nat.Prime p) (hsup : SumSupported A S)
    (hx : x ∈ A) (hy : y ∈ A) (hc : c ∈ A) (hxy : lh x y = H) (hpos : 0 < H)
    (hrH : r * (8 * ((S.card : ℝ) + 1)) = H) :
    (A.filter (fun b => lh b c ≤ r)).card ≤ S.card := by
  classical
  let B := A.filter (fun b => lh b c ≤ r)
  change B.card ≤ S.card
  by_contra! hlarge
  have hne : B.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlarge)
  obtain ⟨b, hb, hM⟩ := B.exists_max_image (fun k => ht k c) hne
  have hbc : lh b c ≤ r := (Finset.mem_filter.mp hb).2
  have near (z : ℕ) (hz : z ∈ A) : lh z c ≤ 2 * ((S.card : ℝ) + 1) * r := by
    have h := cluster_ht_le hA hS hsup hc hz (B := B) (Finset.filter_subset ..) hlarge hM
    calc
      lh z c ≤ Real.log ((ht b c : ℝ) ^ (2 * (S.card + 1))) :=
        Real.log_le_log (by exact_mod_cast ht_pos c (hA z hz)) (by exact_mod_cast h)
      _ = 2 * ((S.card : ℝ) + 1) * lh b c := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hbc (by positivity)
  have htri := lh_tri (hA x hx) (hA y hy) (hA c hc)
  linarith only [near x hx, near y hy, hxy, hpos, hrH, htri]

private theorem sum_height_ge {A S : Finset ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ c ∈ A, (A.filter (fun b => lh b c ≤ r)).card ≤ S.card) :
    (A.card : ℝ) * (((A.card : ℝ) - S.card) * r) ≤ ∑ a ∈ A, ∑ b ∈ A, lh a b := by
  classical
  have row (c : ℕ) (hc : c ∈ A) : ((A.card : ℝ) - S.card) * r ≤ ∑ b ∈ A, lh b c := by
    let D := A.filter (fun b => ¬lh b c ≤ r)
    have hcard := Finset.card_filter_add_card_filter_not (s := A) (fun b => lh b c ≤ r)
    have hle : A.card ≤ D.card + S.card := by
      have := hball c hc
      change _ + D.card = A.card at hcard
      omega
    have hreal : (A.card : ℝ) - S.card ≤ D.card := sub_le_iff_le_add.mpr (by exact_mod_cast hle)
    calc
      _ ≤ D.card * r := mul_le_mul_of_nonneg_right hreal hr
      _ = ∑ _b ∈ D, r := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ D, lh b c := Finset.sum_le_sum fun b hb => (lt_of_not_ge (Finset.mem_filter.mp hb).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun b _ _ => Real.log_natCast_nonneg (ht b c))
  calc
    _ = ∑ _c ∈ A, (((A.card : ℝ) - S.card) * r) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ A, ∑ b ∈ A, lh b c := Finset.sum_le_sum row
    _ = _ := Finset.sum_comm

/-- A cubic bound for a set of positive integers whose restricted sums are supported on `S`. -/
theorem positive_card_bound {A S : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (hS : ∀ p ∈ S, Nat.Prime p) (hsup : SumSupported A S) : A.card ≤ 65 * (S.card + 1)^3 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · have hpow : 0 < (S.card + 1)^3 := by positivity
    omega
  have hbig : 1 < A.card := lt_of_not_ge hsmall
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hbig
  have hAn : A.Nonempty := ⟨a, ha⟩
  obtain ⟨⟨x,y⟩, hxy, hmax⟩ := (A ×ˢ A).exists_max_image (fun z => lh z.1 z.2) (hAn.product hAn)
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  let H := lh x y
  have hH (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : lh a b ≤ H :=
    hmax (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  have h2 := (log_two_le_lh (hA a ha) (hA b hb) hne).trans (hH a ha b hb)
  have hpos : 0 < H := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le h2
  let r := H / (8 * ((S.card : ℝ) + 1))
  have hr : 0 < r := div_pos hpos (by positivity)
  have hrH : r * (8 * ((S.card : ℝ) + 1)) = H := div_mul_cancel₀ H (by positivity)
  have hball := fun c hc => small_ball_card hA hS hsup hx hy (c := c) hc rfl hpos hrH
  have hlow := sum_height_ge hr.le hball
  have hupp := sum_height_le hA hS hsup h2 hH
  have hm : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hAn
  have hcancel : ((A.card : ℝ) - S.card) * r ≤ 8 * (S.card : ℝ)^2 * H := by
    apply (mul_le_mul_iff_right₀ hm).mp
    exact (hlow.trans hupp).trans_eq (by ring)
  have hcard : (A.card : ℝ) - S.card ≤ 64 * (S.card : ℝ)^2 * (S.card + 1) := by
    apply (mul_le_mul_iff_left₀ hr).mp
    exact hcancel.trans_eq (by rw [← hrH]; ring)
  have h : (A.card : ℝ) ≤ 65 * ((S.card : ℝ) + 1)^3 := by
    have : 0 ≤ (S.card : ℝ)^3 + 131*(S.card : ℝ)^2 + 194*S.card + 65 := by positivity
    linarith only [this, hcard]
  exact_mod_cast h

/-- Reinsert a possible zero and take `S` to be the support of the actual product. -/
theorem product_card_bound (A : Finset ℕ) :
    A.card ≤ 66 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)).primeFactors.card + 1)^3 := by
  let P := ∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)
  have hpos : 0 < P := by
    apply Finset.prod_pos
    rintro ⟨a,b⟩ hab
    have hne := (Finset.mem_offDiag.mp hab).2.2
    change a ≠ b at hne
    change 0 < a+b
    omega
  have hsup : SumSupported (A.erase 0) P.primeFactors := by
    intro a ha b hb hne
    refine Nat.primeFactors_mono ?_ hpos.ne'
    exact Finset.dvd_prod_of_mem (a := (a,b)) (fun z : ℕ × ℕ => z.1 + z.2)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hne⟩)
  have hbound := positive_card_bound (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsup
  have hc : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).ge
    · simp [Finset.erase_eq_of_notMem h]
  change A.card ≤ 66 * (P.primeFactors.card + 1)^3
  have h1 : 0 < (P.primeFactors.card + 1)^3 := by positivity
  omega

end Erdos126
