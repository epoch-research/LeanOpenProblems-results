import Submission.PrimeSums

/-!
Translate cancellation in prime sums into estimates for prime counts in
inverse images of modular intervals. A moving average of the interval cuts
the cost of summing the Fourier coefficients, by the second moment formula.
The characters which have small order after multiplication by the slope's
numerator have a separate elementary bound.
-/

noncomputable section
set_option exponentiation.threshold 8192
namespace Erdos972.Fourier
open Finset
open scoped ComplexConjugate

variable {q Q d a k Y T : ℕ} {z : ℂ}

/-- Total count with a moving shift of length `Y`, without normalization. -/
def smooth (Q k a b Y : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ range Y, if (a*p+j+b) % Q < k then 1 else 0

private def interval (z : ℂ) (k h : ℕ) : ℂ := ∑ w ∈ range k, z^(h*w)

private def term (z : ℂ) (k a b Y : ℕ) (P : Finset ℕ) (h : ℕ) : ℂ :=
  (∑ p ∈ P, (z^(h*a))^p) * interval z Y h * z^(h*b) * conj (interval z k h)

private lemma interval_eq (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q) (hk : k ≤ Q) (n : ℕ) :
    ∑ h ∈ range Q, z^(h*n) * conj (interval z k h) =
      if n%Q < k then (Q:ℂ) else 0 := by
  simp only [interval, map_sum, mul_sum]
  rw [sum_comm]
  simp only [orthog hQ hz]
  calc
    _ = ∑ w ∈ range k, if n%Q = w then (Q:ℂ) else 0 := by
      refine sum_congr rfl fun w hw => ?_
      rw [Nat.mod_eq_of_lt ((mem_range.mp hw).trans_le hk)]
    _ = _ := by simp only [sum_ite_eq, mem_range]

private lemma expansion (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q) (hk : k ≤ Q)
    (a b Y : ℕ) (P : Finset ℕ) :
    ((Q * smooth Q k a b Y P - #P * (Y:ℝ) * k : ℝ) : ℂ) =
      ∑ h ∈ (range Q).erase 0, term z k a b Y P h := by
  have h₀ : term z k a b Y P 0 = #P * (Y:ℂ) * k := by simp [term, interval]
  have he (p j : ℕ) :
      ((if (a*p+j+b) % Q < k then 1 else 0 : ℝ) : ℂ) * Q =
        ∑ h ∈ range Q, (z^(h*a))^p * z^(h*j) * z^(h*b) * conj (interval z k h) := by
    have hh := interval_eq hQ hz hk (a*p+j+b)
    simp only [mul_add, ← mul_assoc, pow_add, pow_mul z (_*a)] at hh
    rw [hh]
    split <;> simp
  have hs := sum_erase_add (range Q) (term z k a b Y P) (mem_range.mpr hQ)
  rw [h₀] at hs
  rw [Complex.ofReal_sub, sub_eq_iff_eq_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_natCast, hs, mul_comm]
  simp only [smooth, Complex.ofReal_sum, sum_mul, he]
  rw [sum_comm]
  simp_rw [sum_comm (s := P)]
  rw [sum_comm]
  simp only [term, interval, sum_mul, mul_sum]

private lemma interval_sq (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q) (hk : k ≤ Q) :
    ∑ h ∈ range Q, ‖interval z k h‖^2 = (Q:ℝ)*k := by
  change second Q (range k) (wave z) = _
  rw [moment hQ hz]
  calc
    _ = ∑ _ ∈ range k, (Q:ℝ) := by
      refine sum_congr rfl fun v hv => ?_
      have he : {w ∈ range k | v%Q = w%Q} = {v} := by
        ext w
        rw [mem_filter, mem_singleton, Nat.mod_eq_of_lt ((mem_range.mp hv).trans_le hk)]
        exact ⟨fun h => by rw [Nat.mod_eq_of_lt ((mem_range.mp h.1).trans_le hk)] at h; exact h.2.symm,
          fun h => by rw [h]; exact ⟨hv, (Nat.mod_eq_of_lt ((mem_range.mp hv).trans_le hk)).symm⟩⟩
      rw [he, card_singleton, Nat.cast_one, mul_one]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

private lemma interval_product (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q) (hk : k ≤ Q)
    (hY : Y ≤ Q) :
    ∑ h ∈ range Q, ‖interval z Y h‖ * ‖interval z k h‖ ≤ (Q:ℝ)^2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  rw [interval_sq hQ hz hY, interval_sq hQ hz hk, sq (Q:ℝ), sq]
  gcongr

private lemma order_info (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q) (x : ℕ) :
    0 < orderOf (z^x) ∧ orderOf (z^x) ≤ Q := by
  have hp : (z^x)^Q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨Q,hQ,hp⟩),
    Nat.le_of_dvd hQ (orderOf_dvd_of_pow_eq_one hp)⟩

private lemma ord_dvd (hz : IsPrimitiveRoot z (q*d)) (ha : a.Coprime q) (h : ℕ) :
    q ∣ h * orderOf (z^(h*a)) := by
  have e := (IsPrimitiveRoot.orderOf (z^(h*a))).pow_eq_one
  rw [← pow_mul, mul_assoc, mul_left_comm h a] at e
  exact ha.symm.dvd_of_dvd_mul_left
    ((dvd_mul_right q d).trans (hz.dvd_of_pow_eq_one _ e))

private lemma small_card (hq : 0 < q) (hd : 0 < d) (hz : IsPrimitiveRoot z (q*d))
    (ha : a.Coprime q) {s : Finset ℕ} (hs : s ⊆ range (q*d))
    (he : ∀ h ∈ s, orderOf (z^(h*a)) < T) : #s ≤ T * (d*T) := by
  let r h := orderOf (z^(h*a))
  have h₀ (h) : 0 < r h := (order_info (Nat.mul_pos hq hd) hz _).1
  have h₁ (h) : q * (h*r h/q) = h*r h := Nat.mul_div_cancel' (ord_dvd hz ha h)
  rw [← card_range T, ← card_range (d*#(range T)), ← card_product]
  refine card_le_card_of_injOn (fun h => (r h,h*r h/q)) ?_ ?_
  · intro h hh
    refine mem_product.mpr ⟨mem_range.mpr (he h hh),mem_range.mpr ?_⟩
    dsimp
    rw [card_range, Nat.div_lt_iff_lt_mul hq, mul_comm _ q, ← mul_assoc]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (mem_range.mp (hs hh)) (h₀ h))
    exact Nat.mul_le_mul_left _ (he h hh).le
  · intro h _ j _ e
    have her : r h = r j := congrArg Prod.fst e
    have heq : h*r h/q = j*r j/q := congrArg Prod.snd e
    have hh : h*r h = j*r j := (h₁ h).symm.trans ((congrArg (q * ·) heq).trans (h₁ j))
    rw [her] at hh
    exact Nat.eq_of_mul_eq_mul_right (h₀ _) hh

private lemma small_coeff (hq : 0 < q) (hd : 0 < d) (hz : IsPrimitiveRoot z (q*d))
    (ha : a.Coprime q) (k : ℕ) {h : ℕ} (hh : h ∈ (range (q*d)).erase 0) :
    ‖interval z k h‖ ≤ ↑(d * orderOf (z^(h*a))) := by
  have hr := (order_info (Nat.mul_pos hq hd) hz (h*a)).1
  have hp : (z^h)^(d * orderOf (z^(h*a))) = 1 := by
    rw [← pow_mul, hz.pow_eq_one_iff_dvd, mul_left_comm, mul_comm d]
    exact Nat.mul_dvd_mul_right (ord_dvd hz ha h) _
  obtain ⟨hh₀,hh'⟩ := mem_erase.mp hh
  simpa only [interval, pow_mul] using geom_bound (Nat.mul_pos hd hr) hp
    (hz.pow_ne_one_of_pos_of_lt hh₀ (mem_range.mp hh')) k

private lemma low_sum (hq : 0 < q) (hd : 0 < d) (hz : IsPrimitiveRoot z (q*d))
    (ha : a.Coprime q) (k b Y : ℕ) (P : Finset ℕ) {s : Finset ℕ}
    (hs : s ⊆ (range (q*d)).erase 0) (he : ∀ h ∈ s, orderOf (z^(h*a)) < T) :
    ‖∑ h ∈ s, term z k a b Y P h‖ ≤ ↑(T * (d*T) * (#P * Y * (d*T))) := by
  have hn := hz.norm'_eq_one (Nat.mul_pos hq hd).ne'
  have hcard := small_card hq hd hz ha (hs.trans (erase_subset ..)) he
  refine (norm_sum_bound (c := ↑(#P * Y * (d*T))) ?_).trans ?_
  · intro h hh
    have h₁ : ‖∑ p ∈ P, (z^(h*a))^p‖ ≤ (#P:ℝ) := by
      simpa using norm_sum_bound (s := P) (f := fun p => (z^(h*a))^p) (c := 1)
        (fun _ _ => by simp [norm_pow, hn])
    have h₂ : ‖interval z Y h‖ ≤ (Y:ℝ) := by
      simpa [interval] using norm_sum_bound (s := range Y) (f := fun j => z^(h*j))
        (c := 1) (fun _ _ => by simp [norm_pow, hn])
    have h₃ : ‖interval z k h‖ ≤ ↑(d*T) := (small_coeff hq hd hz ha k (hs hh)).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (he h hh).le))
    rw [term, norm_mul, Complex.norm_conj, norm_mul, norm_mul, norm_pow, hn, one_pow,
      mul_one, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)) h₃
      (norm_nonneg _) (by positivity)
  · exact_mod_cast Nat.mul_le_mul_right _ hcard

def primes (T : ℕ) : Finset ℕ := (range (T^1500)).filter Nat.Prime

private lemma high_sum (hT : 4 ≤ T) (hT' : 4^1500 ≤ T) (hQ : 0 < Q) (hz : IsPrimitiveRoot z Q)
    (hQ' : Q ≤ T^1002) (hk : k ≤ Q) (b : ℕ) (hY : Y ≤ Q) {s : Finset ℕ}
    (hs : s ⊆ range Q) (he : ∀ h ∈ s, T^200 ≤ orderOf (z^(h*a))) :
    ‖∑ h ∈ s, term z k a b Y (primes T) h‖ ≤ (T:ℝ)^1430 * (Q:ℝ)^2 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (interval_product hQ hz hk hY)
    (show 0 ≤ (T:ℝ)^1430 by positivity))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun h hh => ?_
  have h₁ := prime_sum (IsPrimitiveRoot.orderOf _) hT hT' (he h hh)
    ((order_info hQ hz (h*a)).2.trans hQ')
  rw [term, norm_mul, Complex.norm_conj, norm_mul, norm_mul, norm_pow,
    hz.norm'_eq_one hQ.ne', one_pow, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) (norm_nonneg _)

lemma primes_card (T : ℕ) : #(primes T) ≤ T^1500 :=
  (card_filter_le _ _).trans (card_range _).le

/-- A smoothed interval count of the dilated primes. -/
theorem smooth_bound (hT : 4 ≤ T) (hT' : 4^1500 ≤ T) (hq : T^1000 ≤ q) (hq' : q ≤ T^1001)
    (ha : a.Coprime q) (hd : 0 < d) (hd' : d ≤ T) (hk : k ≤ q*d) (b : ℕ) :
    |(q:ℝ)*d * smooth (q*d) k a b (T^990) (primes T) - #(primes T) * (T:ℝ)^990 * k|
      ≤ (T:ℝ)^3435 := by
  have ht : 0 < T := by omega
  have hq₀ : 0 < q := (pow_pos ht _).trans_le hq
  have hQ := Nat.mul_pos hq₀ hd
  have hQ' : q*d ≤ T^1002 := (Nat.mul_le_mul hq' hd').trans_eq (pow_succ T 1001).symm
  have hY : T^990 ≤ q*d := (Nat.pow_le_pow_right ht (by decide : 990 ≤ 1000)).trans
    (hq.trans (Nat.le_mul_of_pos_right q hd))
  have hz := Complex.isPrimitiveRoot_exp (q*d) hQ.ne'
  generalize Complex.exp _ = z at hz
  let s := (range (q*d)).erase 0
  let small h := orderOf (z^(h*a)) < T^200
  have hL := low_sum (T := T^200) hq₀ hd hz ha k b (T^990) (primes T)
    (filter_subset small s) (fun _ hh => (mem_filter.mp hh).2)
  have hH := high_sum (a := a) hT hT' hQ hz hQ' hk b hY
    ((filter_subset (fun h => ¬small h) s).trans (erase_subset ..))
    (fun _ hh => le_of_not_gt (mem_filter.mp hh).2)
  have h := expansion hQ hz hk a b (T^990) (primes T)
  rw [← sum_filter_add_sum_filter_not s small] at h
  have hnorm := (norm_add_le _ _).trans (add_le_add hL hH)
  rw [← h, Complex.norm_real, Real.norm_eq_abs] at hnorm
  push_cast at hnorm
  refine hnorm.trans ?_
  have h₁ : T^200 * (d*T^200) * (#(primes T) * T^990 * (d*T^200)) ≤ T^3434 := by
    calc
      _ ≤ T^200 * T^201 * (T^1500 * T^990 * T^201) := by
        have hd₁ : d*T^200 ≤ T^201 := (Nat.mul_le_mul_right _ hd').trans_eq (pow_succ' T 200).symm
        have hp := primes_card T
        gcongr
      _ ≤ _ := by simp only [← pow_add]; exact Nat.pow_le_pow_right ht (by decide)
  have h₂ : T^1430 * (q*d)^2 ≤ T^3434 := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ' 2)).trans
    rw [← pow_mul, ← pow_add]
  have hh : T^200 * (d*T^200) * (#(primes T) * T^990 * (d*T^200)) +
      T^1430 * (q*d)^2 ≤ T^3435 := by
    apply le_trans _ ((Nat.mul_le_mul_right (T^3434) (show 2 ≤ T by omega)).trans_eq
      (pow_succ' T 3434).symm)
    omega
  exact_mod_cast hh

end Erdos972.Fourier
