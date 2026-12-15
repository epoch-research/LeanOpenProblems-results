import Submission.RoughCount
import Submission.SeriesLower
import Submission.SeriesTail
import Submission.WindowWeight

/-!
# From prime windows to one fixed Dirichlet series, and back

All windows use the same family of factorials in the series. In the forward
direction we bound the cost of replacing the variable modulus by a factorial
by removing a small set of primes with a large rough cofactor.
-/

namespace Erdos1057
open Finset Filter

private lemma root_scale {a b : ℕ} (ha : a ≠ 0) (hb : 2^a ≤ Nat.nthRoot a b) :
    b ≤ (Nat.nthRoot a b)^(a+1) := by
  let n := Nat.nthRoot a b
  have hn : 1 ≤ n := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hb
  calc
    b ≤ (n+1)^a := le_of_not_ge (fun h ↦ by
      have h' : n+1 ≤ n := (Nat.le_nthRoot_iff ha).mpr h
      omega)
    _ ≤ (2*n)^a := Nat.pow_le_pow_left (by omega) _
    _ = (2^a) * n^a := mul_pow ..
    _ ≤ n^(a+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hb

private lemma many_small_remainders {A y n : ℕ} (hA : 2 ≤ A) (hn : 8 ≤ n)
    (hy : n^12 ≤ y) (h : PrimeWindow A n) :
    ∃ w : ℕ, 1 ≤ w ∧ ∃ S : Finset ℕ, n^(A*w) ≤ S.card * n^(2*w) ∧
      ∀ p ∈ S, p.Prime ∧ p ≤ n^(A*w) ∧ remainderPart y.factorial p ≤ (n^(2*w))^2 := by
  obtain ⟨R,w,hR,hR',hw,_,P,hP,hp⟩ := h
  let V := n^(2*w)
  let S := P.filter (fun p => remainderPart y.factorial p ≤ V^2)
  have hn0 : 0 < n := by omega
  have hV : 0 < V := pow_pos hn0 _
  refine ⟨w, hw, S, ?_, ?_⟩
  · have hbad : (P \ S).card * V ≤ 2 * n^(A*w) := by
      apply few_large_rough hn hR hR' hV
      intro p hp'
      obtain ⟨hpP,hout⟩ := mem_sdiff.mp hp'
      obtain ⟨hpr,hu,hd⟩ := hp p hpP
      have ht : V^2 < remainderPart y.factorial p :=
        lt_of_not_ge (fun hh => hout (mem_filter.mpr ⟨hpP,hh⟩))
      exact ⟨hpr.one_lt,hu,_,fact_remainder_rough hn hy hpr.one_lt
        ((Nat.le_of_dvd hR hd).trans hR'), (remainderPart_dvd ..).trans hd,
        remainderPart_dvd ..,ht⟩
    have hsum : 3 * n^(A*w) ≤ P.card * V := by
      calc
        _ ≤ n^w * n^(A*w) := Nat.mul_le_mul_right _
          ((show 3 ≤ n by omega).trans (Nat.le_self_pow (Nat.ne_of_gt hw) _))
        _ = n^((A-1)*w) * V := by
          unfold V
          rw [← pow_add, ← pow_add, Nat.sub_mul, one_mul]
          congr 1
          have hh : w ≤ A * w := Nat.le_mul_of_pos_left _ (by omega)
          omega
        _ ≤ _ := Nat.mul_le_mul_right _ hP
    have hcard : P.card * V ≤ (P \ S).card * V + S.card * V := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by have := le_card_sdiff S P; omega)
    change _ ≤ S.card * V
    omega
  · intro p hpS
    obtain ⟨hpP,hd⟩ := mem_filter.mp hpS
    exact ⟨(hp p hpP).1,(hp p hpP).2.1,hd⟩

private lemma lower_scale {n y B k A w N : ℕ} (hn : 8 ≤ n) (hy : y ≤ n^13)
    (hw : 1 ≤ w) (hk : k = 13*B+10) (hN : n^(A*k*w) ≤ N * n^(2*w)) :
    (y:ℝ)^B * (2*(n:ℝ)^(A*k*w)*(n:ℝ)^(4*w)) < (N:ℝ) * (n:ℝ)^(k*w) := by
  have hn0 : 0 < n := by omega
  suffices y^B * (2*n^(A*k*w)*n^(4*w)) < N*n^(k*w) by exact_mod_cast this
  have hpos : 0 < N := Nat.pos_of_mul_pos_right
    ((pow_pos hn0 _).trans_le hN)
  calc
    _ ≤ (n^13)^B * (n*(N*n^(2*w))*n^(4*w)) := by gcongr; omega
    _ = N * n^(13*B+1+2*w+4*w) := by rw [← pow_mul]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega)
      (by have := Nat.mul_le_mul_left (13*B) hw; rw [hk]; nlinarith)) hpos

/-- The prime windows imply growth faster than any power of the factorial index. -/
theorem series_of_windows
    (h : ∀ M : ℕ, 2 ≤ M → ∀ᶠ n : ℕ in atTop, PrimeWindow M n)
    (A B : ℕ) (hA : 2 ≤ A) :
    ∀ᶠ y : ℕ in atTop, (y : ℝ)^B < primeSeries A y := by
  let k := 13*B+10
  have hak : 2 ≤ A*k := by unfold k; nlinarith
  have ht : Tendsto (Nat.nthRoot 12) atTop atTop := tendsto_atTop.mpr (fun m => by
    filter_upwards [eventually_ge_atTop (m^12)] with y hy
    exact (Nat.le_nthRoot_iff (by decide : 12 ≠ 0)).mpr hy)
  filter_upwards [ht.eventually (h (A*k) hak), ht.eventually (eventually_ge_atTop (2^12))]
    with y hh hn
  let n := Nat.nthRoot 12 y
  have hn' : 8 ≤ n := (by decide : 8 ≤ 2^12).trans hn
  have hy : n^12 ≤ y := Nat.pow_nthRoot_le (.inl (by decide))
  have hy' : y ≤ n^13 := root_scale (a := 12) (by decide) hn
  obtain ⟨w,hw,S,hcard,hS⟩ := many_small_remainders hak hn' hy hh
  refine lt_of_lt_of_le ?_ (series_lower_finite hA S (fun p hp => (hS p hp).1))
  let D : ℝ := 2 * (n:ℝ)^(A*k*w) * (n:ℝ)^(4*w)
  have hD : 0 < D := by unfold D; positivity
  apply lt_of_mul_lt_mul_right _ hD.le
  calc
    _ < (S.card:ℝ) * (n:ℝ)^(k*w) := lower_scale hn' hy' hw rfl hcard
    _ = ∑ _p ∈ S, (n:ℝ)^(k*w) := by simp
    _ ≤ ∑ p ∈ S, gcdWeight A y.factorial p * D := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpr,hu,hd⟩ := hS p hp
      exact gcd_weight_lower hA hn' hpr.one_lt hu hd
    _ = _ := (sum_mul ..).symm

private lemma gcd_weight_upper (A L : ℕ) {p : ℕ} (hp : 1 < p) :
    gcdWeight A L p ≤ (p:ℝ) ^ (1 / (A:ℝ) - 1) * (remainderPart L p : ℝ)⁻¹ := by
  have hd : Nat.gcd (p-1) L * remainderPart L p = p - 1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ht : 0 < remainderPart L p := Nat.pos_of_dvd_of_pos
    (remainderPart_dvd ..) (by omega)
  unfold gcdWeight
  rw [show 1 / (A:ℝ) - 2 = 1 / (A:ℝ) - 1 - 1 by ring,
    Real.rpow_sub_one (by positivity), div_mul_eq_mul_div,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc]
  gcongr
  exact_mod_cast hd.le.trans (Nat.sub_le ..)

private lemma harmonic_estimate {L n : ℕ} (hL : L ≤ n^n) :
    (∑ d ∈ Icc 1 (L^4), (d:ℝ)⁻¹) ≤ 1 + 4 * (n:ℝ)^2 := by
  have hh := harmonic_le_one_add_log (L^4)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  refine hh.trans ?_
  have hn : (L:ℝ)^4 ≤ ((n:ℝ)^n)^4 := by exact_mod_cast Nat.pow_le_pow_left hL 4
  by_cases hL0 : L = 0
  · simp [hL0]
  calc
    _ ≤ 1 + Real.log (((n:ℝ)^n)^4) := by gcongr
    _ ≤ 1 + 4 * (n:ℝ)^2 := by
      rw [Real.log_pow, Real.log_pow, sq]
      push_cast
      gcongr
      exact Real.log_le_self (by positivity)

private lemma low_weight_series {A n L : ℕ}
    (hL : 0 < L) (hL' : L^5 ≤ (n^n)^2) (hL'' : L ≤ n^n)
    (hw : ∀ R : ℕ, 0 < R → R ≤ (n^n)^2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p-1 ∣ R) →
        (∑ p ∈ P, (p : ℝ) ^ (1 / (A:ℝ) - 1)) ≤ Real.log ((n^n : ℕ) : ℝ))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ L^4) :
    (∑ p ∈ P, gcdWeight A L p) ≤ (n:ℝ)^2 * (1 + 4*(n:ℝ)^2) := by
  have hcov : ∀ p ∈ P, remainderPart L p ∈ Icc 1 (L^4) := by
    intro p hp
    obtain ⟨hpr, hu⟩ := hP p hp
    have hp' : 0 < p - 1 := Nat.sub_pos_of_lt hpr.one_lt
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (remainderPart_dvd ..) hp',
      (Nat.le_of_dvd hp' (remainderPart_dvd ..)).trans ((Nat.sub_le ..).trans hu)⟩
  rw [← sum_fiberwise_of_maps_to hcov]
  calc
    _ ≤ ∑ d ∈ Icc 1 (L^4), (n:ℝ)^2 * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
      have hu : L * d ≤ (n^n)^2 := by
        refine (Nat.mul_le_mul_left L hd2).trans ?_
        rwa [← pow_succ']
      let S := P.filter (fun p => remainderPart L p = d)
      have hm := hw (L*d) (Nat.mul_pos hL hd1) hu S (by
        intro p hp
        obtain ⟨hpm,he⟩ := mem_filter.mp hp
        exact ⟨(hP p hpm).1, he ▸ dvd_mul_remainderPart L p⟩)
      have hn : Real.log ((n^n:ℕ):ℝ) ≤ (n:ℝ)^2 := by
        push_cast
        rw [Real.log_pow, sq]
        gcongr
        exact Real.log_le_self (by positivity)
      calc
        _ ≤ ∑ p ∈ S, (p:ℝ) ^ (1 / (A:ℝ) - 1) * (d:ℝ)⁻¹ := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpm,he⟩ := mem_filter.mp hp
          rw [← he]
          exact gcd_weight_upper A L (hP p hpm).1.one_lt
        _ ≤ _ := by rw [← sum_mul]; gcongr; exact hm.trans hn
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact harmonic_estimate hL''

private lemma series_scale {n y : ℕ} {C : ℝ} (hy : 4 ≤ y) (hc : C ≤ y)
    (hn : n ≤ y^3) :
    (n:ℝ)^2 * (1 + 4*(n:ℝ)^2) + C ≤ (y:ℝ)^16 := by
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  have hy1 : (1:ℝ) ≤ y := by linarith
  have hn2 : (n:ℝ)^2 ≤ (y:ℝ)^6 := by
    rw [show 6 = 3*2 by decide, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hn 2
  calc
    _ ≤ (y:ℝ)^6 * ((y:ℝ)^6 + 4*(y:ℝ)^6) + (y:ℝ)^12 := by
      have hc' : C ≤ (y:ℝ)^12 := hc.trans (le_self_pow₀ hy1 (by decide))
      have h6 := one_le_pow₀ (n := 6) hy1
      gcongr
    _ = (y:ℝ)^12 * 6 := by ring
    _ ≤ (y:ℝ)^12 * (y:ℝ)^4 := by gcongr; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hy' 4]
    _ = _ := by rw [← pow_add]

/-- Only one fixed power bound needs to be surpassed for the converse. -/
theorem windows_of_series
    (h : ∀ A : ℕ, 2 ≤ A → ∀ᶠ y : ℕ in atTop, (y:ℝ)^16 < primeSeries A y)
    (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop, PrimeWindow M n := by
  obtain ⟨C,hC⟩ := series_upper_finite
  let A := 4*M*M
  have hA : 2 ≤ A := by unfold A; nlinarith
  have ht : Tendsto (Nat.nthRoot 2) atTop atTop := tendsto_atTop.mpr (fun m => by
    filter_upwards [eventually_ge_atTop (m^2)] with n hn
    exact (Nat.le_nthRoot_iff (by decide : 2 ≠ 0)).mpr hn)
  filter_upwards [weight_of_no_window hM, ht.eventually (h A hA),
    ht.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)),
    ht.eventually (eventually_ge_atTop (2^2))] with n hw hh hc hy
  let y := Nat.nthRoot 2 n
  have hyn : y^2 ≤ n := Nat.pow_nthRoot_le (.inl (by decide))
  have hy4 : 4 ≤ y := hy
  have hle : y ≤ n := by nlinarith
  have hn' : n ≤ y^3 := root_scale (by decide : 2 ≠ 0) hy
  have hL : y.factorial ≤ n^y := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hle _)
  have hL' : y.factorial^5 ≤ (n^n)^2 := by
    refine (Nat.pow_le_pow_left hL 5).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hL'' : y.factorial ≤ n^n := hL.trans (Nat.pow_le_pow_right (by omega) hle)
  by_contra hnone
  exact hh.not_ge ((hC A y hA _ (low_weight_series (Nat.factorial_pos _) hL' hL''
    (hw hnone))).trans (series_scale hy4 hc hn'))

end Erdos1057
