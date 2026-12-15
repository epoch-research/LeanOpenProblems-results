import Submission.Forecast

/-! Unit invariance of the prediction and Ramanujan sums for the pole. -/
noncomputable section
namespace E821
open Finset
open scoped ComplexConjugate

private lemma ph_conj (q a h : ℕ) :
    ph (q,a) h = conj (e (((h*a:ℕ):ℝ) * ratf (q,1))) := by
  simp [ph, ratf, neg_mul, div_eq_mul_inv, mul_assoc]

theorem predict_mul (Q p n : ℕ) (w : ℕ → ℂ) (hc : ∀ z ∈ freq Q, p.Coprime z.1) :
    predict Q w (p*n) = predict Q w n := by
  let f (z : ℕ × ℕ) := (z.1, z.2 * p % z.1)
  have hm : ∀ z ∈ freq Q, f z ∈ freq Q := by
    intro z hz
    have hq := freq_pos hz
    have hl := Nat.mod_lt (z.2*p) hq.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hq,
      mem_range.mpr (hl.trans_le hq.2)⟩, hl, ?_⟩
    change (z.2 * p % z.1).gcd z.1 = 1
    rw [← Nat.gcd_rec]
    exact ((mem_filter.mp hz).2.2.mul_left (hc z hz)).symm
  have hi : Set.InjOn f ↑(freq Q) := by
    rintro ⟨q,a⟩ ha ⟨r,b⟩ hb he
    obtain ⟨rfl, hab⟩ := Prod.mk.inj he
    have h : a*p ≡ b*p [MOD q] := hab
    exact Prod.ext rfl ((h.cancel_right_of_coprime (hc _ ha).symm).eq_of_lt_of_lt
      (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1)
  refine sum_nbij f hm hi (surjOn_of_injOn_of_card_le f (fun _ => hm _) hi le_rfl) ?_
  rintro ⟨q,a⟩ _
  change ph (q,a) (p*n) * w q = ph (q,a*p%q) n * w q
  rw [ph_conj, ph_conj, show p*n*a = n*(a*p) by ring,
    e_rat_mod (q,1) _ _ ((Nat.mod_modEq (a*p) q).symm.mul_left n)]

def ram (q h : ℕ) := ∑ a ∈ range q with Nat.Coprime a q, ph (q,a) h

theorem pole_sum (Q h : ℕ) (v w : ℕ → ℂ) :
    pole Q h v w = ∑ q ∈ Icc 1 Q, ram q h * (v q * w q) := by
  rw [pole, freq, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [ram, sum_mul, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.1.trans_le (mem_Icc.mp hq).2, h⟩⟩

lemma ram_one (h : ℕ) : ram 1 h = 1 := by
  simp [ram, ph, ratf]

private lemma full_sum (q h : ℕ) (hq : 0 < q) :
    ∑ a ∈ range q, ph (q,a) h = if q ∣ h then (q:ℂ) else 0 := by
  by_cases h1 : q = 1
  · subst q; simp [ph, ratf]
  have hlt : 1 < q := by omega
  have hz : (q,1) ∈ freq q := by simp [freq, hlt, show 1 ≤ q from hq]
  simpa [ph_conj, apply_ite] using congrArg (starRingEnd ℂ) (e_rat_orth q (q,1) hz h)

/-- Multiples of `d` give a full set of phases of denominator `m`. -/
private lemma sum_multiples (d m h : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∑ a ∈ range (d*m) with d ∣ a, ph (d*m,a) h = if m ∣ h then (m:ℂ) else 0 := by
  rw [← full_sum m h hm]
  symm
  refine sum_bij (fun b _ => d*b) ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hd).mpr (mem_range.mp hb)),
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  · intro a ha
    obtain ⟨ha, b, rfl⟩ := mem_filter.mp ha
    exact ⟨b, mem_range.mpr ((Nat.mul_lt_mul_left hd).mp (mem_range.mp ha)), rfl⟩
  · intro b _
    simp [ph, ratf, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℝ) ≠ 0)]

open ArithmeticFunction

private lemma coprime_weight (q a : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors with d ∣ a, (moebius d : ℂ)) = if Nat.Coprime a q then 1 else 0 := by
  have he : {d ∈ q.divisors | d ∣ a} = (a.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', (Nat.gcd_pos_of_pos_right a hq).ne', Nat.dvd_gcd_iff, and_comm]
  rw [he, ← Int.cast_sum, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
  simp [Nat.Coprime, apply_ite]

private lemma ram_formula (q h : ℕ) (hq : 0 < q) :
    ram q h = ∑ d ∈ q.divisors, (moebius d : ℂ) *
      (if q/d ∣ h then ((q/d:ℕ):ℂ) else 0) := by
  calc
    ram q h = ∑ a ∈ range q,
        (∑ d ∈ q.divisors with d ∣ a, (moebius d : ℂ)) * ph (q,a) h := by
      simp only [ram, sum_filter (fun a => Nat.Coprime a q), coprime_weight q _ hq,
        ite_mul, one_mul, zero_mul]
    _ = ∑ d ∈ q.divisors, (moebius d : ℂ) * ∑ a ∈ range q with d ∣ a, ph (q,a) h := by
      simp only [sum_filter, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      have hdq := Nat.dvd_of_mem_divisors hd
      have hd' := Nat.pos_of_mem_divisors hd
      have he := sum_multiples d (q/d) h hd' (Nat.div_pos (Nat.le_of_dvd hq hdq) hd')
      rw [Nat.mul_div_cancel' hdq] at he
      rw [he]

theorem ram_bound (q h : ℕ) (hq : 0 < q) (hh : 0 < h) :
    ‖ram q h‖ ≤ ∑ d ∈ h.divisors with d ∣ q, (d:ℝ) := by
  have he : {d ∈ h.divisors | d ∣ q} = {d ∈ q.divisors | d ∣ h} := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hh.ne', and_comm]
  rw [he, sum_filter, ← Nat.sum_div_divisors q (fun d => if d ∣ h then (d:ℝ) else 0),
    ram_formula q h hq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  have hμ : ‖(moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n := d))
  by_cases hd : q / d ∣ h
  · simp only [hd, if_true, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) hμ
  · simp [hd]

end E821
