import Submission.PadSetup

/-! Normalization, independence, and the change of measure for the divisor law. -/
noncomputable section
namespace ET.Pad
open Finset Real

variable {Q S T : Finset ℕ} {q : ℕ}

lemma period_sub (h : S ⊆ Q) : period S ∣ period Q :=
  prod_dvd_prod_of_subset _ _ _ h

lemma coprime_period (h : Safe Q) (h' : Safe T) (hd : Disjoint Q T) :
    (period Q).Coprime (period T) := by
  exact Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦
    (Nat.coprime_primes (h.prime p hp) (h'.prime q hq)).mpr fun he ↦
      (disjoint_left.mp hd hp) (he.symm ▸ hq)

lemma period_dvd (h : Safe S) {x : ℕ} : period S ∣ x ↔ ∀ p ∈ S, p ∣ x := by
  refine ⟨fun hd _ hp ↦ (dvd_period hp).trans hd, ?_⟩
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert p S hp ih =>
    intro hx
    have hS : Safe S := h.sub (subset_insert _ _)
    have hcop : Nat.Coprime p (period S) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes (h.prime _ (mem_insert_self ..)) (hS.prime q hq)).mpr
        (fun h ↦ hp (h.symm ▸ hq))
    rw [period, prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd (hx _ (mem_insert_self ..))
      (ih hS fun q hq ↦ hx q (mem_insert_of_mem hq))

lemma size_nonneg (h : Safe S) : 0 ≤ size S := log_nonneg (Nat.one_le_cast.mpr h.pos)

lemma size_eq (h : Safe S) : size S = ∑ p ∈ S, log p := by
  rw [size, period, Nat.cast_prod, log_prod]
  exact fun p hp ↦ Nat.cast_ne_zero.mpr (h.prime p hp).ne_zero

lemma size_insert (h : Safe Q) (hp : q ∉ Q) (hq : 0 < q) :
    size (insert q Q) = log q + size Q := by
  rw [size, size, period, prod_insert hp, Nat.cast_mul, ← period,
    log_mul (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr h.pos.ne')]

lemma coin_prod (Q : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ S ∈ Q.powerset, ∏ q ∈ Q, if q ∈ S then u q else v q) = ∏ q ∈ Q, (u q + v q) := by
  rw [prod_add]
  refine sum_congr rfl fun S hS ↦ ?_
  have e₁ : Q.filter (· ∈ S) = S := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h ↦ ⟨mem_powerset.mp hS h, h⟩⟩
  have e₂ : Q.filter (· ∉ S) = Q \ S := by ext; simp
  rw [prod_ite, e₁, e₂]

lemma coins_sum (Q : Finset ℕ) (w : ℕ → ℝ) : ∑ S ∈ Q.powerset, coins Q w S = 1 := by
  simpa [coins] using coin_prod Q w (fun q ↦ 1 - w q)

lemma prior_sum (Q : Finset ℕ) : ∑ S ∈ Q.powerset, prior Q S = 1 := coins_sum ..
lemma post_sum (Q : Finset ℕ) (x : ℕ) : ∑ S ∈ Q.powerset, post Q x S = 1 := coins_sum ..

lemma prob_range (q : ℕ) : 0 ≤ prob q ∧ prob q ≤ 1 := by
  have := A_pos
  unfold prob
  exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩

lemma bias_range (x q : ℕ) : 0 ≤ bias x q ∧ bias x q ≤ 1 := by
  have := A_pos
  unfold bias
  split
  · exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  · norm_num

lemma prior_nonneg (Q S : Finset ℕ) : 0 ≤ prior Q S := by
  apply prod_nonneg
  intro q hq
  split
  · exact (prob_range q).1
  · exact sub_nonneg.mpr (prob_range q).2

lemma post_nonneg (Q : Finset ℕ) (x : ℕ) (S : Finset ℕ) : 0 ≤ post Q x S := by
  apply prod_nonneg
  intro q hq
  split
  · exact (bias_range x q).1
  · exact sub_nonneg.mpr (bias_range x q).2

lemma factor_pos (hq : 0 < q) (x : ℕ) : 0 < factor q x := by
  have := A_pos
  unfold factor
  split <;> positivity

lemma den_pos (h : Safe Q) (x : ℕ) : 0 < den Q x :=
  prod_pos fun _ hq ↦ factor_pos (h.prime _ hq).pos x

lemma den_periodic (Q : Finset ℕ) : Function.Periodic (den Q) (period Q) := by
  intro x
  refine prod_congr rfl fun q hq ↦ ?_
  simp only [factor, ← Nat.dvd_add_iff_left (dvd_period hq)]

lemma post_periodic (Q : Finset ℕ) : Function.Periodic (post Q) (period Q) := by
  intro x
  funext S
  refine prod_congr rfl fun q hq ↦ ?_
  simp only [bias, ← Nat.dvd_add_iff_left (dvd_period hq)]

lemma avg_dvd (hq : 0 < q) (a b : ℝ) :
    (avg q fun x ↦ if q ∣ x then a else b) = (a + ((q:ℝ)-1)*b)/q := by
  have h (x : ℕ) (hx : x ∈ Ioc 0 q) : q ∣ x ↔ x = q := by
    obtain ⟨h0,h1⟩ := mem_Ioc.mp hx
    exact ⟨fun h ↦ le_antisymm h1 (Nat.le_of_dvd h0 h), fun he ↦ he.symm ▸ dvd_refl q⟩
  have hh : (avg q fun x ↦ if q ∣ x then a else b) =
      avg q (fun x ↦ (if x = q then a - b else 0) + b) := by
    refine avg_congr fun x hx ↦ ?_
    simp only [h x hx]; split <;> ring
  rw [hh, avg, sum_add_distrib, sum_ite_eq', if_pos (mem_Ioc.mpr ⟨hq, le_rfl⟩),
    sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  ring

lemma avg_factor (hq : 0 < q) : avg q (factor q) = 1 := by
  have := A_pos
  unfold factor
  simp only [mul_avg, avg_dvd hq]
  field_simp
  ring

lemma avg_den (h : Safe Q) : avg (period Q) (den Q) = 1 := by
  have hp (q : ℕ) : Function.Periodic (factor q) q := by intro x; simp [factor]
  unfold den
  rw [product_means Q h.prime factor (fun _ _ ↦ hp _)]
  exact prod_eq_one fun q hq ↦ avg_factor (h.prime q hq).pos

end ET.Pad
