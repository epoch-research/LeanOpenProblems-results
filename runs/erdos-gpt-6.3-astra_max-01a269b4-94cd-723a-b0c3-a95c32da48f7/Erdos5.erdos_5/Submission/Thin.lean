import Submission.Live

/-!
# Thinning by choosing residue classes

At each new prime we choose a single residue class to remove from all the surviving
sets. The normalized counts have mean-zero increments, so the sum of the squared
errors can be controlled by the sum of the squared increment bounds.
-/

open Finset Real

namespace Erdos5.Sift

/-- The change in the normalized count when the shifts congruent to `r` are removed. -/
private noncomputable def increment (S : Finset ℕ) (p r : ℕ) : ℝ :=
  ((S.card : ℝ) / p - (S.filter fun h => h % p = r).card) / den p

private lemma sum_increment (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, increment S p r = 0 := by
  have hc : (S.card : ℝ) = ∑ r ∈ range p, ((S.filter fun h => h % p = r).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := S) (t := range p) (f := fun h => h % p)
      (fun h _ => mem_range.mpr (Nat.mod_lt h hp))
  unfold increment
  rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hp).ne', ← hc, sub_self, zero_div]

/-- In a fixed residue class, the quotient by `p` determines the shift. -/
private lemma fiber_bound {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Icc 0 N) (p r : ℕ) :
    (S.filter fun h => h % p = r).card ≤ N / p + 1 := by
  rw [← card_range (N / p + 1)]
  refine card_le_card_of_injOn (fun h => h / p) ?_ ?_
  · intro h hh
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (hS (mem_filter.mp hh).1)).2))
  · intro a ha b hb he
    have hm := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    change a / p = b / p at he
    calc
      a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
      _ = b % p + p * (b / p) := by rw [hm, he]
      _ = b := Nat.mod_add_div b p

private lemma increment_sq {S : Finset ℕ} {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N)
    (hS : S ⊆ Icc 0 N) (r : ℕ) :
    (increment S p r)^2 ≤ (2 * (N : ℝ))^2 * (1 / ((p : ℝ) * den p))^2 := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmean : (S.card : ℝ) / p ≤ 2 * N / p := by
    apply div_le_div_of_nonneg_right _ hp'.le
    have h := card_le_card hS
    rw [Nat.card_Icc] at h
    exact_mod_cast (show S.card ≤ 2 * N by omega)
  have hcount : ((S.filter fun h => h % p = r).card : ℝ) ≤ 2 * N / p := by
    calc
      _ ≤ ((N / p + 1 : ℕ) : ℝ) := by exact_mod_cast fiber_bound hS p r
      _ ≤ (N : ℝ) / p + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add Nat.cast_div_le le_rfl
      _ ≤ _ := by
        have h := (one_le_div hp').mpr (Nat.cast_le.mpr hpN)
        rw [mul_div_assoc]
        linarith
  rw [show (2 * (N : ℝ))^2 * (1 / ((p : ℝ) * den p))^2 = (2 * N / p / den p)^2 by ring]
  unfold increment
  apply sq_le_sq'
  · rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (den_pos p).le
    linarith [show 0 ≤ (S.card : ℝ) / p by positivity]
  · exact div_le_div_of_nonneg_right
      ((sub_le_self _ (Nat.cast_nonneg _)).trans hmean) (den_pos p).le

/-- Choose one class for the whole family by averaging the sum of squares. -/
private lemma pick_class {I : Finset ℕ} {S : ℕ → Finset ℕ} {p N : ℕ}
    (hp : 0 < p) (hpN : p ≤ N) (hS : ∀ i ∈ I, S i ⊆ Icc 0 N) (x : ℕ → ℝ) :
    ∃ r ∈ range p, (∑ i ∈ I, (x i + increment (S i) p r)^2) ≤
      ∑ i ∈ I, ((x i)^2 + (2 * (N : ℝ))^2 * (1 / ((p : ℝ) * den p))^2) := by
  refine exists_le_of_sum_le ⟨0, mem_range.mpr hp⟩ ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  simp_rw [add_sq (x i)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_increment _ hp,
    mul_zero, add_zero, sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun r _ => increment_sq hp hpN (hS i hi) r)

private lemma small_next {z : ℕ} (hp : (z + 1).Prime) :
    small (z + 1) = insert (z + 1) (small z) := by
  simp [small, range_add_one (n := z + 1), filter_insert, hp]

private lemma update_count {z : ℕ} (hp : (z + 1).Prime) (S : Finset ℕ) (r : ℕ) :
    ((S.filter fun h => ¬ h % (z + 1) = r).card : ℝ) / den (z + 1) =
      (S.card : ℝ) / den z + increment S (z + 1) r := by
  have hd : den (z + 1) = (1 - 1 / ((z + 1 : ℕ) : ℝ)) * den z := by
    rw [den, small_next hp, prod_insert (by simp [mem_small]), den]
  have he : (S.card : ℝ) / den z =
      S.card * (1 - 1 / ((z + 1 : ℕ) : ℝ)) / den (z + 1) := by
    rw [div_eq_div_iff (den_pos z).ne' (den_pos _).ne', hd, mul_assoc]
  rw [he, increment, ← add_div, mul_sub, mul_one, ← mul_div_assoc, mul_one]
  have hc : ((S.filter fun h => h % (z + 1) = r).card : ℝ) +
      (S.filter fun h => ¬ h % (z + 1) = r).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun h => h % (z + 1) = r)
  congr 1
  linarith

/-- Realize the chosen class by a translate, retaining all earlier congruences. -/
private lemma lift_class {z r : ℕ} (hp : (z + 1).Prime) (hr : r ∈ range (z + 1)) (u : ℕ) :
    ∃ v : ℕ, (∀ q ∈ small z, q ∣ u → q ∣ v) ∧
      ∀ S, ((live S v (z + 1)).card : ℝ) / den (z + 1) =
        ((live S u z).card : ℝ) / den z + increment (live S u z) (z + 1) r := by
  have hco : (∏ q ∈ small z, q).Coprime (z + 1) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    obtain ⟨hq, hqz⟩ := mem_small.mp hq
    exact (Nat.coprime_primes hq hp).mpr (by omega)
  obtain ⟨v, hv, hvr⟩ := Nat.chineseRemainder hco u (z + 1 - r)
  refine ⟨v, fun q hq => (hv.dvd_iff (dvd_prod_of_mem (fun t => t) hq)).mpr, fun S => ?_⟩
  have hd : z + 1 ∣ v + r := by
    apply ((hvr.add_right r).dvd_iff (dvd_refl _)).mpr
    rw [Nat.sub_add_cancel (mem_range.mp hr).le]
  have hbad (h : ℕ) : z + 1 ∣ v + h ↔ h % (z + 1) = r := by
    have hzero := Nat.modEq_zero_iff_dvd.mpr hd
    have hiff : v + h ≡ 0 [MOD z + 1] ↔ h ≡ r [MOD z + 1] :=
      ⟨fun e => Nat.ModEq.add_left_cancel' v (e.trans hzero.symm),
       fun e => (e.add_left v).trans hzero⟩
    rw [← Nat.modEq_zero_iff_dvd, hiff, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)]
  have hold (h : ℕ) : (∀ q ∈ small z, ¬ q ∣ v + h) ↔ (∀ q ∈ small z, ¬ q ∣ u + h) :=
    forall_congr' fun q => forall_congr' fun hq =>
      not_congr ((hv.add_right h).dvd_iff (dvd_prod_of_mem (fun t => t) hq))
  have hl : live S v (z + 1) = (live S u z).filter fun h => ¬ h % (z + 1) = r := by
    ext h
    simp only [live, mem_filter, small_next hp, forall_mem_insert, hbad, hold]
    tauto
  rw [hl, update_count hp]

/-- For a single set choose the initial sieve translate by greedy averaging. -/
theorem thin_one (S : Finset ℕ) (P : ℕ) :
    ∃ u : ℕ, ((live S u P).card : ℝ) / den P ≤ (S.card : ℝ) := by
  induction P with
  | zero =>
    have hz : small 0 = ∅ := eq_empty_of_forall_notMem fun _ h =>
      (mem_small.mp h).1.pos.not_ge (mem_small.mp h).2
    exact ⟨0, by simp [live, den, hz]⟩
  | succ z ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases hp : (z + 1).Prime
    · obtain ⟨r,hr,he⟩ := exists_le_of_sum_le (f := increment (live S u z) (z + 1))
        (g := fun _ => 0) ⟨0, mem_range.mpr hp.pos⟩ (by simp [sum_increment _ hp.pos])
      obtain ⟨v,_,hv⟩ := lift_class hp hr u
      exact ⟨v, (hv S).trans_le ((add_le_of_nonpos_right he).trans hu)⟩
    · have hs : small (z + 1) = small z := by
        simp [small, range_add_one (n := z + 1), filter_insert, hp]
      exact ⟨u, by simpa only [live, den, hs] using hu⟩

/-- Induct with the sum of squared errors as the potential. -/
private lemma thin_sum {I : Finset ℕ} {A : ℕ → Finset ℕ} {N P z : ℕ} (w : ℕ)
    (hP : P ≤ z) (hz : z ≤ N) (hA : ∀ i ∈ I, A i ⊆ Icc 0 N) :
    ∃ u : ℕ,
      (∑ i ∈ I, (((live (A i) u z).card : ℝ) / den z -
        ((live (A i) w P).card : ℝ) / den P)^2) ≤
      I.card * (2 * (N : ℝ))^2 * ∑ p ∈ Ioc P z, (1 / ((p : ℝ) * den p))^2 := by
  induction z, hP using Nat.le_induction with
  | base => exact ⟨w, by simp⟩
  | succ z hP ih =>
    obtain ⟨u, hsum⟩ := ih (Nat.le_of_succ_le hz)
    rw [← insert_Ioc_right_eq_Ioc_add_one hP, sum_insert (by simp), add_comm (G := ℝ), mul_add]
    by_cases hp : (z + 1).Prime
    · let x (i : ℕ) := ((live (A i) u z).card : ℝ) / den z -
        ((live (A i) w P).card : ℝ) / den P
      have hS : ∀ i ∈ I, live (A i) u z ⊆ Icc 0 N :=
        fun i hi => (filter_subset _ _).trans (hA i hi)
      obtain ⟨r, hr, hpot⟩ := pick_class (S := fun i => live (A i) u z) hp.pos hz hS x
      obtain ⟨v, _, he⟩ := lift_class hp hr u
      refine ⟨v, ?_⟩
      · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_assoc] at hpot
        simp_rw [he, add_sub_right_comm]
        exact hpot.trans (add_le_add hsum le_rfl)
    · have hs : small (z + 1) = small z := by
        simp [small, range_add_one (n := z + 1), filter_insert, hp]
      have hd : den (z + 1) = den z := by rw [den, hs, den]
      have hl (S) : live S u (z + 1) = live S u z := by simp only [live, hs]
      refine ⟨u, ?_⟩
      simp_rw [hl, hd]
      exact hsum.trans (le_add_of_nonneg_right (by positivity))

/-- Simultaneously thin the sets starting from translate `w` for the primes through `P`. -/
theorem thin {I : Finset ℕ} {A : ℕ → Finset ℕ} {N P z : ℕ} (w : ℕ)
    (hP : P ≤ z) (hz : z ≤ N) (hA : ∀ i ∈ I, A i ⊆ Icc 0 N) :
    ∃ u : ℕ, ∀ i ∈ I,
      (((live (A i) u z).card : ℝ) / den z - ((live (A i) w P).card : ℝ) / den P)^2 ≤
        I.card * (2 * (N : ℝ))^2 * ∑ p ∈ Ioc P z, (1 / ((p : ℝ) * den p))^2 := by
  obtain ⟨u, hsum⟩ := thin_sum w hP hz hA
  refine ⟨u, fun i hi => le_trans ?_ hsum⟩
  apply single_le_sum _ hi
  exact fun _ _ => sq_nonneg _

end Erdos5.Sift
