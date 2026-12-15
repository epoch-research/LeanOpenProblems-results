import Submission.GMLow
import Submission.GMResidue
import Submission.GMHigh
import Submission.GMSectors
import Submission.GMSieve
import Submission.GMBlock
import Submission.Approx

/-! # Joint sampling of angles and Gaussian units -/
noncomputable section
namespace E773.GM
open Filter Finset

private theorem baseMass_inv {r : ℕ} (hr : 0 < r) : ‖(baseMass r : ℂ)⁻¹‖ ≤ 100 := by
  have h := (normalization r hr).1
  have hp : 0 < baseMass r := lt_of_lt_of_le (by norm_num) h
  rw [norm_inv, Complex.norm_of_nonneg hp.le, inv_le_iff_one_le_mul₀ hp]
  linarith

private theorem factor_simple (p : ℕ) [NeZero p] (x : ZZ) : |factor p x| ≤ (p:ℝ)^2 := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have hp2 : (1:ℝ) ≤ (p:ℝ)^2 := one_le_pow₀ hp
  have hu : (1:ℝ) ≤ (GU.units p).card := by exact_mod_cast GU.card_units_pos p
  rw [factor, dif_pos (NeZero.ne p), abs_sub_le_iff]
  split
  · have h := div_le_self (show 0 ≤ (p:ℝ)^2 by positivity) hu
    have h' : 0 ≤ (p:ℝ)^2 / (GU.units p).card := by positivity
    constructor <;> linarith
  · constructor <;> linarith

private theorem block_simple {q : ℕ} (hq : Squarefree q) (x : ZZ) :
    |block q x| ≤ (q:ℝ)^2 := by
  rw [block, abs_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p:ℝ)^2 := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
      have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      exact factor_simple p x
    _ = _ := by rw [prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

private def test {m : ℕ} (z t : GU.Pair m) : ℂ := if t = z then 1 else 0

private def part (r : ℕ) (j : ℤ) {m : ℕ} (z : GU.Pair m) (q : ℕ) : ℂ :=
  ∑ x ∈ shell r, ((block q x:ℂ) * test z (GU.ofInt m x)) * modeTerm j x

private def wanted (r : ℕ) (j : ℤ) {m : ℕ} (z : GU.Pair m) (q : ℕ) : ℂ :=
  resAvg (m*q) (fun x => (block q x:ℂ) * test z (GU.ofInt m x)) *
    (if j = 0 then (baseMass r:ℂ) else 0)

private def coef {m : ℕ} (z : GU.Pair m) (q : ℕ) (t : GU.Pair (m*q)) : ℂ :=
  let x := liftPair (m*q) t
  (block q x:ℂ) * test z (GU.ofInt m x)

private theorem part_eq (r : ℕ) (j : ℤ) {m q : ℕ} [NeZero m] [NeZero q] (z : GU.Pair m) :
    part r j z q = ∑ t : GU.Pair (m*q), coef z q t * clsSum r 1 j t := by
  unfold part
  rw [← sum_fiberwise _ (GU.ofInt (m*q))]
  refine sum_congr rfl fun t _ => ?_
  rw [clsSum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : GU.ofInt (m*q) x = GU.ofInt (m*q) (liftPair (m*q) t) := by
    rw [(mem_filter.mp hx).2]; simp [GU.ofInt, liftPair]
  have h (d : ℕ) (hd : d ∣ m*q) : GU.ofInt d x = GU.ofInt d (liftPair (m*q) t) := by
    simpa only [GU.red_ofInt] using congrArg (GU.red hd) he
  rw [periodBlock q _ _ (h q (dvd_mul_left _ _)), h m (dvd_mul_right _ _)]
  simp [coef]

private theorem wanted_eq (r : ℕ) (j : ℤ) {m q : ℕ} [NeZero m] [NeZero q] (z : GU.Pair m) :
    wanted r j z q = ∑ t : GU.Pair (m*q), coef z q t *
      (if j = 0 then (baseMass r:ℂ) / ((m*q : ℕ):ℂ)^2 else 0) := by
  rw [wanted, resAvg, dif_pos (NeZero.ne (m*q)), GU.avgPairs, sum_div, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  unfold coef; split <;> ring

private theorem cls_eq (r y : ℕ) (j : ℤ) {m : ℕ} [NeZero m] (z : GU.Pair m) :
    clsSum r (weight r y) j z =
    (∑ q ∈ squarefrees y, part r j z q) * (baseMass r:ℂ)⁻¹ := by
  unfold clsSum part
  rw [sum_comm, sum_mul, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : GU.ofInt m x = z
  · simp only [hx, test, if_true, mul_one, ← sum_mul, weight, sieve, Complex.ofReal_div,
      Complex.ofReal_sum]; ring
  · simp [test, hx]

private theorem main_eq {r y : ℕ} (hr : 0 < r) (j : ℤ) {m : ℕ} [NeZero m] (z : GU.Pair m)
    (h : m ≤ y) : mainTerm j z = (∑ q ∈ squarefrees y, wanted r j z q) * (baseMass r:ℂ)⁻¹ := by
  unfold wanted
  rw [← sum_mul, sieveIdentity y m h (test z)]
  have hp : 0 < baseMass r := lt_of_lt_of_le (by norm_num) (normalization r hr).1
  have hp' : (baseMass r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  by_cases hj : j = 0
  · rw [if_pos hj, mul_assoc, mul_inv_cancel₀ hp', mul_one, GU.avgUnits]
    simp [mainTerm, hj, test, GU.mem_units, ite_div]
  · simp [mainTerm, hj]

variable [Scale]

theorem rawAngles : RawAngles := by
  intro j m _ z hm hj
  rcases ev_cases (fun i => |(j i:ℝ)| ≤ (R i:ℝ)^(1/4:ℝ)) with h|h
  · have h₁ : Close (fun i => clsSum (R i) 1 (j i) (z i))
        (fun i => modeSum (R i) (j i) / (m i:ℂ)^2) := lowResidue j m z hm h
    have h₂ : Close (fun i => modeSum (R i) (j i))
        (fun i => if j i = 0 then (baseMass (R i):ℂ) else 0) := lowTotal sectors j h
    have hd : Mild (vc fun i => ((m i:ℂ)^2)⁻¹) := by
      apply mild_one.mono (vc_nonneg _)
      to_ev; exact .of_forall fun i => by
        rw [norm_inv, norm_pow, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.pos (m i)))
    apply h₁.trans
    refine (h₂.mul_right hd).trans (Close.of_ev ?_)
    exact .of_forall fun i => by split <;> simp [div_eq_mul_inv]
  · have ht := highResidue sectors j m z hm ((h.and hj).mono fun i hi =>
      ⟨le_of_not_ge hi.1,hi.2⟩)
    convert ht using 1
    to_ev
    filter_upwards [h,R_pos] with i hi hr
    have hn : j i ≠ 0 := by intro e; rw [e, Int.cast_zero, abs_zero] at hi; exact hi (by positivity)
    simp [hn]

private theorem part_close (j : ℕ → ℤ) (m q : ℕ → ℕ) [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    (z : ∀ i, GU.Pair (m i)) (hm : Mild (vn m)) (hq : Mild (vn q))
    (hs : ∀ᶠ i in U, Squarefree (q i)) (hj : ∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^50000) :
    Close (fun i => part (R i) (j i) (z i) (q i)) (fun i => wanted (R i) (j i) (z i) (q i)) := by
  simp_rw [part_eq, wanted_eq]
  have hm' : Mild (vn fun i => m i * q i) := by rw [vn_mul]; exact hm.mul hq
  apply Close.sum (fun i => (univ : Finset (GU.Pair (m i * q i))))
  · simp only [card_univ, GU.card_pair, vn_pow]; exact hm'.pow 2
  intro t _
  have ht : Close (fun i => clsSum (R i) 1 (j i) (t i))
      (fun i => if j i = 0 then (baseMass (R i):ℂ) / ((m i*q i : ℕ):ℂ)^2 else 0) :=
    rawAngles j _ t hm' hj
  apply ht.mul_left
  apply (hq.pow 2).mono (vc_nonneg _)
  to_ev
  filter_upwards [hs] with i hi
  dsimp [coef,test]; split
  · rw [mul_one, Complex.norm_real, Real.norm_eq_abs]; exact block_simple hi _
  · rw [mul_zero, norm_zero]; positivity

private theorem cls_close (y : ℕ → ℕ) (hy : Mild (vn y)) (j : ℕ → ℤ)
    (m : ℕ → ℕ) [∀ i, NeZero (m i)] (z : ∀ i, GU.Pair (m i))
    (hm : ∀ᶠ i in U, m i ≤ y i) (hj : ∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^50000) :
    Close (fun i => clsSum (R i) (weight (R i) (y i)) (j i) (z i))
      (fun i => mainTerm (j i) (z i)) := by
  have hm' := hy.mono (vn_nonneg _) (vn_le.mpr hm)
  have he : Close (fun i => ∑ q ∈ squarefrees (y i), part (R i) (j i) (z i) q)
      (fun i => ∑ q ∈ squarefrees (y i), wanted (R i) (j i) (z i) q) := by
    apply Close.sum (fun i => squarefrees (y i))
    · apply hy.mono (vn_nonneg _) (vn_le.mpr _)
      exact .of_forall fun i => (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    intro q hq
    let t i := max (q i) 1
    have : ∀ i, NeZero (t i) := fun i => ⟨by simp [t]⟩
    have ht : ∀ᶠ i in U, t i = q i := hq.mono fun i h =>
      max_eq_left (mem_Icc.mp (mem_filter.mp h).1).1
    have htm : Mild (vn t) := hy.mono (vn_nonneg _) (vn_le.mpr <| by
      filter_upwards [ht,hq] with i hi hh; rw [hi]; exact (mem_Icc.mp (mem_filter.mp hh).1).2)
    have hts : ∀ᶠ i in U, Squarefree (t i) := by
      filter_upwards [ht,hq] with i hi hh; rw [hi]; exact (mem_filter.mp hh).2
    refine (Close.of_ev ?_).trans ((part_close j m t z hm' htm hts hj).trans (Close.of_ev ?_))
    all_goals filter_upwards [ht] with i hi; rw [hi]
  have hM : Mild (vc fun i => (baseMass (R i):ℂ)⁻¹) :=
    (mild_num 100).mono (vc_nonneg _) (vle.mpr <| R_pos.mono fun _ hr => baseMass_inv hr)
  simp_rw [cls_eq]
  exact (he.mul_right hM).trans (Close.of_ev <| (R_pos.and hm).mono fun i hi =>
    (main_eq hi.1 _ _ hi.2).symm)

/-- Sampling tests at a given sieve level, simultaneously. -/
private def Accurate (i y : ℕ) : Prop := ∀ a : ℕ, a+1 ≤ y → ∀ j : ℤ,
  |(j:ℝ)| ≤ (R i:ℝ)^50000 → ∀ z : GU.Pair (a+1),
  ‖clsSum (R i) (weight (R i) y) j z - mainTerm j z‖ * y ≤ 1

private theorem accurate (y : ℕ → ℕ) (hy : Mild (vn y)) : ∀ᶠ i in U, Accurate i (y i) := by
  unfold Accurate
  apply ev_all.mpr
  intro a
  apply ev_imp.mpr
  intro ha
  apply ev_all.mpr
  intro j
  apply ev_imp.mpr
  intro hj
  by_contra h
  obtain ⟨z,hz⟩ := ev_choice ((ev_false h).mono fun i hi => not_forall.mp hi)
  have he := cls_close y hy j (fun i => a i+1) z ha hj
  exact ev_not.mp hz (vle.mp (le_abs_self _ |>.trans (Tiny.mul he hy).lt_one.le))

private theorem angular_of_accuracy (y : ℕ → ℕ) (hy : ¬ Mild (vn y))
    (he : ∀ᶠ i in U, Accurate i (y i)) : Angular (fun i => weight (R i) (y i)) := by
  intro j m _ z hm hj
  have hle := hm.lt_of_big hy
  rw [abs_of_nonneg (vn_nonneg m), abs_of_nonneg (vn_nonneg y)] at hle
  apply (Tiny.of_big hy).mono (vc_nonneg _)
  to_ev
  filter_upwards [vn_le.mp hle.le,hj,he] with i hi hj' he'
  have h (k : ℕ) [NeZero k] (hk : k ≤ y i) (x : GU.Pair k) :
      ‖clsSum (R i) (weight (R i) (y i)) (j i) x - mainTerm (j i) x‖ * y i ≤ 1 := by
    cases k with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ a => exact he' a hk _ hj' _
  have hyp : 0 < (y i:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos _) hi)
  rw [← one_div, le_div_iff₀ hyp]; exact (h _ hi (z i))

private theorem bdd_weight (y : ℕ → ℕ) (hy : ∀ᶠ i in U, y i ≤ R i) :
    BddW (fun i => weight (R i) (y i)) := by
  obtain ⟨k,hk,hb⟩ := blockSize
  refine ⟨fun i => k i * 100,hk.mul (mild_num 100),?_⟩
  filter_upwards [R_pos,hy,hb] with i hr hi hbi
  intro x hx
  have hs : squarefrees (y i) ⊆ squarefrees (R i) :=
    filter_subset_filter _ (Icc_subset_Icc (le_refl _) hi)
  have hw : |sieve (y i) x| ≤ k i := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans (hbi x hx))
  have hc := baseMass_inv hr
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs] at hc
  rw [weight, abs_div, div_eq_mul_inv]
  exact mul_le_mul hw hc (by positivity) ((abs_nonneg _).trans hw)

/-- Signed, symmetric, moderately bounded weights sampling all required angular
modes uniformly on Gaussian units at every moderate modulus. -/
theorem sampling : ∃ W : Weights, BddW W ∧ (∀ᶠ i in U, SymWeight (W i)) ∧ Angular W := by
  obtain ⟨y,hy,he⟩ := beyond_mild accurate
  exact ⟨_,bdd_weight y (he.mono fun _ h => h.1),.of_forall fun _ => sym_weight _ _,
    angular_of_accuracy y hy (he.mono fun _ h => h.2)⟩

end E773.GM
