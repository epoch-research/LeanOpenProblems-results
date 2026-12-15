import Submission.Risk
import Submission.Arc

/-! Counting prime collisions at the two ends of a shift. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

private def clash (S : Finset b.Pr) (x : ℕ) : ℝ :=
  if Disjoint S (b.marks x) then 0 else 1

/-- For each prime, a collision fixes the residue of the varying argument.
Its quotient by that prime therefore distinguishes all the collisions. -/
private lemma clash_count (ok : b.RiskOK ι P l B h Z) (S : Finset b.Pr)
    (hc : (S.card : ℝ) ≤ 2*P) {N : ℕ} (hn : P^150 ≤ (N:ℝ))
    (A : Finset ℕ) (ha : ∀ i ∈ A, i ≤ 2*N) (d : ℕ) :
    ∑ i ∈ A, b.clash S (d+i) ≤ (N:ℝ)/P^148 := by
  have hP : 0 < P := by linarith [ok.big]
  have hN : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn
  calc
    _ ≤ ∑ i ∈ A, ∑ p ∈ S, if p.val ∣ d+i then (1:ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_boole, clash]
      split
      · positivity
      · rename_i hd
        obtain ⟨p,hp,hm⟩ := not_disjoint_iff.mp hd
        exact Nat.one_le_cast.mpr (card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,(b.marks_mem _ p).mp hm⟩⟩)
    _ ≤ ∑ _p ∈ S, 3*(N:ℝ)/P^150 := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [sum_boole]
      have hk : (A.filter fun i => p.val ∣ d+i).card ≤ 2*N/p.val + 1 := by
        refine le_trans ?_ (card_range (2*N/p.val + 1)).le
        refine card_le_card_of_injOn (fun i => i / p.val) ?_ ?_
        · intro i hi
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha i (mem_filter.mp hi).1)))
        · intro i hi j hj he
          exact Nat.ext_div_modEq he (Nat.ModEq.add_left_cancel' d
            ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
              (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm))
      have hp : P^150 ≤ (p.val:ℝ) :=
        (pow_le_pow_right₀ (by linarith [ok.big]) (by decide : 150 ≤ 200)).trans (ok.hmin _ p.property)
      have hm : ((2*N/p.val:ℕ):ℝ) * p.val ≤ 2*N := by exact_mod_cast Nat.div_mul_le_self (2*N) p.val
      refine (Nat.cast_le.mpr hk).trans ?_
      rw [le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hn, (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (2*N/p.val))).trans hm]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      grow [show 2*3 ≤ P by linarith [ok.big]]

private lemma clash_shifts (ok : b.RiskOK ι P l B h Z) (I : Finset ι) (hi : I ≠ ∅)
    (s : b.Labels ι) (u : ℕ) (S : Finset b.Pr) (hc : (S.card:ℝ) ≤ 2*P) :
    ∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * b.clash S (b.dest h I s w u) ≤ P/P^148 := by
  have hP : 0 < P := by linarith [ok.big]
  have hB : (B:ℝ)^40 ≤ P := by linarith [ok.hcoef]
  let R := rad B (b.prod I s)
  have hr : P^150 ≤ (R:ℝ) := ok.hrs s I (nonempty_iff_ne_empty.mpr hi)
  have hR : 0 < (R:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hk := b.clash_count ok S hc hr (Icc 1 R)
    (fun i hi => (mem_Icc.mp hi).2.trans (by omega)) (b.prod I s * (u+h))
  simp only [shifts, coeff, if_neg hi, dest]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hk (show 0 ≤ P/R by positivity)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (by unfold clash; split <;> simp)
    have hf := filt_bound (B^20) R w
    rw [Nat.cast_pow, ← pow_mul] at hf
    exact hf.trans (div_le_div_of_nonneg_right hB (by positivity))
  · rw [← mul_div_assoc, div_mul_cancel₀ _ hR.ne']

/-- Total shift weight of positions with a prime collision. -/
theorem clear_count (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (s : b.Labels ι)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) :
    (∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * ∑ u ∈ J,
      (if b.clear T s u (b.dest h I s w u) then (0:ℝ) else 1)) ≤ (Z:ℝ)/P^130 := by
  have hp : 1 ≤ P := by linarith [ok.big]
  have hP : 0 < P := zero_lt_one.trans_le hp
  have hz : 0 < Z := ok.hZ
  have hZ : P^150 ≤ (Z:ℝ) := (pow_le_pow_right₀ hp (by decide : 150 ≤ 200)).trans ok.hZ'
  let A := b.primes s Tᶜ
  have ha : (A.card:ℝ) ≤ P := by
    refine (Nat.cast_le.mpr ?_).trans ok.hc
    exact card_image_le.trans (card_le_univ _)
  have hits (d : ℕ) : ∑ u ∈ J, b.clash A (d+u) ≤ (Z:ℝ)/P^148 :=
    b.clash_count ok A (by linarith) hZ J (fun u hu => (mem_Ico.mp (hj hu)).2.le) d
  have src : (∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * ∑ u ∈ J, b.clash A u) ≤
      P * ((Z:ℝ)/P^148) := by
    rw [← sum_mul]
    have hu : ∑ u ∈ J, b.clash A u ≤ (Z:ℝ)/P^148 := by simpa using hits 0
    exact mul_le_mul ((b.coeff_sum_bound B I s).trans ok.hcoef) hu
      (sum_nonneg fun _ _ => by unfold clash; split <;> simp) hP.le
  have dst : (∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * ∑ u ∈ J,
      b.clash (A ∪ b.marks u) (b.dest h I s w u)) ≤ P * ((Z:ℝ)/P^148) := by
    by_cases hi : I = ∅
    · -- With no smoothing, a common mark of u and u+h would divide h.
      subst I
      simp only [shifts, coeff, if_true, sum_singleton, norm_one, dest, prod, prod_empty,
        one_mul, add_zero]
      refine le_trans ?_ ((hits h).trans (le_mul_of_one_le_left (by positivity) hp))
      refine sum_le_sum fun u _ => ?_
      have hd : Disjoint (b.marks u) (b.marks (u+h)) := by
        refine disjoint_left.mpr fun p hu hx => ?_
        have hd := (Nat.dvd_add_right ((b.marks_mem _ p).mp hu)).mp ((b.marks_mem _ p).mp hx)
        exact (ok.hmh _ p.property).not_ge (Nat.le_of_dvd ok.hh hd)
      simp only [add_comm h u, clash, disjoint_union_left, hd, and_true, le_refl]
    -- Otherwise fix u and count the bad smoothing shifts.
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _u ∈ J, P/P^148 := by
        refine sum_le_sum fun u hu => b.clash_shifts ok I hi s u _ ?_
        obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp (hj hu)
        have hm : ((b.marks u).card:ℝ) ≤ P := by
          refine (le_add_of_nonneg_left zero_le_one).trans
            (le_trans ?_ (ok.hm u (hz.trans_le hu₁) (by nlinarith)))
          exact le_self_pow₀ (by simp) (Nat.succ_ne_zero _)
        refine (Nat.cast_le.mpr (card_union_le A (b.marks u))).trans ?_
        rw [Nat.cast_add, two_mul]
        exact add_le_add ha hm
      _ ≤ _ := by
        have hc : (J.card:ℝ) ≤ Z := by
          exact_mod_cast (card_le_card hj).trans (by rw [Nat.card_Ico]; omega : (Ico Z (2*Z)).card ≤ Z)
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc P, mul_comm P (Z:ℝ), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine le_trans ?_ ((add_le_add src dst).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (norm_nonneg _)
    by_cases hd : Disjoint (b.primes s Tᶜ) (b.marks u) <;>
      by_cases he : Disjoint (b.primes s Tᶜ ∪ b.marks u) (b.marks (b.dest h I s w u)) <;>
      simp only [clear, clash, A, hd, he, true_and, false_and, if_true, if_false] <;> norm_num
  · rw [← two_mul]
    grow [show 2 ≤ P by linarith [ok.big]]

end E821.Band
