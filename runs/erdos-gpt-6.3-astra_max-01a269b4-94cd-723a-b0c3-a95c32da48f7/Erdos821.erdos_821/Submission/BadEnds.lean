import Submission.Risk
import Submission.Arc

/-! Loss from an exceptional label at either end of a resampled edge. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

/-- On a primitive progression the paying positions form at most one residue
class, so their quotients by the ticket modulus distinguish them. -/
private lemma ticket_progression (ok : b.RiskOK ι P l B h Z) (A : Finset ι) (s : b.Labels ι)
    {J : Finset ℕ} (hj : J ⊆ Ico Z (2*Z)) {p : ℕ} (hp : p.Coprime (b.prod A s)) (d w : ℕ) :
    ∑ u ∈ J, b.ticket A s (p*(u+d)+w) ≤ 3 * (Z:ℝ) := by
  let q := b.prod A s
  let S := J.filter fun u => Set.InjOn s A ∧ q ∣ p*(u+d)+w
  have hc : S.card ≤ 2*Z/q+1 := by
    refine le_trans ?_ (card_range (2*Z/q+1)).le
    refine card_le_card_of_injOn (fun u => u / q) ?_ ?_
    · intro u hu
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ico.mp (hj (mem_filter.mp hu).1)).2.le))
    · intro u hu v hv he
      have hm : p*(u+d)+w ≡ p*(v+d)+w [MOD q] :=
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hu).2.2).trans
          (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hv).2.2).symm
      exact Nat.ext_div_modEq he (Nat.ModEq.add_right_cancel' d
        (Nat.ModEq.cancel_left_of_coprime hp.symm (Nat.ModEq.add_right_cancel' w hm)))
  have hs : S.card * q ≤ 3*Z := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [add_mul, one_mul]
    have hq : q ≤ Z := ok.hpr s A
    have := Nat.div_mul_le_self (2*Z) q
    omega
  unfold ticket
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact_mod_cast hs

/-- Average one ticket pointwise, retaining the progression estimate on the
other ticket. The fixed endpoint `z` is the one charged for trouble. -/
private lemma end_average (ok : b.RiskOK ι P l B h Z) (I U V : Finset ι)
    (s z : b.Labels ι) (J : Finset ℕ) (x y : ℕ → ℕ → ℕ)
    (hx : ∀ w ∈ b.shifts B I s, ∀ u ∈ J, 0 < x w u ∧ x w u ≤ 8*Z^2)
    (hy : ∀ w ∈ b.shifts B I s, ∑ u ∈ J, b.ticket U z (y w u) ≤ 3 * (Z:ℝ)) :
    (b.labels ι).r (fun t => ∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ *
      ∑ u ∈ J, b.ticket U z (y w u) * b.ticket V t (x w u) * b.trouble l z) ≤
      P * (3 * Z * P * b.trouble l z) := by
  have hP : 0 ≤ P := by linarith [ok.big]
  have ht := b.trouble_nn l z
  simp only [Law.r_sum, Law.r_mul, Law.r_mul']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((b.coeff_sum_bound B I s).trans ok.hcoef) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hy w hw) hP)
  rw [sum_mul]
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (b.ticket_nn ..)
  exact RiskOK.ticket b ok V _ (hx w hw u hu).1 (hx w hw u hu).2

private lemma end_loss (ok : b.RiskOK ι P l B h Z) {F : b.Labels ι → ℝ}
    (hf : ∀ z, F z ≤ P * (3 * Z * P * b.trouble l z)) :
    (b.labels ι).r F ≤ (Z:ℝ)/P^120 := by
  have hP : 0 < P := by linarith [ok.big]
  have hZ : 0 < Z := ok.hZ
  refine ((b.labels ι).mono hf).trans ?_
  rw [Law.r_mul, Law.r_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ok.hg (by positivity)) hP.le).trans ?_
  grow [show 3 ≤ P by linarith [ok.big], show 1 ≤ P by linarith [ok.big]]

theorem loss_src (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (hi : Disjoint T I)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) :
    b.loss B h T I J (fun _ _ s _ _ _ => b.trouble l s) ≤ (Z:ℝ)/P^120 := by
  have _ := hi -- Only the reverse estimate needs disjointness.
  unfold loss
  refine b.end_loss ok fun s => ?_
  rw [Links.r_link]
  simp only [tickets, b.ticket_put (T∪I) (T∪I) _ _ _ (Subset.refl _)]
  refine b.end_average ok I T (T∪I) s s J (b.dest h I s) (fun _ u => u)
    (fun w hw u hu => RiskOK.dest_size b ok I s u w (hj hu) hw) ?_
  intro w _
  simpa only [one_mul, add_zero] using
    b.ticket_progression ok T s hj (Nat.coprime_one_left _) 0 0

theorem loss_dst (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (hi : Disjoint T I)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) :
    b.loss B h T I J (fun T I s z _ _ =>
      if (b.prod I s).Coprime (b.prod (T∪I) z) then b.trouble l z else 0) ≤ (Z:ℝ)/P^120 := by
  unfold loss
  rw [Law.r_comm]
  refine b.end_loss ok fun z => ?_
  simp_rw [b.link_symm (T∪I) _ z]
  rw [Links.r_link]
  -- Resample the old T-slots without disturbing the slope on I.
  refine (Law.r_put (fun _ : ι => b.law) T _).symm.le.trans ?_
  refine le_trans ?_ ((b.labels ι).r_const _).le
  refine (b.labels ι).mono fun s => ?_
  have hp (t : b.Labels ι) : b.prod I (Law.put (T∪I) z (Law.put T s t)) = b.prod I s := by
    rw [b.prod_put' subset_union_right, b.prod_put hi.symm]
  simp only [tickets, b.ticket_put T (T∪I) _ _ _ subset_union_left,
    b.ticket_put T T _ _ _ (Subset.refl _), shifts, coeff, dest, hp]
  by_cases hc : (b.prod I s).Coprime (b.prod (T∪I) z)
  · simp only [if_pos hc, mul_comm (b.ticket T _ _) (b.ticket (T∪I) z _)]
    refine b.end_average ok I (T∪I) T s z J (fun _ u => u) (b.dest h I s) ?_
      (fun w _ => b.ticket_progression ok (T∪I) z hj hc h w)
    intro _ _ u hu
    obtain ⟨ha,hb⟩ := mem_Ico.mp (hj hu)
    have hz : 0 < Z := ok.hZ
    exact ⟨hz.trans_le ha, by nlinarith⟩
  · simp only [if_neg hc, mul_zero, sum_const_zero, Law.r_const]
    have hP : 0 < P := by linarith [ok.big]
    have := b.trouble_nn l z
    positivity

end E821.Band
