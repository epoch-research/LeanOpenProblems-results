import Submission.Risk

/-! Loss from collisions with the unchanged labels or between the two sets of marks. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

theorem loss_clear (ok : b.RiskOK ι P l B h Z) (T I : Finset ι) (hi : Disjoint T I)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z))
    (hb : ∀ s : b.Labels ι, (∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ * ∑ u ∈ J,
      (if b.clear T s u (b.dest h I s w u) then (0:ℝ) else 1)) ≤ (Z:ℝ)/P^130) :
    b.loss B h T I J (fun T I s _ w u =>
      if b.clear T s u (b.dest h I s w u) then 0 else 1) ≤ (Z:ℝ)/P^120 := by
  have hP : 0 < P := by linarith [ok.big]
  have hZ : 0 < Z := ok.hZ
  refine le_trans ?_ (show P^2 * ((Z:ℝ)/P^130) ≤ (Z:ℝ)/P^120 by
    grow [show 1 ≤ P by linarith [ok.big]])
  -- Resample the row ticket on T; the slope and the collision test stay fixed.
  unfold loss
  refine (Law.r_put (fun _ : ι => b.law) T _).symm.le.trans ?_
  refine le_trans ?_ ((b.labels ι).r_const _).le
  refine (b.labels ι).mono fun s => ?_
  have hp (t : b.Labels ι) : b.primes (Law.put T s t) Tᶜ = b.primes s Tᶜ :=
    image_congr fun _ ht => if_neg (mem_compl.mp ht)
  have hc (t : b.Labels ι) (u x : ℕ) : b.clear T (Law.put T s t) u x ↔ b.clear T s u x := by
    simp only [clear, hp]
  -- The link supplies a separate draw for the destination ticket.
  simp only [Links.r_link, tickets, b.ticket_put T T _ _ _ (Subset.refl _),
    b.ticket_put (T∪I) (T∪I) _ _ _ (Subset.refl _), shifts, coeff, dest,
    b.prod_put hi.symm, hc]
  simp only [Law.r_sum, Law.r_mul, Law.r_mul']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb s) (sq_nonneg P))
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  refine mul_le_mul_of_nonneg_right ?_ (by split <;> simp)
  obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp (hj hu)
  have hx := RiskOK.dest_size b ok I s u w (hj hu) hw
  rw [pow_two]
  exact mul_le_mul (RiskOK.ticket b ok T u (hZ.trans_le hu₁) (by nlinarith))
    (RiskOK.ticket b ok (T∪I) _ hx.1 hx.2)
    ((b.labels ι).nonneg fun _ => b.ticket_nn ..) hP.le

end E821.Band
