import Submission.E66PaidMediumCells

/-! # Arithmetic budgets from the single paid product

The bill charges `m` once. The medium degree needs no second tag charge. The second
tag in the price numerator costs one extra polynomial factor, harmless for SubexpBudget.
-/
noncomputable section
namespace E66PaidMedium
open E66Layout E66Calendar E66PhysicalPay E66NearCaps E66Medium Filter Asymptotics

variable {P : SitePlan} {C : Shape} {f : Bill}

/-- The budget actually consumed by the near receiver. -/
theorem near_cost (pay : Paid P C f) : SubexpBudget (fun k => (f.m k : ℝ)*f.b k*(loss f k : ℝ)) := by
  apply subexp_of_polynomial (c := 1) (p := 1)
  filter_upwards [pay.cost] with k hk
  simp only [one_mul,pow_one]
  change (f.m k+1)*(f.b k+1)*(loss f k+1)*(f.p k+1) ≤ k.log2+1 at hk
  have h : f.m k*f.b k*loss f k ≤ k+1 := calc
    _ ≤ (f.m k+1)*(f.b k+1)*(loss f k+1) := by gcongr <;> omega
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos (f.p k))).trans
      (hk.trans (Nat.add_le_add_right (Nat.log2_le_self k) 1))
  exact_mod_cast h

private theorem paid_bounds {k M B J p E : ℕ}
    (hc : (M+1)*(B+1)*(J+1)*(p+1) ≤ k.log2+1) (hE : E ≤ (k.log2+1)*p) :
    degree M B E ≤ 7*(k.log2+1)^2 ∧ budget k M B E J ≤ 108*((k:ℝ)+1)^4 := by
  let r := k.log2+1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have h : M*B*(J+1)*(p+1) ≤ r := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.le_succ M) (Nat.le_succ B)))).trans hc
  have hm : M ≤ r := (Nat.le_succ M).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos B)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos J)).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans hc)))
  have hmb : M*B ≤ r := (Nat.le_mul_of_pos_right _ (Nat.succ_pos J)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans h)
  have hmj : M*B*(J+1)*E ≤ r*r := calc
    _ ≤ M*B*(J+1)*(r*p) := Nat.mul_le_mul_left _ hE
    _ = (M*B*(J+1)*p)*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_succ p)).trans h)
  have hmbe : M*B*E ≤ r*r := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos J))).trans hmj
  constructor
  · unfold degree; change _ ≤ 7*r^2
    nlinarith only [hmbe,hmb,Nat.mul_le_mul_right r hr,hr]
  · have rk : r ≤ k+1 := Nat.add_le_add_right (Nat.log2_le_self k) 1
    have hmj' : M*(M*B*(J+1)*E) ≤ (k+1)^3 := calc
      _ ≤ (k+1)*((k+1)*(k+1)) := Nat.mul_le_mul (hm.trans rk) (hmj.trans (Nat.mul_le_mul rk rk))
      _ = _ := by ring
    have price : (M:ℝ)*((M:ℝ)*B*((J:ℝ)+1)*E) ≤ ((k:ℝ)+1)^3 := by exact_mod_cast hmj'
    have mb : (M:ℝ)*B ≤ ((k:ℝ)+1)^3 := by exact_mod_cast (hmb.trans rk).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    have extra : (M:ℝ)^2*B*(max 1 (J:ℝ))*E ≤ ((k:ℝ)+1)^3 := calc
      _ ≤ (M:ℝ)^2*B*((J:ℝ)+1)*E := by gcongr; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) J]) (by linarith)
      _ = (M:ℝ)*((M:ℝ)*B*((J:ℝ)+1)*E) := by ring
      _ ≤ _ := price
    unfold budget
    calc _ ≤ (4*((k:ℝ)+1)^3+32*((k:ℝ)+1)^3)*(3*((k:ℝ)+1)) := by
              apply mul_le_mul _ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity) (by positivity)
              linarith only [mb,extra]
         _ = _ := by ring

/-- Counting the epochs uses `Paid.count`; the growth of the degree and of the
price numerator both follow from `Paid.cost`, not extra conditions on the clock. -/
theorem medium_slow (pay : Paid P C f) :
    Slow f.m f.b (fun k => E66Time.first C.count (k.log2+1)) (fun k => (loss f k : ℝ)) := by
  have bounds := (pay.cost.and pay.count).mono fun k hk => paid_bounds hk.1 (first_le hk.2)
  refine ⟨subexp_of_polynomial (bounds.mono (fun _ h => h.2)), IsBigO.trans_isLittleO ?_ quadScale_isLittleO_depth⟩
  apply isBigO_iff.mpr
  refine ⟨7,bounds.mono ?_⟩
  intro k h
  simp only [quadScale,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((k.log2:ℝ)+1)),Nat.abs_cast]
  exact_mod_cast h.1

end E66PaidMedium
