import Submission.Data

/-! # Counting the parameters of the full form

The mean gcd on the square shell is bounded by a harmonic sum. For each
coefficient pair, the same gcd controls all four one-coordinate fibers.
The cut discards only parameters on axes and diagonals of the two boxes.
-/
noncomputable section
open Filter Finset
namespace E773

private theorem pc_mem_box {T : ℕ} {p : ZZ} :
    p ∈ box T ↔ p.1.natAbs ≤ T ∧ p.2.natAbs ≤ T := by
  simp only [box, mem_product, bs, mem_Icc]
  omega

private theorem pc_card_bs (T : ℕ) : (bs T).card = 2*T+1 := by
  rw [bs, Int.card_Icc]
  omega

private theorem pc_card_box (T : ℕ) : (box T).card = (2*T+1)^2 := by
  rw [box, card_product, pc_card_bs, sq]

/-! ## Average gcd -/

private theorem gcd_range {r : ℕ} (p : ZZ) (hp : p ∈ shell r) :
    p.1.gcd p.2 ∈ Icc 1 (2*r) := by
  have h := (mem_filter.mp hp).2
  rw [Int.gcd_def, mem_Icc]
  by_cases h₁ : p.1.natAbs = 0
  · rw [h₁, Nat.gcd_zero_left]
    omega
  · have hl := Nat.gcd_pos_of_pos_left p.2.natAbs (Nat.pos_of_ne_zero h₁)
    have hu := Nat.gcd_le_left p.2.natAbs (Nat.pos_of_ne_zero h₁)
    omega

-- Both coordinates on the gcd-g fiber come from a smaller square by dilation.
private theorem gcd_card_le (r g : ℕ) (hg : 0 < g) :
    ((shell r).filter fun p => p.1.gcd p.2 = g).card ≤ (2*(2*r/g)+1)^2 := by
  rw [← pc_card_box]
  refine le_trans (b := ((box (2*r/g)).image fun a => ((g:ℤ)*a.1, (g:ℤ)*a.2)).card)
    (card_le_card ?_) card_image_le
  intro p hp
  obtain ⟨hs, he⟩ := mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := pc_mem_box.mp (mem_filter.mp hs).1
  obtain ⟨u, hu⟩ : (g:ℤ) ∣ p.1 := he ▸ Int.gcd_dvd_left _ _
  obtain ⟨v, hv⟩ : (g:ℤ) ∣ p.2 := he ▸ Int.gcd_dvd_right _ _
  refine mem_image.mpr ⟨(u,v), pc_mem_box.mpr ?_, Prod.ext hu.symm hv.symm⟩
  simp only [hu, hv, Int.natAbs_mul, Int.natAbs_natCast] at h₁ h₂
  simp only [Nat.le_div_iff_mul_le hg, mul_comm _ g]
  exact ⟨h₁,h₂⟩

private theorem gcd_sum_le (r : ℕ) :
    (∑ p ∈ shell r, (p.1.gcd p.2 : ℝ)) ≤ 36 * (r:ℝ)^2 * (1 + Real.log (2*r)) := by
  have hH : (harmonic (2*r) : ℝ) ≤ 1 + Real.log (2*r) := by
    simpa using harmonic_le_one_add_log (2*r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hH (by positivity))
  rw [← sum_fiberwise_of_maps_to (g := fun p : ZZ => p.1.gcd p.2) (gcd_range (r:=r)),
    harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hg₁,hg₂⟩ := mem_Icc.mp hg
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg₁
  have hmul : (2*(2*r/g)+1) * g ≤ 6*r := by
    rw [add_mul, one_mul, mul_assoc]
    have := Nat.div_mul_le_self (2*r) g
    omega
  have hreal : ((2*(2*r/g)+1 : ℕ) : ℝ) * g ≤ 6*(r:ℝ) := by exact_mod_cast hmul
  rw [Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, le_div_iff₀ hg']
  calc
    _ = (((shell r).filter fun p => p.1.gcd p.2 = g).card : ℝ) * g * g := by
      rw [← nsmul_eq_mul, ← sum_const]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ ≤ (((2*(2*r/g)+1)^2 : ℕ) : ℝ) * g * g := by
      gcongr
      exact gcd_card_le r g hg₁
    _ = (((2*(2*r/g)+1 : ℕ) : ℝ) * g)^2 := by rw [Nat.cast_pow]; ring
    _ ≤ (6*(r:ℝ))^2 := by gcongr
    _ = _ := by ring

private theorem log_R_mild [Scale] : Mild (val fun i => Real.log (R i)) := by
  apply mild_of_rpow
  intro s hs
  have ht : Tendsto (fun i => (R i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp R_grows
  to_ev
  filter_upwards [ht.eventually (isLittleO_log_rpow_atTop hs).eventuallyLE] with i hi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (R i)) s)] using hi

/-- The shell gcd weight costs only a moderate factor over the shell size scale. -/
theorem shell_gcd [Scale] :
    (val fun i => ∑ p ∈ shell (R i), (p.1.gcd p.2 : ℝ)) ≪ₛ qH := by
  apply SLe.intro ((mild_const 36).mul ((mild_one.add (mild_const (Real.log 2))).add log_R_mild))
  · exact val_nonneg fun i => sum_nonneg fun _ _ => Nat.cast_nonneg _
  to_ev
  filter_upwards [R_pos] with i hi
  refine (gcd_sum_le (R i)).trans ?_
  rw [Q, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity)]
  exact le_of_eq (by ring)

/-! ## One-coordinate fibers -/

private theorem pc_small_diff {r : ℕ} (hr : 1 ≤ r) {z w : ℤ}
    (h : z / r = w / r) : (z-w).natAbs < r := by
  have hr' : 0 < (r:ℤ) := by omega
  have hz := Int.ediv_mul_le z hr'.ne'
  have hz' := Int.lt_ediv_add_one_mul_self z hr'
  have hw := Int.ediv_mul_le w hr'.ne'
  have hw' := Int.lt_ediv_add_one_mul_self w hr'
  rw [h] at hz hz'
  rw [add_mul, one_mul] at hz' hw'
  omega

-- Assume c is the large coefficient. On one fiber, g times the difference
-- in the other coordinate is a multiple of c by Bézout. Thus the intervals
-- of length r in the rescaled coordinate contain at most one point each.
private theorem pc_linear_fiber {r : ℕ} (hr : 1 ≤ r) (T : ℕ) {c : ℤ} (hc : r ≤ c.natAbs)
    (d x : ℤ) (s : Finset ZZ) (u v : ZZ → ℤ)
    (hb : ∀ a ∈ s, v a ∈ bs T) (h : ∀ a ∈ s, c*u a + d*v a = x)
    (hinj : ∀ a b, u a = u b → v a = v b → a = b) :
    s.card ≤ 2*T*c.gcd d / r + 1 := by
  have hc₀ : c ≠ 0 := Int.natAbs_pos.mp (hr.trans hc)
  have hg : (0:ℤ) < c.gcd d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left d hc₀)
  let z (a : ZZ) : ℤ := (v a + T) * (c.gcd d : ℤ)
  suffices hs : s.card ≤ (Icc (0:ℤ) ((2*T*c.gcd d / r : ℕ) : ℤ)).card by
    rw [Int.card_Icc, sub_zero, ← Int.natCast_succ, Int.toNat_natCast] at hs
    exact hs
  apply card_le_card_of_injOn (fun a => z a / r)
  · intro a ha
    have he := mem_Icc.mp (hb a ha)
    rw [mem_coe, mem_Icc, Int.natCast_ediv, Int.natCast_mul, Int.natCast_mul]
    refine ⟨Int.ediv_nonneg (mul_nonneg (by omega) hg.le) (by omega), ?_⟩
    exact Int.ediv_le_ediv (by omega) (mul_le_mul_of_nonneg_right (by omega) hg.le)
  · intro a ha b hb' he
    have ha' := h a ha
    have hb'' := h b hb'
    have hdvd : c ∣ z a - z b := by
      refine ⟨c.gcdA d * (v a - v b) - c.gcdB d * (u a - u b), ?_⟩
      dsimp only [z]
      rw [Int.gcd_eq_gcd_ab]
      linear_combination c.gcdB d * ha' - c.gcdB d * hb''
    have heq : z a - z b = 0 := by
      by_contra hne
      exact (pc_small_diff hr he).not_ge (hc.trans (Int.natAbs_le_of_dvd_ne_zero hdvd hne))
    have hv : v a = v b := add_right_cancel (mul_right_cancel₀ hg.ne' (sub_eq_zero.mp heq))
    rw [hv] at ha'
    exact hinj a b (mul_left_cancel₀ hc₀ (add_right_cancel (ha'.trans hb''.symm))) hv

private theorem pc_fiber {r : ℕ} (hr : 1 ≤ r) (T : ℕ) (c d x : ℤ)
    (hcd : r ≤ max c.natAbs d.natAbs) :
    (((box T).filter fun a => c*a.1 + d*a.2 = x).card : ℝ) ≤
      1 + 2 * (T:ℝ) * c.gcd d / r := by
  let s := (box T).filter fun a => c*a.1 + d*a.2 = x
  have hcard : s.card ≤ 2*T*c.gcd d / r + 1 := by
    rcases le_max_iff.mp hcd with hc|hd
    · exact pc_linear_fiber hr T hc d x s Prod.fst Prod.snd
        (fun _ ha => (mem_product.mp (mem_filter.mp ha).1).2)
        (fun _ ha => (mem_filter.mp ha).2) (fun _ _ => Prod.ext)
    · rw [Int.gcd_comm]
      exact pc_linear_fiber hr T hd c x s Prod.snd Prod.fst
        (fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1)
        (fun _ ha => (add_comm _ _).trans (mem_filter.mp ha).2)
        (fun _ _ h₁ h₂ => Prod.ext h₂ h₁)
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add_right (by simpa using
    (Nat.cast_div_le (α := ℝ) (m := 2*T*c.gcd d) (n := r))) _

theorem fiber_P1_le {r : ℕ} {p : ZZ} (hr : 1 ≤ r) (hp : p ∈ shell r) (T : ℕ) (x : ℤ) :
    (((box T).filter fun a => P1 p a = x).card : ℝ) ≤
      1 + 2 * (T:ℝ) * p.1.gcd p.2 / r :=
  pc_fiber hr T p.1 p.2 x (mem_filter.mp hp).2.1

theorem fiber_P2_le {r : ℕ} {p : ZZ} (hr : 1 ≤ r) (hp : p ∈ shell r) (T : ℕ) (x : ℤ) :
    (((box T).filter fun a => P2 p a = x).card : ℝ) ≤
      1 + 2 * (T:ℝ) * p.1.gcd p.2 / r := by
  simpa only [P2, neg_mul, sub_eq_add_neg, Int.gcd_neg] using
    pc_fiber hr T p.1 (-p.2) x (by rw [Int.natAbs_neg]; exact (mem_filter.mp hp).2.1)

theorem fiber_P3_le {r : ℕ} {p : ZZ} (hr : 1 ≤ r) (hp : p ∈ shell r) (T : ℕ) (x : ℤ) :
    (((box T).filter fun a => P3 p a = x).card : ℝ) ≤
      1 + 2 * (T:ℝ) * p.1.gcd p.2 / r := by
  have he : P3 p = fun a => p.2 * a.1 + p.1 * a.2 := by funext a; exact add_comm _ _
  rw [he, Int.gcd_comm]
  exact pc_fiber hr T p.2 p.1 x (by rw [max_comm]; exact (mem_filter.mp hp).2.1)

theorem fiber_P4_le {r : ℕ} {p : ZZ} (hr : 1 ≤ r) (hp : p ∈ shell r) (T : ℕ) (x : ℤ) :
    (((box T).filter fun a => P4 p a = x).card : ℝ) ≤
      1 + 2 * (T:ℝ) * p.1.gcd p.2 / r := by
  have he : P4 p = fun a => -p.2 * a.1 + p.1 * a.2 := by
    funext a; rw [P4, neg_mul, sub_eq_add_neg, add_comm]
  rw [he, Int.gcd_comm, ← Int.neg_gcd (a := p.2)]
  exact pc_fiber hr T (-p.2) p.1 x
    (by rw [Int.natAbs_neg, max_comm]; exact (mem_filter.mp hp).2.1)

/-! ## Parameters discarded by the cut -/

/-- The only obstructions are the axes and diagonals in either parameter pair. -/
theorem clean_iff_coords (p a : ZZ) : Clean p a ↔
    (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ |p.1| ≠ |p.2|) ∧ (a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ |a.1| ≠ |a.2|) := by
  have hc : Clean p a ↔ P1 p a ^ 2 ≠ P2 p a ^ 2 ∧ P1 p a ^ 2 ≠ P3 p a ^ 2 := by
    have := Pyth p a
    unfold Clean
    omega
  have h₁₂ : P1 p a ^ 2 - P2 p a ^ 2 = 4 * p.1 * p.2 * a.1 * a.2 := by
    unfold P1 P2; ring
  have h₁₃ : P1 p a ^ 2 - P3 p a ^ 2 = (p.1^2 - p.2^2) * (a.1^2 - a.2^2) := by
    unfold P1 P3; ring
  rw [hc, ← sub_ne_zero, ← sub_ne_zero (b := P3 p a ^ 2), h₁₂, h₁₃]
  simp only [mul_ne_zero_iff, sub_ne_zero]
  simp only [ne_eq, sq_eq_sq_iff_abs_eq_abs]
  tauto

private def pc_exc (n : ℕ) : Finset ZZ :=
  ((bs n).image (fun x => (0,x)) ∪ (bs n).image (fun x => (x,0))) ∪
  ((bs n).image (fun x => (x,x)) ∪ (bs n).image (fun x => (-x,x)))

private theorem pc_exc_card (n : ℕ) : (pc_exc n).card ≤ 4*(2*n+1) := by
  have h (f g : ℤ → ZZ) : ((bs n).image f ∪ (bs n).image g).card ≤ 2*(2*n+1) := by
    rw [two_mul, ← pc_card_bs]
    exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  unfold pc_exc
  exact (card_union_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans (by omega))

private theorem pc_good {n : ℕ} {p : ZZ} (hp : p ∈ box n) (he : p ∉ pc_exc n) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ |p.1| ≠ |p.2| := by
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  simp only [pc_exc, mem_union] at he
  refine ⟨fun h => he (.inl (.inl ?_)), fun h => he (.inl (.inr ?_)), fun h => he (.inr ?_)⟩
  · exact mem_image.mpr ⟨_,hv,Prod.ext h.symm rfl⟩
  · exact mem_image.mpr ⟨_,hu,Prod.ext rfl h.symm⟩
  · rcases abs_eq_abs.mp h with h|h
    · exact .inl (mem_image.mpr ⟨_,hv,Prod.ext h.symm rfl⟩)
    · exact .inr (mem_image.mpr ⟨_,hv,Prod.ext h.symm rfl⟩)

/-- Total size of the discarded part of the full shell-by-box domain. -/
theorem card_not_clean_le (r T : ℕ) :
    (∑ p ∈ shell r, ((box T).filter fun a => ¬ Clean p a).card) ≤
      128 * (r*(T+1)^2 + (r+1)^2*(T+1)) := by
  by_cases hr : r = 0
  · simp [hr, shell]
  have hs : (shell r).card ≤ (2*(2*r)+1)^2 :=
    (card_filter_le _ _).trans (pc_card_box (2*r)).le
  calc
    _ ≤ ∑ p ∈ shell r,
        ((if p ∈ pc_exc (2*r) then (box T).card else 0) + (pc_exc T).card) := by
      refine sum_le_sum fun p hp => ?_
      split_ifs with h
      · exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
      · rw [zero_add]
        refine card_le_card fun a ha => ?_
        obtain ⟨ha,hna⟩ := mem_filter.mp ha
        by_contra hn
        exact hna ((clean_iff_coords _ _).mpr
          ⟨pc_good (mem_filter.mp hp).1 h, pc_good ha hn⟩)
    _ ≤ (pc_exc (2*r)).card * (box T).card + (shell r).card * (pc_exc T).card := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      gcongr
      exact fun _ hp => (mem_filter.mp hp).2
    _ ≤ 4*(2*(2*r)+1)*(2*T+1)^2 + (2*(2*r)+1)^2*(4*(2*T+1)) := by
      rw [pc_card_box]
      gcongr <;> apply pc_exc_card
    _ ≤ 4*(5*r)*(2*(T+1))^2 + (4*(r+1))^2*(4*(2*(T+1))) := by gcongr <;> omega
    _ = 80*(r*(T+1)^2) + 128*((r+1)^2*(T+1)) := by ring
    _ ≤ _ := by
      rw [mul_add 128]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 80 ≤ 128)) _

end E773
