import Submission.HeightDefs

/-!
# Local prime budget

At each depth, label an integer by its valuation and the residue of its unit part.
On ordered pairs, matching a label after negating the residue gives at most as many
matches as matching the original label, before deleting the diagonal.
-/

namespace E126

private noncomputable def budgetHit {β : Type*} [DecidableEq β] (a b : β) : ℝ :=
  if a = b then 1 else 0

/-- The mixed collision count is bounded by the ordinary collision count when the
second labeling is an injective relabeling of the first. -/
private theorem budget_full_count {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (e : β → β) (he : Function.Injective e) :
    (∑ p ∈ s ×ˢ s, budgetHit (f p.1) (e (f p.2))) ≤
      ∑ p ∈ s ×ˢ s, budgetHit (f p.1) (f p.2) := by
  classical
  let g (x : α) := e (f x)
  let T := s.image f ∪ s.image g
  let count (u : α → β) (r : β) : ℝ := (s.filter (fun x => u x = r)).card
  let pairs (u v : α → β) := ∑ p ∈ s ×ˢ s, budgetHit (u p.1) (v p.2)
  have pair_eq (u v : α → β) (hu : ∀ x ∈ s, u x ∈ T) :
      pairs u v = ∑ r ∈ T, count u r * count v r := by
    calc
      pairs u v = ∑ x ∈ s, count v (u x) := by
        dsimp only [pairs]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [budgetHit, eq_comm (a := u x), Finset.sum_boole, count]
      _ = ∑ r ∈ T, ∑ x ∈ s with u x = r, count v r :=
        (Finset.sum_fiberwise_of_maps_to' hu (count v)).symm
      _ = _ := by simp [count]
  have hf (x : α) (hx : x ∈ s) : f x ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hg (x : α) (hx : x ∈ s) : g x ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have h : 2 * pairs f g ≤ pairs f f + pairs g g := by
    rw [pair_eq f g hf, pair_eq f f hf, pair_eq g g hg, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (count f r - count g r)]
  have same : pairs g g = pairs f f := by simp [pairs, g, budgetHit, he.eq_iff]
  change pairs f g ≤ pairs f f
  linarith

private theorem budget_off_count {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (e : β → β) (he : Function.Injective e) :
    (∑ p ∈ s.offDiag, (budgetHit (f p.1) (e (f p.2)) - budgetHit (f p.1) (f p.2))) ≤
      (s.card : ℝ) := by
  classical
  let cost (p : α × α) := budgetHit (f p.1) (e (f p.2)) - budgetHit (f p.1) (f p.2)
  have full : ∑ p ∈ s ×ˢ s, cost p ≤ 0 := by
    simpa only [cost, Finset.sum_sub_distrib, sub_nonpos] using budget_full_count s f e he
  have diag : -(s.card : ℝ) ≤ ∑ p ∈ s.diag, cost p := by
    calc
      -(s.card : ℝ) = ∑ _p ∈ s.diag, (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [cost, budgetHit, (Finset.mem_diag.mp hp).2, if_true]
        split <;> norm_num
  rw [← Finset.diag_union_offDiag, Finset.sum_union s.disjoint_diag_offDiag] at full
  change ∑ p ∈ s.offDiag, cost p ≤ (s.card : ℝ)
  linarith

private theorem budget_sum_residue (m a b : ℕ) :
    (a : ZMod m) = -(b : ZMod m) ↔ m ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private theorem budget_gap_residue (m a b : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ m ∣ gap a b := by
  rcases le_total a b with h | h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, gap, Nat.sub_eq_zero_of_le h, zero_add]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, gap, Nat.sub_eq_zero_of_le h,
      add_zero]

private theorem budget_gap_mul (d x y : ℕ) : gap (d * x) (d * y) = d * gap x y := by
  simp only [gap, Nat.mul_add, Nat.mul_sub]

private theorem budget_ht_mul {d : ℕ} (hd : 0 < d) (x y : ℕ) : ht (d * x) (d * y) = ht x y := by
  simp only [ht, Nat.mul_max_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hd]

private theorem budget_excess_mul (q : ℕ) {d x y : ℕ} (hd : 0 < d) (hx : 0 < x) (hxy : x ≠ y) :
    excess q (d * x) (d * y) = excess q x y := by
  have hs : x + y ≠ 0 := by omega
  have hg : gap x y ≠ 0 := by unfold gap; omega
  simp only [excess, ← Nat.mul_add, budget_gap_mul, Nat.factorization_mul hd.ne' hs,
    Nat.factorization_mul hd.ne' hg, Finsupp.add_apply, Nat.cast_add]
  ring

/-- Unequal valuations: after taking out the smaller prime power, exactly one
of the two terms is a multiple of `q`. Neither the sum nor the gap is then a multiple. -/
private theorem budget_excess_of_lt {q a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hlt : a.factorization q < b.factorization q) : excess q a b = 0 := by
  let d := ordProj[q] a
  let x := ordCompl[q] a
  have hax : d * x = a := Nat.ordProj_mul_ordCompl_eq_self a q
  obtain ⟨y, hy⟩ := (hq.pow_dvd_iff_le_factorization hb.ne').mpr (show a.factorization q + 1 ≤ _
    from hlt)
  have hby : b = d * (q * y) := by simpa only [d, pow_succ, Nat.mul_assoc] using hy
  have hn : ¬q ∣ x := Nat.not_dvd_ordCompl hq ha.ne'
  have hyq : q ∣ q * y := dvd_mul_right q y
  have hxy : x ≠ q * y := fun h => hn (h ▸ hyq)
  have hs : ¬q ∣ x + q * y := fun h => hn ((Nat.dvd_add_iff_left hyq).mpr h)
  have hg : ¬q ∣ gap x (q * y) := by
    intro h
    have hz := ((budget_gap_residue q x (q * y)).mpr h).trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr hyq)
    exact hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← hax, hby, budget_excess_mul q (Nat.ordProj_pos a q) (Nat.ordCompl_pos q ha.ne') hxy]
  change excess q x (q * y) = 0
  simp [excess, Nat.factorization_eq_zero_of_not_dvd hs, Nat.factorization_eq_zero_of_not_dvd hg]

private theorem budget_excess_of_ne {q a b : ℕ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hv : a.factorization q ≠ b.factorization q) : excess q a b = 0 := by
  rcases lt_or_gt_of_ne hv with h | h
  · exact budget_excess_of_lt hq ha hb h
  · simpa only [excess, gap, add_comm b a, add_comm (b - a) (a - b)] using
      budget_excess_of_lt hq hb ha h

private noncomputable def budgetK (q : ℕ) (D : ℝ) : ℕ := ⌊(D + Real.log 2) / Real.log q⌋₊

/-- For units `x,y`, dividing `n` by their gcd does not change its `q`-valuation.
The resulting size bound gives the common cutoff for the sum and the gap. -/
private theorem budget_val_bound {q x y n : ℕ} {D : ℝ} (hq : q.Prime) (hx : ¬q ∣ x)
    (hn : 0 < n) (hdvd : x.gcd y ∣ n) (hle : n ≤ 2 * max x y) (hD : ht x y ≤ D) :
    n.factorization q ≤ budgetK q D := by
  have hm : x.gcd y ∣ max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact Nat.gcd_dvd_right x y
    · rw [max_eq_left h]; exact Nat.gcd_dvd_left x y
  have hg : (x.gcd y).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hx (h.trans (Nat.gcd_dvd_left x y)))
  have hn' : 0 < n / x.gcd y := Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_dvd_of_pos hdvd hn)
  have hv : (n / x.gcd y).factorization q = n.factorization q := by
    simp [Nat.factorization_div hdvd, hg]
  have hpow : q ^ n.factorization q ≤ 2 * (max x y / x.gcd y) := calc
    q ^ n.factorization q = q ^ (n / x.gcd y).factorization q := by rw [hv]
    _ ≤ n / x.gcd y := Nat.ordProj_le q hn'.ne'
    _ ≤ (2 * max x y) / x.gcd y := Nat.div_le_div_right hle
    _ = _ := Nat.mul_div_assoc 2 hm
  have hpos : 0 < max x y / x.gcd y := by have := pow_pos hq.pos (n.factorization q); omega
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  apply Nat.le_floor
  apply (le_div_iff₀ hlog).mpr
  calc
    (n.factorization q : ℝ) * Real.log q = Real.log ((q : ℝ) ^ n.factorization q) :=
      (Real.log_pow _ _).symm
    _ ≤ Real.log (2 * ((max x y / x.gcd y : ℕ) : ℝ)) := Real.log_le_log
      (pow_pos (Nat.cast_pos.mpr hq.pos) _) (by exact_mod_cast hpow)
    _ = Real.log 2 + ht x y := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hpos.ne')]; rfl
    _ ≤ _ := by linarith

/-- A valuation below the cutoff counts exactly the positive divisibility depths. -/
private theorem budget_layers {q n K : ℕ} (hq : q.Prime) (hn : n ≠ 0) (hle : n.factorization q ≤ K) :
    (∑ k ∈ Finset.range K, if q ^ (k + 1) ∣ n then (1 : ℝ) else 0) = n.factorization q := by
  have hf : (Finset.range K).filter (fun k => q ^ (k + 1) ∣ n) = Finset.range (n.factorization q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hq.pow_dvd_iff_le_factorization hn]
    omega
  rw [Finset.sum_boole, hf, Finset.card_range]

private def budgetLabel (q k a : ℕ) : ℕ × ZMod (q ^ (k + 1)) :=
  (a.factorization q, ((ordCompl[q] a : ℕ) : ZMod (q ^ (k + 1))))

private def budgetFlip {m : ℕ} (z : ℕ × ZMod m) : ℕ × ZMod m := (z.1, -z.2)

private theorem budgetFlip_injective (m : ℕ) : Function.Injective (@budgetFlip m) := by
  rintro ⟨t, r⟩ ⟨u, s⟩ h
  simpa only [budgetFlip, Prod.mk.injEq, neg_inj] using h

private noncomputable def budgetLayer (q k a b : ℕ) : ℝ :=
  budgetHit (budgetLabel q k a) (budgetFlip (budgetLabel q k b)) -
    budgetHit (budgetLabel q k a) (budgetLabel q k b)

private theorem budget_expand {q a b : ℕ} {D : ℝ} (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hD : ht a b ≤ D) :
    excess q a b = (∑ k ∈ Finset.range (budgetK q D), budgetLayer q k a b) * Real.log q := by
  by_cases hv : a.factorization q = b.factorization q
  · let d := ordProj[q] a
    let x := ordCompl[q] a
    let y := ordCompl[q] b
    have hax : d * x = a := Nat.ordProj_mul_ordCompl_eq_self a q
    have hby : d * y = b := by
      dsimp only [d]; rw [hv]; exact Nat.ordProj_mul_ordCompl_eq_self b q
    have hd : 0 < d := Nat.ordProj_pos a q
    have hx : 0 < x := Nat.ordCompl_pos q ha.ne'
    have hxy : x ≠ y := fun h => hab (hax.symm.trans ((congrArg (d * ·) h).trans hby))
    have hD' : ht x y ≤ D := by rwa [← budget_ht_mul hd, hax, hby]
    have hun : ¬q ∣ x := Nat.not_dvd_ordCompl hq ha.ne'
    have hs : 0 < x + y := add_pos_of_pos_of_nonneg hx (Nat.zero_le _)
    have hg : 0 < gap x y := by unfold gap; omega
    have hds : x.gcd y ∣ x + y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    have hdg : x.gcd y ∣ gap x y := dvd_add (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
      (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
    have hls : x + y ≤ 2 * max x y := by omega
    have hlg : gap x y ≤ 2 * max x y := by unfold gap; omega
    have vs := budget_val_bound hq hun hs hds hls hD'
    have vg := budget_val_bound hq hun hg hdg hlg hD'
    have lay (k : ℕ) : budgetLayer q k a b =
        (if q ^ (k + 1) ∣ x + y then (1 : ℝ) else 0) -
        (if q ^ (k + 1) ∣ gap x y then 1 else 0) := by
      simp only [budgetLayer, budgetHit, budgetLabel, budgetFlip, Prod.mk.injEq, and_iff_right hv,
        budget_sum_residue, budget_gap_residue, x, y]
    calc
      excess q a b = excess q (d * x) (d * y) := by rw [hax, hby]
      _ = excess q x y := budget_excess_mul q hd hx hxy
      _ = _ := by simp only [excess, lay, Finset.sum_sub_distrib, budget_layers hq hs.ne' vs,
                    budget_layers hq hg.ne' vg]
  · rw [budget_excess_of_ne hq ha hb hv]
    simp [budgetLayer, budgetHit, budgetLabel, budgetFlip, Prod.mk.injEq, hv]

/-- The total excess at one prime costs at most the height budget per element of `B`. -/
theorem localBudget (B : Finset ℕ) (q : ℕ) (hq : q.Prime) (D : ℝ)
    (hpos : ∀ b ∈ B, 0 < b) (hD : ∀ b ∈ B, ∀ c ∈ B, ht b c ≤ D) (hD0 : 0 ≤ D) :
    (∑ bc ∈ B.offDiag, excess q bc.1 bc.2) ≤ (B.card : ℝ) * (D + Real.log 2) := by
  let K := budgetK q D
  have layer_bound (k : ℕ) : (∑ bc ∈ B.offDiag, budgetLayer q k bc.1 bc.2) ≤ (B.card : ℝ) :=
    budget_off_count B (budgetLabel q k) budgetFlip (budgetFlip_injective _)
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h0 : 0 ≤ (D + Real.log 2) / Real.log q :=
    div_nonneg (add_nonneg hD0 (Real.log_nonneg (by norm_num))) hlog.le
  have hcut : (K : ℝ) * Real.log q ≤ D + Real.log 2 := (le_div_iff₀ hlog).mp (Nat.floor_le h0)
  calc
    _ = ∑ bc ∈ B.offDiag, (∑ k ∈ Finset.range K, budgetLayer q k bc.1 bc.2) * Real.log q := by
      apply Finset.sum_congr rfl
      intro bc hbc
      obtain ⟨hb, hc, hne⟩ := Finset.mem_offDiag.mp hbc
      exact budget_expand hq (hpos _ hb) (hpos _ hc) hne (hD _ hb _ hc)
    _ = (∑ k ∈ Finset.range K, ∑ bc ∈ B.offDiag, budgetLayer q k bc.1 bc.2) * Real.log q := by
      rw [← Finset.sum_mul, Finset.sum_comm]
    _ ≤ (∑ _k ∈ Finset.range K, (B.card : ℝ)) * Real.log q :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => layer_bound k) hlog.le
    _ = (B.card : ℝ) * ((K : ℝ) * Real.log q) := by simp [mul_left_comm, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)

end E126
