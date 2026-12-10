import FormalConjecturesUtil

/-! # A local valuation bound for Erdős problem 126 -/

namespace Erdos126

open Finset

/- Counting matched labels on ordered pairs. -/

private def locMatch {α β : Type*} [DecidableEq β] (f g : α → β) (xy : α × α) : ℕ :=
  if g xy.2 = f xy.1 then 1 else 0

private theorem loc_fiber_product {α β : Type*} [DecidableEq β] (s : Finset α) (T : Finset β)
    (f g : α → β) (hf : ∀ a ∈ s, f a ∈ T) :
    (∑ xy ∈ s ×ˢ s, locMatch f g xy) =
      ∑ r ∈ T, (s.filter (fun a => f a = r)).card * (s.filter (fun a => g a = r)).card := by
  rw [sum_product]
  simp only [locMatch, sum_boole, Nat.cast_id]
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
    (sum_fiberwise_of_maps_to' hf (fun r => (s.filter (fun a => g a = r)).card)).symm

/-- An injective relabeling of the fibers cannot give more matches than equality does. -/
private theorem loc_match_product_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (f g : α → β) (hfg : ∀ a b, g a = g b ↔ f a = f b) :
    (∑ xy ∈ s ×ˢ s, locMatch f g xy) ≤ ∑ xy ∈ s ×ˢ s, locMatch f f xy := by
  let T := s.image f ∪ s.image g
  have hf (a) (ha : a ∈ s) : f a ∈ T := mem_union_left _ (mem_image_of_mem f ha)
  have hg (a) (ha : a ∈ s) : g a ∈ T := mem_union_right _ (mem_image_of_mem g ha)
  have htwo : 2 * (∑ xy ∈ s ×ˢ s, locMatch f g xy) ≤
      (∑ xy ∈ s ×ˢ s, locMatch f f xy) + (∑ xy ∈ s ×ˢ s, locMatch g g xy) := by
    rw [loc_fiber_product s T f g hf, loc_fiber_product s T f f hf,
      loc_fiber_product s T g g hg, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    simpa only [mul_assoc, pow_two] using two_mul_le_add_sq
      (s.filter (fun a => f a = r)).card (s.filter (fun a => g a = r)).card
  have heq : (∑ xy ∈ s ×ˢ s, locMatch g g xy) = ∑ xy ∈ s ×ˢ s, locMatch f f xy := by
    simp only [locMatch, hfg]
  omega

private theorem loc_match_offDiag_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (f g : α → β) (hfg : ∀ a b, g a = g b ↔ f a = f b) :
    (∑ xy ∈ s.offDiag, locMatch f g xy) ≤ (∑ xy ∈ s.offDiag, locMatch f f xy) + s.card := by
  classical
  have hdiag : (∑ xy ∈ s.diag, locMatch f f xy) = s.card := by
    calc
      _ = ∑ _xy ∈ s.diag, 1 := sum_congr rfl fun xy hxy => by
        simp [locMatch, (mem_diag.mp hxy).2]
      _ = _ := by simp
  calc
    _ ≤ ∑ xy ∈ s ×ˢ s, locMatch f g xy := by
      apply sum_le_sum_of_subset
      intro xy hxy
      obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
      exact mem_product.mpr ⟨hx, hy⟩
    _ ≤ ∑ xy ∈ s ×ˢ s, locMatch f f xy := loc_match_product_le s f g hfg
    _ = _ := by rw [← s.diag_union_offDiag, sum_union s.disjoint_diag_offDiag, hdiag, add_comm]

/- Valuations and tagged residues of the unit parts. -/

private def locUnit (q b : ℕ) : ℕ := b / q ^ b.factorization q

private def locKey (q j b : ℕ) : ℕ × ZMod (q ^ (j + 1)) :=
  (b.factorization q, (locUnit q b : ZMod (q ^ (j + 1))))

private def locOpp (q j b : ℕ) : ℕ × ZMod (q ^ (j + 1)) :=
  (b.factorization q, -(locUnit q b : ZMod (q ^ (j + 1))))

private def locSumHit (q j : ℕ) := locMatch (locKey q j) (locOpp q j)
private def locDistHit (q j : ℕ) := locMatch (locKey q j) (locKey q j)

private theorem loc_level_le (B : Finset ℕ) (q j : ℕ) :
    (∑ bc ∈ B.offDiag, locSumHit q j bc) ≤ (∑ bc ∈ B.offDiag, locDistHit q j bc) + B.card := by
  apply loc_match_offDiag_le
  intro a b
  simp only [locOpp, locKey, Prod.mk.injEq, neg_inj]

private theorem loc_levels (L n : ℕ) :
    (∑ j ∈ range L, (if j < n then 1 else 0 : ℕ)) = min n L := by
  rw [sum_boole]
  have h : (range L).filter (· < n) = range (min n L) := by
    ext j
    simp [and_comm]
  simp [h]

private theorem loc_dist_residue (m u v : ℕ) :
    ((v : ZMod m) = (u : ZMod m)) ↔ m ∣ Nat.dist u v := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total v u with h | h
  · rw [Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]

private theorem loc_sumHit_same {q b c : ℕ} (hq : q.Prime)
    (he : b.factorization q = c.factorization q) (hu : locUnit q b + locUnit q c ≠ 0) (j : ℕ) :
    locSumHit q j (b,c) = if j < (locUnit q b + locUnit q c).factorization q then 1 else 0 := by
  have h : -(locUnit q c : ZMod (q ^ (j + 1))) = (locUnit q b : ZMod (q ^ (j + 1))) ↔
      j < (locUnit q b + locUnit q c).factorization q := by
    rw [eq_comm, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      hq.pow_dvd_iff_le_factorization hu]
    omega
  simp only [locSumHit, locMatch, locOpp, locKey, Prod.mk.injEq, he, true_and, h]

private theorem loc_distHit_same {q b c : ℕ} (hq : q.Prime)
    (he : b.factorization q = c.factorization q) (huv : locUnit q b ≠ locUnit q c) (j : ℕ) :
    locDistHit q j (b,c) = if j < (Nat.dist (locUnit q b) (locUnit q c)).factorization q
      then 1 else 0 := by
  simp only [locDistHit, locMatch, locKey, Prod.mk.injEq, he, true_and, loc_dist_residue,
    hq.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne huv).ne']
  rfl

/-- Removing the gcd removes precisely the smaller of the two input valuations. -/
private theorem loc_excess_bound {q H b c : ℕ} (hq : q.Prime) (hb : 0 < b) (hc : 0 < c)
    (hH : (b+c) / Nat.gcd b c ≤ H) :
    (b+c).factorization q - min (b.factorization q) (c.factorization q) ≤ Nat.log q H := by
  have hd : b.gcd c ∣ b + c := dvd_add (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right b c)
  calc
    _ = ((b+c) / b.gcd c).factorization q := by
      rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_gcd hb.ne' hc.ne',
        Finsupp.inf_apply]
    _ = padicValNat q _ := Nat.factorization_def _ hq
    _ ≤ Nat.log q ((b+c) / b.gcd c) := padicValNat_le_nat_log _
    _ ≤ _ := Nat.log_mono_right hH

private theorem loc_sum_le_smaller {q b c : ℕ} (hq : q.Prime) (hb : 0 < b) (hc : 0 < c)
    (hlt : b.factorization q < c.factorization q) : (b+c).factorization q ≤ b.factorization q := by
  by_contra! h
  have h₁ := (hq.pow_dvd_iff_le_factorization (show b+c ≠ 0 by omega)).2 (Nat.succ_le_of_lt h)
  have h₂ := (hq.pow_dvd_iff_le_factorization hc.ne').2 (Nat.succ_le_of_lt hlt)
  exact Nat.pow_succ_factorization_not_dvd hb.ne' hq ((Nat.dvd_add_iff_left h₂).2 h₁)

private theorem loc_min_le_dist {q b c : ℕ} (hq : q.Prime) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) : min (b.factorization q) (c.factorization q) ≤ (Nat.dist b c).factorization q := by
  apply (hq.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hbc).ne').mp
  have h₁ := (hq.pow_dvd_iff_le_factorization hb.ne').2 (min_le_left _ (c.factorization q))
  have h₂ := (hq.pow_dvd_iff_le_factorization hc.ne').2 (min_le_right (b.factorization q) _)
  exact dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)

private theorem loc_pair_bounds {q H b c : ℕ} (hq : q.Prime) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hH : (b+c) / Nat.gcd b c ≤ H) :
    (b+c).factorization q ≤ min (b.factorization q) (c.factorization q) +
        ∑ j ∈ range (Nat.log q H), locSumHit q j (b,c) ∧
    min (b.factorization q) (c.factorization q) +
        (∑ j ∈ range (Nat.log q H), locDistHit q j (b,c)) ≤ (Nat.dist b c).factorization q := by
  by_cases he : b.factorization q = c.factorization q
  · let t := b.factorization q
    let u := locUnit q b
    let v := locUnit q c
    have hbu : q ^ t * u = b := Nat.ordProj_mul_ordCompl_eq_self b q
    have hcv : q ^ t * v = c := by
      change q ^ b.factorization q * v = c
      rw [he]
      exact Nat.ordProj_mul_ordCompl_eq_self c q
    have hu : 0 < u := Nat.ordCompl_pos q hb.ne'
    have huv : u ≠ v := fun h => hbc (hbu.symm.trans ((congrArg (q ^ t * ·) h).trans hcv))
    have hs : u + v ≠ 0 := by omega
    have hd := (Nat.dist_pos_of_ne huv).ne'
    have hsum : b+c = q ^ t * (u+v) := by rw [mul_add, hbu, hcv]
    have hdist : Nat.dist b c = q ^ t * Nat.dist u v := by rw [← Nat.dist_mul_left, hbu, hcv]
    have hvalS : (b+c).factorization q = t + (u+v).factorization q := by
      rw [hsum, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hs, Finsupp.add_apply,
        Nat.factorization_pow_self hq]
    have hvalD : (Nat.dist b c).factorization q = t + (Nat.dist u v).factorization q := by
      rw [hdist, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hd, Finsupp.add_apply,
        Nat.factorization_pow_self hq]
    have hmin : min (b.factorization q) (c.factorization q) = t := by simp [← he, t]
    have hL : (u+v).factorization q ≤ Nat.log q H := by
      simpa only [hmin, hvalS, Nat.add_sub_cancel_left] using loc_excess_bound hq hb hc hH
    simp_rw [loc_sumHit_same hq he hs, loc_distHit_same hq he huv]
    rw [loc_levels, loc_levels, min_eq_left hL, hmin, hvalS, hvalD]
    exact ⟨le_rfl, Nat.add_le_add_left (min_le_left ..) _⟩
  · simp only [locSumHit, locDistHit, locMatch, locKey, locOpp, Prod.mk.injEq,
      Ne.symm he, false_and, if_false, sum_const_zero, Nat.add_zero]
    refine ⟨?_, loc_min_le_dist hq hb hc hbc⟩
    rcases lt_or_gt_of_ne he with h | h
    · rw [min_eq_left h.le]
      exact loc_sum_le_smaller hq hb hc h
    · rw [min_eq_right h.le, add_comm]
      exact loc_sum_le_smaller hq hc hb h

/-- The total excess of the sum valuations over the distance valuations is bounded by
one copy of `Nat.log q H` per element of `B`. -/
theorem local_bound (B : Finset ℕ) (q H : ℕ) (hq : q.Prime) (hB : ∀ b ∈ B, 0 < b)
    (hH : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b+c) / Nat.gcd b c ≤ H) :
    (∑ bc ∈ B.offDiag, (bc.1+bc.2).factorization q) ≤
      (∑ bc ∈ B.offDiag, (Nat.dist bc.1 bc.2).factorization q) + B.card * Nat.log q H := by
  let L := Nat.log q H
  let base (bc : ℕ × ℕ) := min (bc.1.factorization q) (bc.2.factorization q)
  have hpair (bc : ℕ × ℕ) (hbc : bc ∈ B.offDiag) :
      (bc.1+bc.2).factorization q ≤ base bc + (∑ j ∈ range L, locSumHit q j bc) ∧
      base bc + (∑ j ∈ range L, locDistHit q j bc) ≤ (Nat.dist bc.1 bc.2).factorization q := by
    obtain ⟨b,c⟩ := bc
    obtain ⟨hb, hc, hne⟩ := mem_offDiag.mp hbc
    exact loc_pair_bounds hq (hB b hb) (hB c hc) hne (hH b hb c hc hne)
  have hs := sum_le_sum fun bc hbc => (hpair bc hbc).1
  have hd := sum_le_sum fun bc hbc => (hpair bc hbc).2
  rw [sum_add_distrib] at hs hd
  have hlevels : (∑ bc ∈ B.offDiag, ∑ j ∈ range L, locSumHit q j bc) ≤
      (∑ bc ∈ B.offDiag, ∑ j ∈ range L, locDistHit q j bc) + B.card * L := by
    calc
      _ = ∑ j ∈ range L, ∑ bc ∈ B.offDiag, locSumHit q j bc := sum_comm
      _ ≤ ∑ j ∈ range L, ((∑ bc ∈ B.offDiag, locDistHit q j bc) + B.card) :=
        sum_le_sum fun j _ => loc_level_le B q j
      _ = _ := by
        rw [sum_add_distrib, sum_comm (s := range L) (t := B.offDiag)]
        simp [Nat.mul_comm]
  change _ ≤ _ + B.card * L
  omega

end Erdos126
