import FormalConjecturesUtil

/-!
# A valuation energy bound for sums and differences

At each level above a common valuation, matching a residue against its negative gives at
most as many pairs as matching residues directly, if diagonal pairs are included.
-/

namespace E126

open Finset

private def hit {κ : Type*} [DecidableEq κ] (a b : κ) : ℕ := if a = b then 1 else 0

private def fiberCount {α κ : Type*} [DecidableEq κ] (B : Finset α) (f : α → κ) (r : κ) :=
  (B.filter fun x => f x = r).card

private theorem sum_hit_eq {α κ : Type*} [DecidableEq κ] (B : Finset α) (T : Finset κ)
    (f g : α → κ) (hf : ∀ x ∈ B, f x ∈ T) :
    (∑ z ∈ B ×ˢ B, hit (f z.1) (g z.2)) =
      ∑ r ∈ T, fiberCount B f r * fiberCount B g r := by
  have row (r : κ) : (∑ y ∈ B, hit r (g y)) = fiberCount B g r := by
    simp only [fiberCount, card_filter, hit, @eq_comm κ r]
  calc
    _ = ∑ x ∈ B, fiberCount B g (f x) := by simp only [sum_product, row]
    _ = ∑ r ∈ T, ∑ x ∈ B with f x = r, fiberCount B g r :=
      (sum_fiberwise_of_maps_to' hf _).symm
    _ = _ := by simp [fiberCount]

/-- The mixed collision count is bounded by the self-collision count if the two
keys induce the same partition. Passing to off-diagonal pairs costs at most `B.card`. -/
private theorem offDiag_hit_le {α κ : Type*} [DecidableEq κ] (B : Finset α) (f g : α → κ)
    (hkeys : ∀ x y, g x = g y ↔ f x = f y) :
    (∑ z ∈ B.offDiag, hit (f z.1) (g z.2)) ≤
      (∑ z ∈ B.offDiag, hit (f z.1) (f z.2)) + B.card := by
  classical
  let T := B.image f ∪ B.image g
  have hf (x) (hx : x ∈ B) : f x ∈ T := mem_union_left _ (mem_image_of_mem _ hx)
  have hg (x) (hx : x ∈ B) : g x ∈ T := mem_union_right _ (mem_image_of_mem _ hx)
  have mixed : 2 * (∑ z ∈ B ×ˢ B, hit (f z.1) (g z.2)) ≤
      (∑ z ∈ B ×ˢ B, hit (f z.1) (f z.2)) + ∑ z ∈ B ×ˢ B, hit (g z.1) (g z.2) := by
    rw [sum_hit_eq B T f g hf, sum_hit_eq B T f f hf, sum_hit_eq B T g g hg,
      mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun r _ => by
      simpa [sq, mul_assoc] using two_mul_le_add_sq (fiberCount B f r) (fiberCount B g r)
  have same : (∑ z ∈ B ×ˢ B, hit (g z.1) (g z.2)) = ∑ z ∈ B ×ˢ B, hit (f z.1) (f z.2) := by
    simp only [hit, hkeys]
  rw [same, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag B),
    sum_union (disjoint_diag_offDiag B)] at mixed
  have hd : (∑ z ∈ B.diag, hit (f z.1) (f z.2)) ≤ B.card := calc
    _ ≤ ∑ _z ∈ B.diag, 1 := sum_le_sum fun _ _ => by unfold hit; split <;> decide
    _ = B.card := by simp
  omega

private theorem sum_levels (L n : ℕ) :
    (∑ k ∈ range L, if k < n then 1 else 0) = min n L := by
  have h : (range L).filter (fun k => k < n) = range (min n L) := by
    ext k
    simp [and_comm]
  rw [← card_filter, h, card_range]

private theorem cast_eq_iff_dvd_dist (x y m : ℕ) :
    (x : ZMod m) = (y : ZMod m) ↔ m ∣ Nat.dist x y := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h | h
  · rw [Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

/-- Dividing by the gcd removes precisely the smaller of the two input valuations. -/
private theorem excess_le_log {x y q M : ℕ} (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hM : (x + y) / Nat.gcd x y ≤ M) :
    (x + y).factorization q - min (x.factorization q) (y.factorization q) ≤ Nat.log q M := by
  have hd : Nat.gcd x y ∣ x + y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hp := Nat.div_pos (Nat.le_of_dvd (show 0 < x + y by omega) hd) (Nat.gcd_pos_of_pos_left y hx)
  have hb := Nat.le_log_of_pow_le hq.one_lt ((Nat.ordProj_le q hp.ne').trans hM)
  simpa only [Nat.factorization_div hd, Nat.factorization_gcd hx.ne' hy.ne', Finsupp.tsub_apply,
    Finsupp.inf_apply] using hb

private theorem val_sum_le_of_lt {x y q : ℕ} (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hlt : x.factorization q < y.factorization q) : (x + y).factorization q ≤ x.factorization q := by
  by_contra! hh
  have hy' : q ^ (x.factorization q + 1) ∣ y := (hq.pow_dvd_iff_le_factorization hy.ne').2 hlt
  have hs : q ^ (x.factorization q + 1) ∣ x + y :=
    (hq.pow_dvd_iff_le_factorization (show x + y ≠ 0 by omega)).2 hh
  exact Nat.pow_succ_factorization_not_dvd hx.ne' hq ((Nat.dvd_add_iff_left hy').2 hs)

private theorem min_le_val_dist {x y q : ℕ} (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) : min (x.factorization q) (y.factorization q) ≤ (Nat.dist x y).factorization q := by
  let d := q ^ min (x.factorization q) (y.factorization q)
  have hd₁ : d ∣ x := (hq.pow_dvd_iff_le_factorization hx.ne').2 (min_le_left ..)
  have hd₂ : d ∣ y := (hq.pow_dvd_iff_le_factorization hy.ne').2 (min_le_right ..)
  exact (hq.pow_dvd_iff_le_factorization (mt Nat.eq_of_dist_eq_zero hxy)).1
    (dvd_add (Nat.dvd_sub hd₁ hd₂) (Nat.dvd_sub hd₂ hd₁))

private theorem val_of_scale {q v a b : ℕ} (hq : q.Prime) (hb : b ≠ 0) (h : q ^ v * b = a) :
    a.factorization q = v + b.factorization q := by
  rw [← h, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb, Finsupp.add_apply,
    Nat.factorization_pow_self hq]

/-- The level `k` key records the valuation and the stripped residue modulo `q^(k+1)`. -/
private def key (q k x : ℕ) : ℕ × ZMod (q ^ (k + 1)) :=
  (x.factorization q, (ordCompl[q] x : ℕ))

private def negKey (q k x : ℕ) : ℕ × ZMod (q ^ (k + 1)) :=
  ((key q k x).1, -(key q k x).2)

private def sumHit (q k : ℕ) (z : ℕ × ℕ) := hit (key q k z.1) (negKey q k z.2)

private def distHit (q k : ℕ) (z : ℕ × ℕ) := hit (key q k z.1) (key q k z.2)

private def baseVal (q : ℕ) (z : ℕ × ℕ) := min (z.1.factorization q) (z.2.factorization q)

private theorem level_comparison (B : Finset ℕ) (q k : ℕ) :
    (∑ z ∈ B.offDiag, sumHit q k z) ≤ (∑ z ∈ B.offDiag, distHit q k z) + B.card := by
  apply offDiag_hit_le B (key q k) (negKey q k)
  intro x y
  simp [negKey, key]

/-- Above the common base valuation the marked levels account for the whole sum
valuation, and cannot exceed the distance valuation. -/
private theorem pair_bounds {x y q M : ℕ} (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hM : (x + y) / Nat.gcd x y ≤ M) :
    (x + y).factorization q ≤ baseVal q (x, y) + ∑ k ∈ range (Nat.log q M), sumHit q k (x, y) ∧
    baseVal q (x, y) + ∑ k ∈ range (Nat.log q M), distHit q k (x, y) ≤
      (Nat.dist x y).factorization q := by
  by_cases hv : x.factorization q = y.factorization q
  · let u := ordCompl[q] x
    let w := ordCompl[q] y
    have hx' : q ^ x.factorization q * u = x := Nat.ordProj_mul_ordCompl_eq_self x q
    have hy' : q ^ x.factorization q * w = y := by
      rw [hv]; exact Nat.ordProj_mul_ordCompl_eq_self y q
    have hs : q ^ x.factorization q * (u + w) = x + y := by rw [mul_add, hx', hy']
    have hd : q ^ x.factorization q * Nat.dist u w = Nat.dist x y := by
      rw [← Nat.dist_mul_left, hx', hy']
    have hu : 0 < u := Nat.ordCompl_pos q hx.ne'
    have hs₀ : u + w ≠ 0 := (Nat.add_pos_left hu w).ne'
    have hd₀ : Nat.dist u w ≠ 0 := by
      intro hz
      exact hxy (Nat.eq_of_dist_eq_zero (by rw [← hd, hz, mul_zero]))
    have hsum (k : ℕ) : sumHit q k (x, y) = if k < (u + w).factorization q then 1 else 0 := by
      change (if (x.factorization q, (u : ZMod (q ^ (k + 1)))) =
        (y.factorization q, -(w : ZMod _)) then 1 else 0) = _
      simp only [Prod.mk.injEq, hv, true_and, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
        ZMod.natCast_eq_zero_iff, hq.pow_dvd_iff_le_factorization hs₀, Nat.succ_le_iff]
    have hdist (k : ℕ) : distHit q k (x, y) = if k < (Nat.dist u w).factorization q then 1 else 0 := by
      change (if (x.factorization q, (u : ZMod (q ^ (k + 1)))) =
        (y.factorization q, (w : ZMod _)) then 1 else 0) = _
      simp only [Prod.mk.injEq, hv, true_and, cast_eq_iff_dvd_dist,
        hq.pow_dvd_iff_le_factorization hd₀, Nat.succ_le_iff]
    have hb := excess_le_log hq hx hy hM
    rw [val_of_scale hq hs₀ hs, ← hv, min_self, Nat.add_sub_cancel_left] at hb
    simp only [baseVal, ← hv, min_self, hsum, hdist, sum_levels, min_eq_left hb,
      val_of_scale hq hs₀ hs, val_of_scale hq hd₀ hd]
    omega
  · have hs : (x + y).factorization q ≤ baseVal q (x, y) := by
      rcases lt_or_gt_of_ne hv with h | h
      · simpa only [baseVal, min_eq_left h.le] using val_sum_le_of_lt hq hx hy h
      · simpa [baseVal, min_eq_right h.le, add_comm y x] using val_sum_le_of_lt hq hy hx h
    simpa [baseVal, sumHit, distHit, hit, negKey, key, hv] using And.intro hs (min_le_val_dist hq hx hy hxy)

/-- The total sum valuation is at most the total distance valuation plus one
possible diagonal contribution per point at each excess level. -/
theorem energy (B : Finset ℕ) (q H : ℕ) (hq : q.Prime) (hpos : ∀ x ∈ B, 0 < x)
    (hheight : ∀ x ∈ B, ∀ y ∈ B, (x + y) / Nat.gcd x y ≤ 2 * H) :
    (∑ z ∈ B.offDiag, (z.1 + z.2).factorization q) ≤
      (∑ z ∈ B.offDiag, (Nat.dist z.1 z.2).factorization q) + B.card * Nat.log q (2 * H) := by
  let L := Nat.log q (2 * H)
  have pair (z : ℕ × ℕ) (hz : z ∈ B.offDiag) :=
    let h := mem_offDiag.1 hz
    pair_bounds hq (hpos _ h.1) (hpos _ h.2.1) h.2.2 (hheight _ h.1 _ h.2.1)
  have hs := sum_le_sum fun z hz => (pair z hz).1
  have hd := sum_le_sum fun z hz => (pair z hz).2
  rw [sum_add_distrib, sum_comm (s := B.offDiag) (t := range L)] at hs hd
  simp only [Prod.mk.eta] at hs hd
  have hl := sum_le_sum (s := range L) fun k _ => level_comparison B q k
  simp only [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, mul_comm L B.card] at hl
  change _ ≤ _ + B.card * L
  omega

end E126
