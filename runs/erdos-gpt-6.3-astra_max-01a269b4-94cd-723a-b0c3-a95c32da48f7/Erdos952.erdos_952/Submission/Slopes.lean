import Submission.InvData
/-! Two consecutive integer slopes on a family of short lists. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d : ℕ} {I : Finset SP} {i : SP}

/-- Encode a sum at slope `m+1` together with a representation at slope `m`.
The sum can be recovered by applying slope `m` to the output and subtracting `a`. -/
private theorem slope_mul_fiber (A : Finset (F i)) (m : ℕ) (a : F i) :
    (slope A (m+1)).card * (fiber A m a).card ≤ (A+A+A).card * (A+A).card := by
  have rep : ∀ s ∈ slope A (m+1), ∃ r ∈ A ×ˢ A, r.1 + ((m+1:ℕ) : F i)*r.2 = s :=
    fun _ hs ↦ mem_image.mp hs
  choose! r hr he using rep
  let g (x : F i × F i) := ((r x.1).1 + (r x.1).2 + (a - (m:F i)*x.2), (r x.1).2 + x.2)
  have recover {x : F i × F i} (hx : x ∈ slope A (m+1) ×ˢ fiber A m a) :
      (g x).1 + (m:F i)*(g x).2 = x.1 + a := by
    have ht := he x.1 (mem_product.mp hx).1
    dsimp [g]
    push_cast at ht
    linear_combination ht
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    obtain ⟨hs, hv⟩ := mem_product.mp hx
    obtain ⟨hu, hw⟩ := mem_product.mp (hr x.1 hs)
    obtain ⟨hv, hz⟩ := mem_filter.mp hv
    exact mk_mem_product (add_mem_add (add_mem_add hu hw) hz) (add_mem_add hw hv)
  · intro x hx y hy hxy
    have h₁ : x.1 + a = y.1 + a := by rw [← recover hx, hxy, recover hy]
    have heq := add_right_cancel h₁
    have h₂ := (Prod.ext_iff.mp hxy).2
    dsimp [g] at h₂
    rw [heq] at h₂
    exact Prod.ext heq (add_left_cancel h₂)

theorem small_fiber (p : Params K j h b d) {A : Finset (F i)} (ha : Short b j d A)
    {m : ℕ} (hs : E ((j:ℤ)-50000000000*d) ≤ ((slope A (m+1)).card:ℝ)) (a : F i) :
    ((fiber A m a).card:ℝ) ≤ E ((j:ℤ) - 2*b + 52000000000*d) := by
  have _ := p -- This estimate does not need the restrictions on the parameters.
  apply le_of_mul_le_mul_left _ (E_pos ((j:ℤ)-50000000000*d))
  calc
    _ ≤ ((slope A (m+1)).card:ℝ) * (fiber A m a).card := by gcongr
    _ ≤ ((A+A+A).card:ℝ) * (A+A).card := by exact_mod_cast slope_mul_fiber A m a
    _ ≤ E ((j:ℤ)-b+1000000000*d) * E ((j:ℤ)-b+1000000000*d) :=
      mul_le_mul ha.hi3 ha.hi (Nat.cast_nonneg _) (E_nonneg _)
    _ = _ := by rw [E_mul, E_mul, E_eq]; ring

private def line (n : ℕ) (x : F i × F i) : F i := x.1 + (n:F i)*x.2

/-- Use only slopes below `2^j`, so that reduction into every field is injective. -/
private theorem one_collision (hp : 2^j ≤ i.p) {x y : F i × F i} (hne : x ≠ y) :
    ((times j).filter fun n ↦ line n x = line n y).card ≤ 1 := by
  refine card_le_one.mpr fun k hk l hl ↦ ?_
  obtain ⟨hk, hk'⟩ := mem_filter.mp hk
  obtain ⟨hl, hl'⟩ := mem_filter.mp hl
  unfold line at hk' hl'
  have h₂ : x.2 - y.2 ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [h] at hk'
    exact hne (Prod.ext (add_right_cancel hk') h))
  have hkl : (k:F i) = (l:F i) := by
    apply mul_right_cancel₀ h₂
    linear_combination hk' - hl'
  rw [← ZMod.val_natCast_of_lt ((times_mem.mp hk).trans_le hp),
      ← ZMod.val_natCast_of_lt ((times_mem.mp hl).trans_le hp), hkl]

/-- The average collision probability consists of the diagonal and at most one
slope per off-diagonal pair. -/
private theorem mean_collision (hp : 2^j ≤ i.p) {S : Finset (F i × F i)} (hs : S.Nonempty) :
    (𝔼 n ∈ times j, ∑ u : F i, law S (line n) u ^ 2) ≤ 1 / (S.card:ℝ) + 1 / E j := by
  simp_rw [law_coll]
  rw [expect_comm]
  refine expect_le hs fun x hx ↦ ?_
  rw [expect_comm]
  calc
    _ ≤ 𝔼 y ∈ S, ((if x = y then (1:ℝ) else 0) + 1 / E j) := by
      refine expect_le_expect fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst y
        simp only [ite_true, expect_const (times_ne j)]
        exact le_add_of_nonneg_right (by positivity)
      rw [if_neg hxy, zero_add, avg_ind, times_card, E_natCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast one_collision hp hxy) (E_nonneg _)
    _ = _ := by
      rw [expect_add_distrib, expect_const hs, expect_eq_sum_div_card, sum_ite_eq, if_pos hx]

/-- By Cauchy-Schwarz a small image costs at least `1/R` in collision probability. -/
private theorem small_rate (hp : 2^j ≤ i.p) {A : Finset (F i)} {R : ℝ} (hr : 0 < R)
    (hs : 4*R ≤ ((A ×ˢ A).card:ℝ)) (hj : 4*R ≤ E j) :
    (𝔼 n ∈ times j, if ((slope A n).card:ℝ) < R then (1:ℝ) else 0) ≤ 1/2 := by
  let S := A ×ˢ A
  change 4*R ≤ (S.card:ℝ) at hs
  have hs' : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hs₀ : S.Nonempty := card_pos.mp (Nat.cast_pos.mp hs')
  calc
    _ ≤ 𝔼 n ∈ times j, R * (∑ u : F i, law S (line n) u ^ 2) := by
      refine expect_le_expect fun n _ ↦ ?_
      by_cases hn : ((slope A n).card:ℝ) < R
      · rw [if_pos hn]
        have ht : (∑ u ∈ slope A n, law S (line n) u) = 1 := by
          change (∑ u ∈ S.image (line n), law S (line n) u) = 1
          rw [law_subset, filter_eq_self.mpr (fun _ h ↦ mem_image_of_mem (line n) h),
            div_self hs'.ne']
        calc
          _ = (∑ u ∈ slope A n, law S (line n) u)^2 := by rw [ht, one_pow]
          _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans <|
            mul_le_mul hn.le (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
              (sum_nonneg fun _ _ ↦ sq_nonneg _) hr.le
      · rw [if_neg hn]
        exact mul_nonneg hr.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ R * (1/(S.card:ℝ) + 1/E j) := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (mean_collision hp hs₀) hr.le
    _ ≤ R * (1/(4*R) + 1/(4*R)) := by gcongr
    _ = _ := by field_simp; ring

private theorem short_rate (p : Params K j h b d) (hp : 2^j ≤ i.p)
    {A : Finset (F i)} (ha : Short b j d A) :
    (𝔼 n ∈ times j, if ((slope A n).card:ℝ) < E ((j:ℤ)-50000000000*d)
      then (1:ℝ) else 0) ≤ 1/2 := by
  have hd := p.dh
  have hh := p.hbig
  have e4 (t : ℤ) : 4 * E t = E (2+t) := by rw [← E_mul]; norm_num [E]
  refine small_rate hp (E_pos _) ?_ ?_
  · rw [card_product, Nat.cast_mul, ← sq, e4]
    refine le_trans ?_ (pow_le_pow_left₀ (E_nonneg _) ha.lo 2)
    rw [E_pow, E_le]
    have hb := p.bj
    have hb' := p.dhi
    omega
  · rw [e4, E_le]; omega

private theorem small_zero (p : Params K j h b d) {A : Finset (F i)} (ha : Short b j d A) :
    ((slope A 0).card:ℝ) < E ((j:ℤ)-50000000000*d) := by
  have hs : slope A 0 ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using (mem_product.mp hy).1
  calc
    _ ≤ ((A+A).card:ℝ) := Nat.cast_le.mpr ((card_le_card hs).trans card_le_card_add_self)
    _ ≤ _ := ha.hi
    _ < _ := by
      rw [E_lt]
      have := p.hbig
      have := p.dh
      have := p.dlo
      omega

theorem adjacent (p : Params K j h b d) (hI : Band j I) (hI0 : I.Nonempty)
    (A : (i : SP) → Finset (F i)) (ha : ∀ i ∈ I, Short b j d (A i)) :
    ∃ m : ℕ, m ≤ 2^(j+1) ∧
      I.card ≤ 2 * (I.filter fun i ↦ ((slope (A i) m).card:ℝ) < E ((j:ℤ)-50000000000*d)).card ∧
      I.card ≤ 2 * (I.filter fun i ↦ E ((j:ℤ)-50000000000*d) ≤ ((slope (A i) (m+1)).card:ℝ)).card := by
  let q (n : ℕ) (i : SP) := ((slope (A i) n).card:ℝ)
  let R := E ((j:ℤ)-50000000000*d)
  let B (n : ℕ) := I.filter fun i ↦ q n i < R
  obtain ⟨n, hn, havg⟩ := ex_le_avg (times_ne j)
    (fun n ↦ 𝔼 i ∈ I, if q n i < R then (1:ℝ) else 0)
  rw [expect_comm (times j) I] at havg
  have hsmall : ((B n).card:ℝ) / I.card ≤ 1/2 := by
    unfold B
    rw [← avg_ind]
    exact havg.trans (expect_le hI0 fun i hi ↦ short_rate p (hI i hi).1 (ha i hi))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hI0))] at hsmall
  have hn' : 2 * (B n).card ≤ I.card := by
    have : 2 * ((B n).card:ℝ) ≤ I.card := by linarith only [hsmall]
    exact_mod_cast this
  -- Stop the first time at most half the primes have small image.
  have hex : ∃ n, 2 * (B n).card ≤ I.card := ⟨n, hn'⟩
  have hmin := Nat.find_min' hex hn'
  have hf := Nat.find_spec hex
  cases hN : Nat.find hex with
  | zero =>
    have hB : B 0 = I := filter_eq_self.mpr fun i hi ↦ small_zero p (ha i hi)
    rw [hN, hB] at hf
    have := card_pos.mpr hI0
    omega
  | succ m =>
    have hm := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [hN] at hmin hf
    have hn₀ := times_mem.mp hn
    refine ⟨m, by rw [pow_succ]; omega, (lt_of_not_ge hm).le, ?_⟩
    change I.card ≤ 2 * (I.filter fun i ↦ R ≤ q (m+1) i).card
    have hc : (B (m+1)).card + (I.filter fun i ↦ R ≤ q (m+1) i).card = I.card := by
      simpa only [B, not_lt] using
        card_filter_add_card_filter_not (s := I) (fun i ↦ q (m+1) i < R)
    omega

end Moat.Inv
