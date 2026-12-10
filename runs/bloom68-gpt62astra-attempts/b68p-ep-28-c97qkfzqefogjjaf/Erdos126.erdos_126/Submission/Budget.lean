import Submission.Local

/-! ## The local score budget for ordered pairs -/

namespace Erdos126

/-- Group the pairs with matching keys by their common key. -/
private theorem collision_count {α : Type*} [DecidableEq α] (B : Finset ℕ) (T : Finset α)
    (f g : ℕ → α) (hf : ∀ a ∈ B, f a ∈ T) :
    (∑ z ∈ B ×ˢ B, if f z.1 = g z.2 then (1 : ℝ) else 0) =
      ∑ r ∈ T, ((B.filter fun a => f a = r).card : ℝ) * (B.filter fun b => g b = r).card := by
  rw [Finset.sum_product]
  simp only [Finset.sum_boole]
  simpa only [Finset.sum_const, nsmul_eq_mul, eq_comm] using
    (Finset.sum_fiberwise_of_maps_to' hf (fun r => ((B.filter fun b => g b = r).card : ℝ))).symm

/-- The mixed collision count is at most the ordinary collision count when
one of the key maps is obtained from the other by an injection. -/
private theorem opposite_le_equal {α : Type*} [DecidableEq α] (B : Finset ℕ)
    (k : ℕ → α) (op : α → α) (hop : Function.Injective op) :
    (∑ z ∈ B ×ˢ B, if k z.1 = op (k z.2) then (1 : ℝ) else 0) ≤
      ∑ z ∈ B ×ˢ B, if k z.1 = k z.2 then (1 : ℝ) else 0 := by
  let l a := op (k a)
  let T := B.image k ∪ B.image l
  have hk : ∀ a ∈ B, k a ∈ T := fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem k ha)
  have hl : ∀ a ∈ B, l a ∈ T := fun a ha => Finset.mem_union_right _ (Finset.mem_image_of_mem l ha)
  let n (f : ℕ → α) (r : α) : ℝ := (B.filter fun a => f a = r).card
  have count (f g : ℕ → α) (hf : ∀ a ∈ B, f a ∈ T) :
      (∑ z ∈ B ×ˢ B, if f z.1 = g z.2 then (1 : ℝ) else 0) =
        ∑ r ∈ T, n f r * n g r := collision_count B T f g hf
  have hsquare : ∑ r ∈ T, n l r * n l r = ∑ r ∈ T, n k r * n k r := by
    rw [← count l l hl, ← count k k hk]
    simp only [l, hop.eq_iff]
  change (∑ z ∈ B ×ˢ B, if k z.1 = l z.2 then (1 : ℝ) else 0) ≤ _
  rw [count k l hk, count k k hk]
  have h : ∑ r ∈ T, 2 * (n k r * n l r) ≤ ∑ r ∈ T, (n k r * n k r + n l r * n l r) :=
    Finset.sum_le_sum fun r _ => by nlinarith only [sq_nonneg (n k r - n l r)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsquare] at h
  linarith only [h]

/-- Removing the diagonal can increase the excess by at most one per vertex. -/
private theorem offDiag_level_le {B : Finset ℕ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hB : ∀ a ∈ B, 0 < a) :
    (∑ z ∈ B.offDiag, ((if e ≤ (primSum z.1 z.2).factorization p then (1 : ℝ) else 0) -
      (if e ≤ (primDiff z.1 z.2).factorization p then (1 : ℝ) else 0))) ≤ B.card := by
  let k := residueKey p e
  let opp (z : ℕ × ℕ) : ℝ := if k z.1 = oppKey (k z.2) then 1 else 0
  let same (z : ℕ × ℕ) : ℝ := if k z.1 = k z.2 then 1 else 0
  have hflip : Function.Involutive (@oppKey (p ^ e)) := fun x => by simp [oppKey]
  have hall : ∑ z ∈ B ×ˢ B, opp z ≤ ∑ z ∈ B ×ˢ B, same z :=
    opposite_le_equal B k oppKey hflip.injective
  simp only [← Finset.diag_union_offDiag B, Finset.sum_union (Finset.disjoint_diag_offDiag B)] at hall
  have hdiag : ∑ z ∈ B.diag, same z = B.card := by
    rw [Finset.sum_diag]
    simp [same]
  have hnonneg : 0 ≤ ∑ z ∈ B.diag, opp z := Finset.sum_nonneg fun z _ => by simp [opp, apply_ite]
  calc
    _ = ∑ z ∈ B.offDiag, (opp z - same z) := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
      simp only [opp, same, k, sum_level_iff (hB _ ha) (hB _ hb) hab hp he,
        diff_level_iff (hB _ ha) (hB _ hb) hab hp he]
    _ ≤ _ := by rw [Finset.sum_sub_distrib]; linarith only [hall, hdiag, hnonneg]

/-- The first `K` levels see exactly the valuation truncated at `K`. -/
private theorem count_levels (K v : ℕ) :
    (∑ j ∈ Finset.range K, if j + 1 ≤ v then (1 : ℝ) else 0) = (min K v : ℕ) := by
  have h : (Finset.range K).filter (fun j => j + 1 ≤ v) = Finset.range (min K v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    rfl
  rw [Finset.sum_boole, h, Finset.card_range]

/-- If the positive valuation is fully counted, truncating the negative one
can only increase the excess. -/
private theorem excess_le_levels {K u : ℕ} (hu : u ≤ K) (v : ℕ) :
    (u : ℝ) - v ≤ ∑ j ∈ Finset.range K, ((if j + 1 ≤ u then (1 : ℝ) else 0) -
      (if j + 1 ≤ v then (1 : ℝ) else 0)) := by
  rw [Finset.sum_sub_distrib, count_levels, count_levels, min_eq_right hu]
  exact sub_le_sub_left (by exact_mod_cast min_le_right K v) _

theorem score_budget {B : Finset ℕ} {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hB : ∀ a ∈ B, 0 < a)
    (hbound : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → primSum a b ≤ M) :
    (∑ z ∈ B.offDiag, score p z.1 z.2) ≤ (B.card : ℝ) * Real.log M := by
  let K := Nat.log p M
  let u (z : ℕ × ℕ) := (primSum z.1 z.2).factorization p
  let v (z : ℕ × ℕ) := (primDiff z.1 z.2).factorization p
  let L (j : ℕ) (z : ℕ × ℕ) : ℝ := (if j + 1 ≤ u z then 1 else 0) -
    (if j + 1 ≤ v z then 1 else 0)
  have hval {n : ℕ} (hn : n ≤ M) : n.factorization p ≤ K := by
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp
    · exact Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn₀).trans hn)
  have htot : (∑ z ∈ B.offDiag, ((u z : ℝ) - v z)) ≤ (B.card : ℝ) * K := calc
    _ ≤ ∑ z ∈ B.offDiag, ∑ j ∈ Finset.range K, L j z := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
      exact excess_le_levels (hval (hbound _ ha _ hb hab)) (v z)
    _ = ∑ j ∈ Finset.range K, ∑ z ∈ B.offDiag, L j z := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range K, (B.card : ℝ) :=
      Finset.sum_le_sum fun j _ => offDiag_level_le hp (Nat.succ_pos j) hB
    _ = _ := by simp [mul_comm]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hpow : (p : ℝ) ^ K ≤ M := by exact_mod_cast Nat.pow_log_le_self p hM.ne'
  have hKlog : (K : ℝ) * Real.log p ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) K) hpow
  calc
    (∑ z ∈ B.offDiag, score p z.1 z.2) = (∑ z ∈ B.offDiag, ((u z : ℝ) - v z)) * Real.log p :=
      (Finset.sum_mul ..).symm
    _ ≤ ((B.card : ℝ) * K) * Real.log p := mul_le_mul_of_nonneg_right htot hlog
    _ = (B.card : ℝ) * ((K : ℝ) * Real.log p) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hKlog (Nat.cast_nonneg _)

end Erdos126
