import Submission.Levels

/-! # A local logarithmic bound for one prime -/

namespace Erdos126

open Finset

section Collision

variable {α R : Type*} [DecidableEq α] [Fintype R] [DecidableEq R]

private def pairCount (I : Finset α) (f : α → R) (e : R ≃ R) :=
  ((I ×ˢ I).filter fun ij ↦ f ij.2 = e (f ij.1)).card

omit [DecidableEq α] in
private theorem byFibers (I : Finset α) (f : α → R) (e : R ≃ R) :
    pairCount I f e = ∑ r, (I.filter fun i ↦ f i = r).card * (I.filter fun j ↦ f j = e r).card := by
  let U := (I ×ˢ I).filter fun ij ↦ f ij.2 = e (f ij.1)
  calc
    pairCount I f e = ∑ r, (U.filter fun ij ↦ f ij.1 = r).card :=
      card_eq_sum_card_fiberwise (f := fun ij : α × α ↦ f ij.1) (s := U)
        (t := (univ : Finset R)) (by simp)
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [← card_product]
      congr 1
      ext ij
      simp only [U, mem_filter, mem_product]
      aesop

omit [DecidableEq α] in
private theorem pairCount_le_diagCount (I : Finset α) (f : α → R) (e : R ≃ R) :
    pairCount I f e ≤ pairCount I f (Equiv.refl R) := by
  let c r := (I.filter fun i ↦ f i = r).card
  rw [byFibers, byFibers]
  change (∑ r, c r * c (e r)) ≤ ∑ r, c r * c r
  simp only [← sq]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) univ c (fun r ↦ c (e r))
  have he : (∑ r, c (e r) ^ 2) = ∑ r, c r ^ 2 := e.sum_comp (fun r ↦ c r ^ 2)
  rw [he, ← sq] at h
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h

omit [Fintype R] in
private theorem diagCount_split (I : Finset α) (f : α → R) :
    pairCount I f (Equiv.refl R) = (I.offDiag.filter fun ij ↦ f ij.2 = f ij.1).card + I.card := by
  unfold pairCount
  have he : (I ×ˢ I).filter (fun ij ↦ f ij.2 = (Equiv.refl R) (f ij.1)) =
      (I.offDiag.filter fun ij ↦ f ij.2 = f ij.1) ∪ I.diag := by
    ext ⟨i,j⟩
    rw [mem_filter, mem_product, mem_union, mem_filter, mem_offDiag, mem_diag]
    dsimp
    by_cases h : i = j <;> simp_all
  have hd : Disjoint (I.offDiag.filter fun ij ↦ f ij.2 = f ij.1) I.diag := by
    rw [disjoint_left]
    simp only [mem_filter, mem_offDiag, mem_diag]
    aesop
  rw [he, card_union_of_disjoint hd, diag_card]

/-- Shifted collisions in ordered distinct pairs exceed ordinary collisions by at most `I.card`.
The codomain may include an unshifted label, such as a valuation stratum. -/
private theorem offDiag_shift_le (I : Finset α) (f : α → R) (e : R ≃ R) :
    (I.offDiag.filter fun ij ↦ f ij.2 = e (f ij.1)).card ≤
      (I.offDiag.filter fun ij ↦ f ij.2 = f ij.1).card + I.card := by
  rw [← diagCount_split]
  refine le_trans (b := pairCount I f e) (card_le_card ?_) (pairCount_le_diagCount I f e)
  intro ij hij
  obtain ⟨hi, hf⟩ := mem_filter.mp hij
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp hi).1, (mem_offDiag.mp hi).2.1⟩, hf⟩

end Collision

private theorem dvd_add_iff_opposite (q a b : ℕ) :
    q ∣ a + b ↔ (b : ZMod q) = -(a : ZMod q) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero, add_comm]

private theorem dvd_dist_iff_same (q a b : ℕ) :
    q ∣ Nat.dist a b ↔ (b : ZMod q) = (a : ZMod q) := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hab]
  · rw [Nat.dist_eq_sub_of_le_right hba, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hba]

/-- Count each level on the off-diagonal, keeping the valuation stratum in the collision label. -/
private theorem level_count_le {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (B : Finset ℕ)
    (hpos : ∀ x ∈ B, 0 < x) :
    (B.offDiag.filter fun z ↦ k ≤ (rsum z.1 z.2).factorization p).card ≤
      (B.offDiag.filter fun z ↦ k ≤ (rdiff z.1 z.2).factorization p).card + B.card := by
  classical
  let V := B.sup (fun x ↦ x.factorization p)
  let tag (x : ℕ) : Fin (V + 1) := ⟨min (x.factorization p) V, Nat.lt_succ_of_le (min_le_right ..)⟩
  have htag {x : ℕ} (hx : x ∈ B) : (tag x).val = x.factorization p :=
    min_eq_left (le_sup (f := fun x : ℕ ↦ x.factorization p) hx)
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f (x : ℕ) : Fin (V + 1) × ZMod (p ^ k) := (tag x, (ordCompl[p] x : ℕ))
  let e := (Equiv.refl (Fin (V + 1))).prodCongr (Equiv.neg (ZMod (p ^ k)))
  have hs : (B.offDiag.filter fun z ↦ k ≤ (rsum z.1 z.2).factorization p) =
      B.offDiag.filter (fun z ↦ f z.2 = e (f z.1)) := by
    apply filter_congr
    intro ⟨x, y⟩ hz
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hz
    change (k ≤ (rsum x y).factorization p) ↔
      (tag y, ((ordCompl[p] y : ℕ) : ZMod (p ^ k))) = (tag x, -((ordCompl[p] x : ℕ) : ZMod (p ^ k)))
    rw [sum_level_iff hp hk (hpos _ hx) (hpos _ hy), dvd_add_iff_opposite, Prod.mk.injEq,
      Fin.ext_iff, htag hx, htag hy, eq_comm]
  have hd : (B.offDiag.filter fun z ↦ k ≤ (rdiff z.1 z.2).factorization p) =
      B.offDiag.filter (fun z ↦ f z.2 = f z.1) := by
    apply filter_congr
    intro ⟨x, y⟩ hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    change (k ≤ (rdiff x y).factorization p) ↔
      (tag y, ((ordCompl[p] y : ℕ) : ZMod (p ^ k))) = (tag x, ((ordCompl[p] x : ℕ) : ZMod (p ^ k)))
    rw [diff_level_iff hp hk (hpos _ hx) (hpos _ hy) hne, dvd_dist_iff_same, Prod.mk.injEq,
      Fin.ext_iff, htag hx, htag hy, eq_comm]
  rw [hs, hd]
  exact offDiag_shift_le B f e

/-- A bounded natural-valued function is recovered by counting its positive levels. -/
private theorem sum_level_counts {α : Type*} (T : Finset α) (f : α → ℕ) (K : ℕ)
    (hf : ∀ z ∈ T, f z ≤ K) :
    (∑ k ∈ Ioc 0 K, (T.filter fun z ↦ k ≤ f z).card) = ∑ z ∈ T, f z := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [← card_filter]
  have he : (Ioc 0 K).filter (fun k ↦ k ≤ f z) = Ioc 0 (f z) := by
    ext k
    simp only [mem_filter, mem_Ioc]
    have := hf z hz
    omega
  rw [he, Nat.card_Ioc, Nat.sub_zero]

/-- For one prime, the total energy of ordered distinct pairs is at most `B.card * log H`. -/
theorem local_bound {p H : ℕ} (hp : p.Prime) (hH : 0 < H) (B : Finset ℕ)
    (hpos : ∀ x ∈ B, 0 < x) (hs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → rsum x y ≤ H)
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → rdiff x y ≤ H) :
    (∑ z ∈ B.offDiag, energy p z.1 z.2) ≤ (B.card : ℝ) * Real.log H := by
  let K := Nat.log p H
  let S (z : ℕ × ℕ) := (rsum z.1 z.2).factorization p
  let D (z : ℕ × ℕ) := (rdiff z.1 z.2).factorization p
  have cut {n : ℕ} (hn : n ≤ H) : n.factorization p ≤ K := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn0).trans hn)
  have hS : ∀ z ∈ B.offDiag, S z ≤ K := by
    intro z hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact cut (hs _ hx _ hy hne)
  have hD : ∀ z ∈ B.offDiag, D z ≤ K := by
    intro z hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact cut (hd _ hx _ hy hne)
  -- Sum the at-most-B.card excess over the K positive levels.
  have hnat : (∑ z ∈ B.offDiag, S z) ≤ (∑ z ∈ B.offDiag, D z) + K * B.card := by
    rw [← sum_level_counts B.offDiag S K hS, ← sum_level_counts B.offDiag D K hD]
    simpa only [S, D, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, Nat.nsmul_eq_mul] using
      sum_le_sum (s := Ioc 0 K) (fun k hk ↦ level_count_le hp (mem_Ioc.mp hk).1 B hpos)
  have hreal : (∑ z ∈ B.offDiag, (S z : ℝ)) ≤
      (∑ z ∈ B.offDiag, (D z : ℝ)) + (K : ℝ) * B.card := by
    exact_mod_cast hnat
  have hlog : (K : ℝ) * Real.log p ≤ Real.log H := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
    exact_mod_cast Nat.pow_log_le_self p hH.ne'
  calc
    (∑ z ∈ B.offDiag, energy p z.1 z.2) =
        ((∑ z ∈ B.offDiag, (S z : ℝ)) - (∑ z ∈ B.offDiag, (D z : ℝ))) * Real.log p := by
      simp only [S, D, energy, ← sum_mul, sum_sub_distrib]
    _ ≤ ((K : ℝ) * B.card) * Real.log p :=
      mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hreal) (Real.log_natCast_nonneg _)
    _ = (B.card : ℝ) * ((K : ℝ) * Real.log p) := by ring
    _ ≤ (B.card : ℝ) * Real.log H := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

end Erdos126
