import Submission.Defs

namespace Erdos126

open Finset

/-- Relabeling the second coordinate injectively cannot increase the number of
matching pairs on the full square. Restricting to the off-diagonal then costs
at most one pair per element of `B`. -/
private theorem offDiag_matches_le {α β : Type*} [DecidableEq β] (B : Finset α)
    (f : α → β) (j : β → β) (hj : Function.Injective j) :
    (B.offDiag.filter (fun z => f z.1 = j (f z.2))).card ≤
      (B.offDiag.filter (fun z => f z.1 = f z.2)).card + B.card := by
  classical
  let g x := j (f x)
  let U := B.image f ∪ B.image g
  let c (a : α → β) (u : β) := (B.filter (fun x => a x = u)).card
  let M (a b : α → β) := (B ×ˢ B).filter (fun z => a z.1 = b z.2)
  have group (a b : α → β) (ha : ∀ x ∈ B, a x ∈ U) :
      (M a b).card = ∑ u ∈ U, c a u * c b u := by
    calc
      (M a b).card = ∑ u ∈ U, ((M a b).filter (fun z => a z.1 = u)).card :=
        card_eq_sum_card_fiberwise fun z hz => ha z.1 (mem_product.mp (mem_filter.mp hz).1).1
      _ = _ := by
        apply sum_congr rfl
        intro u _
        dsimp only [c]
        rw [← card_product]
        apply congrArg Finset.card
        ext z
        simp only [M, mem_filter, mem_product]
        grind
  have hf : ∀ x ∈ B, f x ∈ U := fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ B, g x ∈ U := fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
  have h : 2 * (M f g).card ≤ (M f f).card + (M g g).card := by
    rw [group f g hf, group f f hf, group g g hg, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun u _ => by
      simpa only [mul_assoc, sq] using two_mul_le_add_sq (c f u) (c g u)
  have hgg : M g g = M f f := by simp only [M, g, hj.eq_iff]
  rw [hgg] at h
  have hsub : B.offDiag ⊆ B ×ˢ B := fun z hz =>
    mem_product.mpr ⟨(mem_offDiag.mp hz).1, (mem_offDiag.mp hz).2.1⟩
  calc
    _ ≤ (M f g).card := card_le_card (filter_subset_filter _ hsub)
    _ ≤ (M f f).card := by omega
    _ ≤ _ := by
      dsimp only [M]
      rw [← B.diag_union_offDiag, filter_union, Nat.add_comm]
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_filter_le _ _).trans_eq B.diag_card

/-- Counting levels `1, …, K` of a valuation counts its truncation at `K`. -/
private theorem sum_level_cards {α : Type*} (s : Finset α) (v : α → ℕ) (K : ℕ) :
    (∑ k ∈ range K, (s.filter (fun x => k < v x)).card) = ∑ x ∈ s, min K (v x) := by
  calc
    _ = ∑ k ∈ range K, ∑ x ∈ s, if k < v x then (1 : ℕ) else 0 := by simp
    _ = ∑ x ∈ s, ∑ k ∈ range K, if k < v x then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      have h : (range K).filter (fun k => k < v x) = range (min K (v x)) := by
        ext k
        simp only [mem_filter, mem_range, lt_min_iff]
      simp [h]

/-- Total local gain on the ordered off-diagonal, bounded by the largest allowed
logarithmic reduced sum times the number of elements. -/
theorem energy_le {p : ℕ} {B : Finset ℕ} {D : ℝ} (hp : p.Prime) (hD0 : 0 ≤ D)
    (hb : ∀ x ∈ B, 0 < x) (hD : ∀ z ∈ B.offDiag, Real.log (rs z.1 z.2) ≤ D)
    (hs : ∀ {e x y : ℕ}, 0 < e → 0 < x → 0 < y →
      (e ≤ (rs x y).factorization p ↔ tag p e x = opp (tag p e y)))
    (hd : ∀ {e x y : ℕ}, 0 < e → 0 < x → 0 < y → x ≠ y →
      (e ≤ (rd x y).factorization p ↔ tag p e x = tag p e y)) :
    (∑ z ∈ B.offDiag, gap p z.1 z.2) ≤ (B.card : ℝ) * D := by
  classical
  obtain hB | hB := B.offDiag.eq_empty_or_nonempty
  · rw [hB, sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) hD0
  let S (z : ℕ × ℕ) := (rs z.1 z.2).factorization p
  let T (z : ℕ × ℕ) := (rd z.1 z.2).factorization p
  obtain ⟨w, hw, hmax⟩ := B.offDiag.exists_max_image S hB
  let K := S w
  have hK : (K : ℝ) * Real.log p ≤ D := by
    have hwpos : 0 < rs w.1 w.2 :=
      Nat.add_pos_left (Nat.div_gcd_pos_of_pos_left _ (hb _ (mem_offDiag.mp hw).1)) _
    calc
      (K : ℝ) * Real.log p = Real.log ((p : ℝ) ^ K) := (Real.log_pow _ _).symm
      _ ≤ Real.log (rs w.1 w.2) := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
        (by exact_mod_cast Nat.ordProj_le p hwpos.ne')
      _ ≤ D := hD w hw
  have level (k : ℕ) : (B.offDiag.filter (fun z => k < S z)).card ≤
      (B.offDiag.filter (fun z => k < T z)).card + B.card := by
    let f := tag p (k + 1)
    have hS (z) (hz : z ∈ B.offDiag) : k < S z ↔ f z.1 = opp (f z.2) := by
      obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hz
      exact hs (Nat.succ_pos k) (hb _ hx) (hb _ hy)
    have hT (z) (hz : z ∈ B.offDiag) : k < T z ↔ f z.1 = f z.2 := by
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
      exact hd (Nat.succ_pos k) (hb _ hx) (hb _ hy) hne
    have hi : Function.Involutive (@opp (p ^ (k + 1))) := fun u => by simp [opp]
    rw [filter_congr hS, filter_congr hT]
    exact offDiag_matches_le B f opp hi.injective
  have hval : (∑ z ∈ B.offDiag, S z) ≤ (∑ z ∈ B.offDiag, T z) + B.card * K := calc
    (∑ z ∈ B.offDiag, S z) = ∑ z ∈ B.offDiag, min K (S z) :=
      sum_congr rfl fun z hz => (min_eq_right (hmax z hz)).symm
    _ = ∑ k ∈ range K, (B.offDiag.filter (fun z => k < S z)).card :=
      (sum_level_cards _ _ _).symm
    _ ≤ ∑ k ∈ range K, ((B.offDiag.filter (fun z => k < T z)).card + B.card) :=
      sum_le_sum fun k _ => level k
    _ = (∑ z ∈ B.offDiag, min K (T z)) + B.card * K := by
      rw [sum_add_distrib, sum_level_cards]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_right (sum_le_sum fun z _ => min_le_right K (T z)) _
  have hcast : (∑ z ∈ B.offDiag, (S z : ℝ)) ≤
      (∑ z ∈ B.offDiag, (T z : ℝ)) + (B.card : ℝ) * K := by exact_mod_cast hval
  calc
    (∑ z ∈ B.offDiag, gap p z.1 z.2) =
        ((∑ z ∈ B.offDiag, (S z : ℝ)) - (∑ z ∈ B.offDiag, (T z : ℝ))) * Real.log p := by
      simp only [S, T, gap, mass, sum_sub_distrib, sub_mul, sum_mul]
    _ ≤ ((B.card : ℝ) * K) * Real.log p :=
      mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hcast) (Real.log_natCast_nonneg p)
    _ ≤ (B.card : ℝ) * D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)

end Erdos126
