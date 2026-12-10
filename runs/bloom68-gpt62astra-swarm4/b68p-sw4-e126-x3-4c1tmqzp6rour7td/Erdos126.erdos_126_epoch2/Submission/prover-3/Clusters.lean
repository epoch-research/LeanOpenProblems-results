import Submission.Model

/-! # A cluster bound from signed collisions at involutive levels -/

namespace E126Aux

/-- Summing a level over all ordered pairs gives a nonnegative result. -/
private theorem sum_levScore_nonneg {β : Type*} [DecidableEq β] (B : Finset ℕ)
    (c : ℕ → β) (opp : β → β) (hinv : Function.Involutive opp) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, levScore c opp x y := by
  classical
  let S := B.image c ∪ (B.image c).image opp
  have hc (x : ℕ) (hx : x ∈ B) : c x ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hclosed : ∀ z ∈ S, opp z ∈ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rw [hinv]
      exact Finset.mem_union_left _ hw
  let f (z : β) : ℝ := ∑ x ∈ B, if c x = z then 1 else 0
  have group_by_code (g : β → ℝ) : (∑ z ∈ S, f z * g z) = ∑ x ∈ B, g (c x) := by
    simp only [f, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => by simp [hc x hx]
  have hperm : (∑ z ∈ S, f (opp z) ^ 2) = ∑ z ∈ S, f z ^ 2 :=
    Finset.sum_nbij' opp opp hclosed hclosed (fun z _ => hinv z) (fun z _ => hinv z)
      (fun _ _ => rfl)
  have hsq : (∑ z ∈ S, f z ^ 2) - (∑ z ∈ S, f (opp z) ^ 2) ≤
      2 * ∑ z ∈ S, f z * (f z - f (opp z)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    nlinarith only [sq_nonneg (f z - f (opp z))]
  rw [hperm] at hsq
  rw [Finset.sum_comm]
  calc
    0 ≤ ∑ z ∈ S, f z * (f z - f (opp z)) := by linarith
    _ = ∑ y ∈ B, (f (c y) - f (opp (c y))) := group_by_code _
    _ = ∑ y ∈ B, ∑ x ∈ B, levScore c opp x y := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [f, levScore, Finset.sum_sub_distrib]

/-- Move the index of a level outside the sum over pairs. -/
private theorem exchange_levels (B P : Finset ℕ) (K : ℕ → ℕ) (t : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ B, ∑ y ∈ B, ∑ p ∈ P, ∑ k ∈ Finset.range (K p), t p k x y) =
    ∑ p ∈ P, ∑ k ∈ Finset.range (K p), ∑ x ∈ B, ∑ y ∈ B, t p k x y := by
  calc
    _ = ∑ x ∈ B, ∑ p ∈ P, ∑ k ∈ Finset.range (K p), ∑ y ∈ B, t p k x y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-- The shared levels alone contribute a lower bound for the total score. -/
private theorem score_total_lower {P B : Finset ℕ} {K : ℕ → ℕ} {β : ℕ → ℕ → Type*}
    [∀ p k, DecidableEq (β p k)] {c : (p k : ℕ) → ℕ → β p k}
    {opp : (p k : ℕ) → β p k → β p k} {q d : ℕ}
    (hinv : ∀ p ∈ P, ∀ k < K p, Function.Involutive (opp p k))
    (hn : ∀ p ∈ P, 0 ≤ Real.log p) (hq : q ∈ P) (hd : d ≤ K q)
    (hs : ∀ k < d, ∀ x ∈ B, ∀ y ∈ B, levScore (c q k) (opp q k) x y = 1) :
    (B.card : ℝ) * (B.card * (d * Real.log q)) ≤ ∑ x ∈ B, ∑ y ∈ B, score P K c opp x y := by
  classical
  let W (p k : ℕ) := Real.log p * ∑ x ∈ B, ∑ y ∈ B, levScore (c p k) (opp p k) x y
  have heq : (∑ x ∈ B, ∑ y ∈ B, score P K c opp x y) = ∑ p ∈ P, ∑ k ∈ Finset.range (K p), W p k := by
    simpa only [score, W, Finset.mul_sum] using
      exchange_levels B P K (fun p k x y => Real.log p * levScore (c p k) (opp p k) x y)
  have hW (p : ℕ) (hp : p ∈ P) (k : ℕ) (hk : k ∈ Finset.range (K p)) : 0 ≤ W p k :=
    mul_nonneg (hn p hp) (sum_levScore_nonneg B _ _ (hinv p hp k (Finset.mem_range.mp hk)))
  have hWq (k : ℕ) (hk : k ∈ Finset.range d) : W q k = Real.log q * ((B.card : ℝ) * B.card) := by
    apply congrArg (Real.log q * ·)
    calc
      _ = ∑ _x ∈ B, ∑ _y ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun x hx =>
        Finset.sum_congr rfl fun y hy => hs k (Finset.mem_range.mp hk) x hx y hy
      _ = _ := by simp
  rw [heq]
  calc
    _ = ∑ _k ∈ Finset.range d, Real.log q * ((B.card : ℝ) * B.card) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = ∑ k ∈ Finset.range d, W q k := Finset.sum_congr rfl fun k hk => (hWq k hk).symm
    _ ≤ ∑ k ∈ Finset.range (K q), W q k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hd) (fun k hk _ => hW q hq k hk)
    _ ≤ ∑ p ∈ P, ∑ k ∈ Finset.range (K p), W p k :=
      Finset.single_le_sum (fun p hp => Finset.sum_nonneg (hW p hp)) hq

/-- A cluster sharing `d` positive levels has size bounded by the total level budget. -/
theorem cluster_bound {P B : Finset ℕ} {K : ℕ → ℕ} {β : ℕ → ℕ → Type*}
    [∀ p k, DecidableEq (β p k)] {c : (p k : ℕ) → ℕ → β p k}
    {opp : (p k : ℕ) → β p k → β p k} {L : ℝ} {q d : ℕ}
    (hinv : ∀ p ∈ P, ∀ k < K p, Function.Involutive (opp p k))
    (hn : ∀ p ∈ P, 0 ≤ Real.log p) (hL : ∀ p ∈ P, (K p : ℝ) * Real.log p ≤ L)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → score P K c opp x y ≤ 0) (hq : q ∈ P) (hd : d ≤ K q)
    (hs : ∀ k < d, ∀ x ∈ B, ∀ y ∈ B, levScore (c q k) (opp q k) x y = 1) (hB : B.Nonempty) :
    (B.card : ℝ) * (d * Real.log q) ≤ P.card * L := by
  classical
  have diag (x : ℕ) : score P K c opp x x ≤ P.card * L := calc
    _ ≤ ∑ _p ∈ P, L := by
      unfold score
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ _k ∈ Finset.range (K p), Real.log p := by
          apply Finset.sum_le_sum
          intro k hk
          have hlev : levScore (c p k) (opp p k) x x ≤ 1 := by
            unfold levScore
            split_ifs <;> norm_num
          simpa using mul_le_mul_of_nonneg_left hlev (hn p hp)
        _ = (K p : ℝ) * Real.log p := by simp
        _ ≤ L := hL p hp
    _ = _ := by simp
  have row (x : ℕ) (hx : x ∈ B) : (∑ y ∈ B, score P K c opp x y) ≤ P.card * L := calc
    _ ≤ ∑ y ∈ B, if x = y then P.card * L else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : x = y
      · subst y
        simpa using diag x
      · simpa [h] using hoff x hx y hy h
    _ = _ := by simp [hx]
  have upper : (∑ x ∈ B, ∑ y ∈ B, score P K c opp x y) ≤ B.card * (P.card * L) := calc
    _ ≤ ∑ _x ∈ B, P.card * L := Finset.sum_le_sum row
    _ = _ := by simp
  exact le_of_mul_le_mul_left ((score_total_lower hinv hn hq hd hs).trans upper)
    (by exact_mod_cast hB.card_pos)

end E126Aux
