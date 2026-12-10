import Submission.Packing

/-!
# Extracting one group by dependent random choice

Count incidences with root sets rather than introducing a probability space.
For each root set delete the first coordinates of its deficient ordered pairs;
this loses at most the number of such pairs. The finite counting argument and
power certificate are adapted from `BankCount.lean`.
-/
namespace EG.Grouping
open Finset
variable {V I : Type*} [DecidableEq V]

/-- Count incidences between left vertices and `r`-subsets of their neighborhoods. -/
private lemma incidence (Y : Finset I) (W : Finset V) (N : I → Finset V) (r : ℕ)
    (hN : ∀ x ∈ Y, N x ⊆ W) :
    (∑ B ∈ powersetCard r W, (Y.filter (fun x => B ⊆ N x)).card) =
      ∑ x ∈ Y, (N x).card.choose r := by
  classical
  calc
    _ = ∑ x ∈ Y, ((powersetCard r W).filter (fun B => B ⊆ N x)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun B x => B ⊆ N x)
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      have eq : ((powersetCard r W).filter (fun B => B ⊆ N x)) = powersetCard r (N x) := by
        ext B
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hN x hx), h.2⟩, h.1⟩⟩
      rw [eq, card_powersetCard]

/-- There are a bank of `r` *distinct* common vertices and a class of at least `k`
vertices in `Y`, every distinct pair having more than `a` common neighbors. -/
private theorem exists_bank_class [DecidableEq I] (Y : Finset I) (W : Finset V) (N : I → Finset V)
    (r d a k : ℕ) (hr : r ≤ W.card) (hN : ∀ x ∈ Y, N x ⊆ W)
    (hd : ∀ x ∈ Y, d ≤ (N x).card)
    (hcount : W.card.choose r * k + Y.card^2 * a.choose r ≤ Y.card * d.choose r) :
    ∃ B ⊆ W, B.card = r ∧ ∃ A ⊆ Y, k ≤ A.card ∧ (∀ x ∈ A, B ⊆ N x) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → a < (N x ∩ N y).card := by
  classical
  let P := powersetCard r W
  let YB (B : Finset V) := Y.filter (fun x => B ⊆ N x)
  let M (p : I × I) := N p.1 ∩ N p.2
  let Q := (Y ×ˢ Y).filter (fun p => p.1 ≠ p.2 ∧ (M p).card ≤ a)
  let QB (B : Finset V) := Q.filter (fun p => B ⊆ M p)
  let A (B : Finset V) := YB B \ ((QB B).image Prod.fst)
  have lo : Y.card * d.choose r ≤ ∑ B ∈ P, (YB B).card := by
    rw [incidence Y W N r hN]
    calc
      _ = ∑ _x ∈ Y, d.choose r := by simp
      _ ≤ _ := sum_le_sum (fun x hx => Nat.choose_le_choose r (hd x hx))
  have hM (p : I × I) (hp : p ∈ Q) : M p ⊆ W :=
    inter_subset_left.trans (hN p.1 (mem_product.mp (mem_filter.mp hp).1).1)
  have up : (∑ B ∈ P, (QB B).card) ≤ Y.card^2 * a.choose r := by
    rw [incidence Q W M r hM]
    calc
      _ ≤ ∑ _p ∈ Q, a.choose r := sum_le_sum (fun p hp => Nat.choose_le_choose r (mem_filter.mp hp).2.2)
      _ = Q.card * a.choose r := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [Q, pow_two] using
        (card_filter_le (Y ×ˢ Y) (fun p => p.1 ≠ p.2 ∧ (M p).card ≤ a)))
  have ex : ∃ B ∈ P, k ≤ (A B).card := by
    by_contra! hn
    have small : (∑ B ∈ P, (A B).card) < W.card.choose r * k := by
      calc
        _ < ∑ _B ∈ P, k := sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr hr) hn
        _ = _ := by simp [P, card_powersetCard]
    have xy : (∑ B ∈ P, (YB B).card) ≤ (∑ B ∈ P, (A B).card) + ∑ B ∈ P, (QB B).card := by
      rw [← sum_add_distrib]
      exact sum_le_sum (fun B _ => card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _))
    omega
  obtain ⟨B, hB, hk⟩ := ex
  have Ymem {x : I} (hx : x ∈ A B) : x ∈ Y ∧ B ⊆ N x :=
    mem_filter.mp (mem_sdiff.mp hx).1
  refine ⟨B, (mem_powersetCard.mp hB).1, (mem_powersetCard.mp hB).2, A B,
    fun _ hx => (Ymem hx).1, hk, fun _ hx => (Ymem hx).2, ?_⟩
  intro x hx y hy hxy
  by_contra! hbad
  have hQ : (x,y) ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨(Ymem hx).1, (Ymem hy).1⟩, hxy, hbad⟩
  have hQB : (x,y) ∈ QB B := mem_filter.mpr ⟨hQ, subset_inter (Ymem hx).2 (Ymem hy).2⟩
  exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y), hQB, rfl⟩)

/-- A sufficient input to `exists_bank_class` with powers only (no binomial coefficients). -/
private theorem power_certificate (s y r d a k : ℕ)
    (h : s^r*k + y^2*a^r ≤ y*(d+1-r)^r) :
    s.choose r*k + y^2*a.choose r ≤ y*d.choose r := by
  apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos r)
  calc
    r.factorial * (s.choose r*k + y^2*a.choose r) =
        s.descFactorial r*k + y^2*a.descFactorial r := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ s^r*k + y^2*a^r := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow s r))
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow a r))
    _ ≤ y*(d+1-r)^r := h
    _ ≤ y*d.descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial d r)
    _ = r.factorial * (y*d.choose r) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- Integral lower bound on neighborhood sizes. -/
noncomputable def degreeCut (s : ℕ) : ℕ := ⌈(s : ℝ)^(9996/10000 : ℝ)⌉₊

/-- Treat even pairs at the floored codegree threshold as deficient. -/
noncomputable def badCut (s : ℕ) : ℕ := ⌊(s : ℝ)^(96/100 : ℝ)⌋₊

/-- Every group pays for one color with at least this many vertices. -/
noncomputable def groupSize (s : ℕ) : ℕ := ⌈(s : ℝ)^(976/1000 : ℝ)⌉₊

/-- The discrete certificate at 55 roots gives the desired real codegree
bound, with no rounding loss in the lower bound on group size. -/
theorem one_group (W Y : Finset V) (R : ES V) (hs : 55 ≤ W.card)
    (hd : ∀ x ∈ Y, (W.card : ℝ)^(9996/10000 : ℝ) ≤ (nb W R x).card)
    (hc : W.card^55 * groupSize W.card + Y.card^2 * (badCut W.card)^55 ≤
      Y.card * (degreeCut W.card + 1 - 55)^55) :
    ∃ A ⊆ Y, groupSize W.card ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (W.card : ℝ)^(96/100 : ℝ) ≤ ((nb W R x ∩ nb W R y).card : ℝ) := by
  obtain ⟨_, _, _, A, hAY, hm, _, hp⟩ := exists_bank_class Y W (nb W R) 55
    (degreeCut W.card) (badCut W.card) (groupSize W.card) hs
    (fun x _ => filter_subset _ _) (fun x hx => Nat.ceil_le.mpr (hd x hx))
    (power_certificate _ _ _ _ _ _ hc)
  exact ⟨A, hAY, hm, fun x hx y hy hxy => (Nat.lt_of_floor_lt (hp x hx y hy hxy)).le⟩

end EG.Grouping
