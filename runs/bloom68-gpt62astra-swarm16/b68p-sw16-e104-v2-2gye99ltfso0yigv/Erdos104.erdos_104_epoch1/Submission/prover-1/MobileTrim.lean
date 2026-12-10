import FormalConjecturesUtil

/-! # Trimming prescribed squared lengths on unit circles

Elementary `K₂,₃`-freeness and Cauchy--Schwarz suffice, uniformly in the
real lengths (including zero). We discard a whole center whenever *any* two
of its distinct input sites have a squared distance in the menu.
-/

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

noncomputable section
namespace Erdos104.MobileTrim

/-- Imposing two squared distances to distinct centers admits at most two sites. -/
theorem circle_intersection {p q : ℝ²} (hne : p ≠ q) (T : Finset ℝ²) (a b : ℝ)
    (h : ∀ t ∈ T, dist t p ^ 2 = a ∧ dist t q ^ 2 = b) : T.card ≤ 2 := by
  by_contra! hh
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hh
  have same {s t : ℝ²} {p : ℝ²} (h : dist s p ^ 2 = dist t p ^ 2) : dist s p = dist t p :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h
  have he := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (Fact.out : Module.finrank ℝ ℝ² = 2)
    hne huv (rfl : dist u p = dist u p) (same ((h v hv).1.trans (h u hu).1.symm))
    (same ((h w hw).1.trans (h u hu).1.symm)) (rfl : dist u q = dist u q)
    (same ((h v hv).2.trans (h u hu).2.symm)) (same ((h w hw).2.trans (h u hu).2.symm))
  exact he.elim huw.symm hvw.symm

/-- Number of ordered pairs with a fixed squared distance (including diagonal pairs). -/
def edgeCount (P : Finset ℝ²) (d : ℝ) : ℕ :=
  ∑ p ∈ P, (P.filter fun q => dist p q ^ 2 = d).card

theorem edgeCount_sq_le (P : Finset ℝ²) (d : ℝ) : edgeCount P d ^ 2 ≤ 3 * P.card ^ 3 := by
  let N (p : ℝ²) := P.filter fun q => dist p q ^ 2 = d
  let rel (p : ℝ²) (e : ℝ² × ℝ²) := dist p e.1 ^ 2 = d ∧ dist p e.2 ^ 2 = d
  have ha (p : ℝ²) : P.offDiag.bipartiteAbove rel p = (N p).offDiag := by
    ext u
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter, N, rel]; tauto
  have hb (e : ℝ² × ℝ²) (he : e ∈ P.offDiag) : (P.bipartiteBelow rel e).card ≤ 2 :=
    circle_intersection (Finset.mem_offDiag.mp he).2.2 _ d d (fun _ ht => (Finset.mem_bipartiteBelow rel |>.mp ht).2)
  have hsum : ∑ p ∈ P, (N p).offDiag.card ≤ 2 * P.card ^ 2 := calc
    _ = ∑ p ∈ P, (P.offDiag.bipartiteAbove rel p).card := by simp_rw [ha]
    _ = ∑ e ∈ P.offDiag, (P.bipartiteBelow rel e).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _e ∈ P.offDiag, 2 := Finset.sum_le_sum hb
    _ ≤ _ := by simp [Finset.offDiag_card, sq]; omega
  have hn : ∑ p ∈ P, (N p).card ≤ P.card ^ 2 := calc
    _ ≤ ∑ _p ∈ P, P.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le ..
    _ = _ := by simp [sq]
  have hid (Q : Finset ℝ²) : Q.card^2 = Q.offDiag.card + Q.card := by
    rw [Finset.offDiag_card, sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
  have hdeg : ∑ p ∈ P, (N p).card ^ 2 ≤ 3 * P.card ^ 2 := by
    simp_rw [hid (N _), Finset.sum_add_distrib]; omega
  calc
    _ ≤ P.card * ∑ p ∈ P, (N p).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ P.card * (3 * P.card ^ 2) := Nat.mul_le_mul_left _ hdeg
    _ = _ := by ring

/-- Eligible unit-circle centers that would be lost to the menu `D`. -/
def badCenters (P T : Finset ℝ²) (D : Finset ℝ) : Finset ℝ² :=
  T.filter fun t => ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist t p = 1 ∧ dist t q = 1 ∧ dist p q ^ 2 ∈ D

private def pairs (P : Finset ℝ²) (d : ℝ) : Finset (ℝ² × ℝ²) :=
  P.offDiag.filter fun e => dist e.1 e.2 ^ 2 = d

private lemma pairs_le (P : Finset ℝ²) (d : ℝ) : (pairs P d).card ≤ edgeCount P d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := P) (by
    intro e he
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).1), edgeCount]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he, hp⟩ := Finset.mem_filter.mp he
    obtain ⟨he,hd⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_offDiag.mp he).2.1,hp ▸ hd⟩
  · intro e he f hf h
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h

private def pairCenters (T : Finset ℝ²) (e : ℝ² × ℝ²) : Finset ℝ² :=
  T.filter fun t => dist t e.1 = 1 ∧ dist t e.2 = 1

theorem pairCenters_le (T : Finset ℝ²) (e : ℝ² × ℝ²) (he : e.1 ≠ e.2) :
    (T.filter fun t => dist t e.1 = 1 ∧ dist t e.2 = 1).card ≤ 2 := by
  apply circle_intersection he _ 1 1
  intro t ht
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp ht
  simp [h₁,h₂]

theorem badCenters_le (P T : Finset ℝ²) (D : Finset ℝ) :
    (badCenters P T D).card ≤ ∑ d ∈ D, 2 * edgeCount P d := by
  let C := fun (d : ℝ) => (pairs P d).biUnion (pairCenters T)
  have hc (d : ℝ) : (C d).card ≤ 2 * edgeCount P d := calc
    _ ≤ (pairs P d).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e he =>
      pairCenters_le T e (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).2.2
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (pairs_le P d)
  apply le_trans (Finset.card_le_card (t := D.biUnion C) ?_) (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun d _ => hc d)))
  intro t ht
  obtain ⟨ht,p,hp,q,hq,hpq,h₁,h₂,hd⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_biUnion.mpr ⟨_,hd,Finset.mem_biUnion.mpr ⟨(p,q),Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩,rfl⟩,Finset.mem_filter.mpr ⟨ht,h₁,h₂⟩⟩⟩

/-- Quadratic second-moment form of the `O(|D| n^(3/2))` loss. -/
theorem badCenters_sq_le (P T : Finset ℝ²) (D : Finset ℝ) :
    (badCenters P T D).card ^ 2 ≤ 12 * D.card ^ 2 * P.card ^ 3 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [badCenters]
  obtain ⟨d,hd,hle⟩ := D.exists_max_image (edgeCount P) hD
  have hsum : (badCenters P T D).card ≤ D.card * (2*edgeCount P d) := calc
    _ ≤ _ := badCenters_le P T D
    _ ≤ ∑ _d' ∈ D, 2*edgeCount P d := Finset.sum_le_sum fun d' hd' => Nat.mul_le_mul_left _ (hle d' hd')
    _ = _ := by simp
  calc
    _ ≤ (D.card * (2*edgeCount P d))^2 := Nat.pow_le_pow_left hsum _
    _ = (4 * D.card^2) * edgeCount P d ^ 2 := by ring
    _ ≤ (4 * D.card^2) * (3 * P.card^3) := Nat.mul_le_mul_left _ (edgeCount_sq_le P d)
    _ = _ := by ring

/-- Remove all centers on which even one distinct pair has a length in `D`.
At the indicated threshold this keeps at least half the required density. -/
theorem trim (P T : Finset ℝ²) (D : Finset ℝ) (K : ℕ) (hd : P.card ^ 2 ≤ K * T.card)
    (hn : 48 * (K * D.card) ^ 2 ≤ P.card) :
    ∃ Q ⊆ T, P.card ^ 2 ≤ 2 * K * Q.card ∧
      ∀ t ∈ Q, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist t p = 1 → dist t q = 1 → dist p q ^ 2 ∉ D := by
  let B := badCenters P T D
  have hB : B ⊆ T := Finset.filter_subset ..
  have hsmall : (2 * K * B.card)^2 ≤ (P.card^2)^2 := calc
    _ = (2*K)^2 * B.card^2 := mul_pow ..
    _ ≤ (2*K)^2 * (12 * D.card^2 * P.card^3) := Nat.mul_le_mul_left _ (badCenters_sq_le P T D)
    _ = (48*(K*D.card)^2) * P.card^3 := by ring
    _ ≤ P.card * P.card^3 := Nat.mul_le_mul_right _ hn
    _ = _ := by ring
  have hsmall' := (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hsmall
  have hc := congrArg (K * ·) (Finset.card_sdiff_add_card_eq_card hB)
  rw [Nat.mul_add] at hc
  refine ⟨T \ B, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Nat.mul_assoc] at hsmall' ⊢; omega
  · intro t ht p hp q hq hpq h1 h2 hh
    obtain ⟨ht,hbt⟩ := Finset.mem_sdiff.mp ht
    exact hbt (Finset.mem_filter.mpr ⟨ht,p,hp,q,hq,hpq,h1,h2,hh⟩)

end Erdos104.MobileTrim
