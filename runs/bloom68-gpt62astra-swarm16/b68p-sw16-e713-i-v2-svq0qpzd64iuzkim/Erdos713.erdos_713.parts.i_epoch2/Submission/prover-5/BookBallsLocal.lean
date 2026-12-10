import Submission.BookBallsIncidence

/-! # Local concentration of partners of a nice center

Average once in the first neighbor coordinate to fix a single pocket. For
this pocket, the sum of the codegree deficits is small. Thus almost `d`
vertices share all but a small fraction of the center's neighborhood.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab.BallProof

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def rowBad (L : ℕ) (d a : ℝ) (x y : V) : Finset V :=
  (G.neighborFinset x).filter fun z ↦ ¬ Nice G L d a x y z

private theorem nPairs_rows (L : ℕ) (d a : ℝ) (x : V) :
    nPairs G L d a x = ∑ y ∈ G.neighborFinset x, ((rowBad G L d a x y).card : ℝ) := by
  simp only [nPairs, rowBad, card_filter, sum_product, Nat.cast_sum]

/-- High capacities use up an entire row of the bad-pair budget. -/
theorem center_caps {L : ℕ} {d D e a b : ℝ} {x : V} (I : Input G L d D e) (ha : 0 ≤ a)
    (hk : 0 < degR G x) (hsmall : nPairs G L d a x ≤ b*(degR G x)^2) :
    (∑ y ∈ G.neighborFinset x, cap G L x y) ≤ (1+a+3*b)*d*degR G x := by
  let k := degR G x
  let f (y : V) : ℝ := (rowBad G L d a x y).card
  change 0 < k at hk
  change nPairs G L d a x ≤ b*k^2 at hsmall
  have h3 : 0 ≤ 3*d := by linarith only [I.dpos]
  have hbase : 0 ≤ (1+a)*d*k := mul_nonneg (mul_nonneg (by linarith only [ha]) I.dpos.le) hk.le
  have hrow (y : V) (hy : y ∈ G.neighborFinset x) :
      cap G L x y*k ≤ (1+a)*d*k + 3*d*f y := by
    by_cases hc : cap G L x y ≤ (1+a)*d
    · exact (mul_le_mul_of_nonneg_right hc hk.le).trans
        (le_add_of_nonneg_right (mul_nonneg h3 (Nat.cast_nonneg _)))
    · have he : rowBad G L d a x y = G.neighborFinset x :=
        filter_eq_self.mpr fun z _ hz ↦ hc hz.2.1
      have hf : f y = k := by simp [f, he, k, degR]
      rw [hf]
      linarith only [hbase, mul_le_mul_of_nonneg_right (I.capHi x y ((G.mem_neighborFinset x y).mp hy)) hk.le]
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = ∑ y ∈ G.neighborFinset x, cap G L x y*k := sum_mul ..
    _ ≤ ∑ y ∈ G.neighborFinset x, ((1+a)*d*k + 3*d*f y) := sum_le_sum hrow
    _ = k*((1+a)*d*k) + 3*d*nPairs G L d a x := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
        nPairs_rows, mul_sum, f, k, degR]
    _ ≤ (1+a+3*b)*d*k*k := by nlinarith only [mul_le_mul_of_nonneg_left hsmall h3]

/-- A single pocket with many vertices and small *total* neighborhood deficit. -/
private theorem exists_pocket_budget {L : ℕ} {d a b : ℝ} {x : V} (hd : 0 ≤ d)
    (hb : b < 1) (hk : 0 < degR G x) (hsmall : nPairs G L d a x ≤ b*(degR G x)^2) :
    ∃ P : Finset V, (1-a)*d ≤ (P.card : ℝ) ∧
      (∑ u ∈ P, (degR G x - co G x u)) ≤ (2*a+2*b)*d*degR G x := by
  let k := degR G x
  have hne : (G.neighborFinset x).Nonempty := card_pos.mp (by simpa using Nat.cast_pos.mp hk)
  have hs : (∑ y ∈ G.neighborFinset x, ((rowBad G L d a x y).card : ℝ)) ≤
      ∑ _y ∈ G.neighborFinset x, b*k := calc
    _ = nPairs G L d a x := (nPairs_rows G L d a x).symm
    _ ≤ b*k^2 := hsmall
    _ = _ := by simp [k, degR]; ring
  obtain ⟨y, _, hrow⟩ := exists_le_of_sum_le hne hs
  have hgood : ∃ z ∈ G.neighborFinset x, Nice G L d a x y z := by
    by_contra! hall
    have he : rowBad G L d a x y = G.neighborFinset x := filter_eq_self.mpr hall
    have hk' : k ≤ b*k := by simpa [k, he, degR] using hrow
    linarith only [hk', mul_lt_mul_of_pos_right hb hk]
  obtain ⟨z₀, _, hn₀⟩ := hgood
  let P := pocket G L x y
  have hPl : (1-a)*d ≤ (P.card : ℝ) := hn₀.1.trans (Nat.cast_le.mpr (card_le_card hn₀.2.2))
  have hPu : (P.card : ℝ) ≤ (1+a)*d := (pocket_card G L x y).le.trans hn₀.2.1
  have hdef (z : V) :
      (P.card : ℝ) - (P ∩ G.neighborFinset z).card ≤
        2*a*d + if ¬ Nice G L d a x y z then 2*d else 0 := by
    by_cases hn : Nice G L d a x y z
    · rw [if_neg (not_not.mpr hn), add_zero]
      have hsub : Book713.common G y z ⊆ P ∩ G.neighborFinset z := fun u hu ↦
        mem_inter.mpr ⟨hn.2.2 hu, (G.mem_neighborFinset z u).mpr ((Book713.mem_common G).mp hu).2⟩
      have ht : (1-a)*d ≤ ((P ∩ G.neighborFinset z).card : ℝ) :=
        hn.1.trans (Nat.cast_le.mpr (card_le_card hsub))
      linarith only [hPu, ht]
    · rw [if_pos hn]
      linarith only [hPu, Nat.cast_nonneg (α := ℝ) (P ∩ G.neighborFinset z).card, Nat.cast_nonneg (α := ℝ) P.card]
  refine ⟨P, hPl, ?_⟩
  calc
    _ = ∑ z ∈ G.neighborFinset x, ((P.card : ℝ) - (P ∩ G.neighborFinset z).card) := by
      simp only [sum_sub_distrib, sum_co, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, degR]
      ring
    _ ≤ ∑ z ∈ G.neighborFinset x, (2*a*d + if ¬ Nice G L d a x y z then 2*d else 0) :=
      sum_le_sum fun z _ ↦ hdef z
    _ = k*(2*a*d) + (rowBad G L d a x y).card*(2*d) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
        k, degR, rowBad]
    _ ≤ (2*a+2*b)*d*k := by
      nlinarith only [mul_le_mul_of_nonneg_right hrow (show 0 ≤ 2*d by linarith only [hd])]

/-- Strong partners are defined using only the degree of the center; symmetry
of this predicate is neither required nor presumed. -/
def strong (t : ℝ) (x : V) : Finset V :=
  univ.filter fun u ↦ (1-t)*degR G x ≤ co G x u

/-- Many partners have codegree at least `(1-t)*deg(x)`, before restriction to `T`. -/
theorem many_strong {L : ℕ} {d a b t : ℝ} {x : V} (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t < 1)
    (ha2 : a ≤ t^2) (hb2 : b ≤ t^2) (hk : 0 < degR G x)
    (hsmall : nPairs G L d a x ≤ b*(degR G x)^2) :
    (1-5*t)*d ≤ ((strong G t x).card : ℝ) := by
  let k := degR G x
  have ht2 : t^2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left ht1.le ht.le]
  obtain ⟨P, hPl, hbudget⟩ := exists_pocket_budget G hd ((hb2.trans ht2).trans_lt ht1) hk hsmall
  let B := P \ strong G t x
  have hB (u : V) (hu : u ∈ B) : t*k ≤ k - co G x u := by
    have h := (mem_sdiff.mp hu).2
    simp only [strong, mem_filter, mem_univ, true_and, not_le] at h
    linarith only [h]
  have hweak : (B.card : ℝ) ≤ 4*t*d := by
    apply le_of_mul_le_mul_right _ (mul_pos ht hk : 0 < t*k)
    calc
      _ = ∑ _u ∈ B, t*k := by simp
      _ ≤ ∑ u ∈ B, (k - co G x u) := sum_le_sum hB
      _ ≤ ∑ u ∈ P, (k - co G x u) := sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun u _ _ ↦ sub_nonneg.mpr (co_le_degree G x u)
      _ ≤ (2*a+2*b)*d*k := hbudget
      _ ≤ (4*t*d)*(t*k) := by
        have hcoef : 2*a+2*b ≤ 4*t^2 := by linarith only [ha2, hb2]
        nlinarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg hd hk.le)]
  have hpart : (P.card : ℝ) ≤ B.card + ((strong G t x).card : ℝ) :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s := P) (t := strong G t x))
  linarith only [hPl, hweak, hpart, mul_le_mul_of_nonneg_right (ha2.trans ht2) hd]

end MarkStab.BallProof
