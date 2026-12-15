import Submission.Slopes

/-! Simultaneous hits of two samples and a common pair of adjacent slopes. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d : ℕ} {z : Path} {I : Finset SP} {S : Finset ℕ}

def hit (I : Finset SP) (A : (i : SP) → Finset (F i)) (z : Path) (t : ℕ × ℕ) :=
  I.filter fun i ↦ red i (z t.1) ∈ A i ∧ red i (z t.2) ∈ A i

/-- At each prime the chance of hitting the list twice is the square of its mass. -/
private theorem avg_hit (hn : E ((j:ℤ)-5*d) ≤ (I.card:ℝ)) (A : (i : SP) → Finset (F i))
    (ha : ∀ i ∈ I, E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A i, freq S z i a) :
    E ((j:ℤ)-2000000005*d) ≤ 𝔼 t ∈ S ×ˢ S, ((hit I A z t).card:ℝ) := by
  have pair (i : SP) : (𝔼 t ∈ S ×ˢ S,
      if red i (z t.1) ∈ A i ∧ red i (z t.2) ∈ A i then (1:ℝ) else 0) =
      (∑ a ∈ A i, freq S z i a)^2 := by
    let q (u : ℕ) := red i (z u) ∈ A i
    rw [avg_ind, filter_product q q, card_product, card_product, Nat.cast_mul, Nat.cast_mul,
      freq, law_subset, div_pow, sq, sq]
    rfl
  simp only [hit, ← sum_boole]
  rw [expect_sum_comm]
  calc
    _ = E ((j:ℤ)-5*d) * E (-1000000000*(d:ℤ))^2 := by rw [E_pow, E_mul, E_eq]; omega
    _ ≤ (I.card:ℝ) * E (-1000000000*(d:ℤ))^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = ∑ _ ∈ I, E (-1000000000*(d:ℤ))^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [pair]
      exact pow_le_pow_left₀ (E_nonneg _) (ha i hi) 2

/-- The band size bounds the contribution of any single pair to the average. -/
private theorem many_hits (p : Params K j h b d) (hI : Band j I) (hne : S.Nonempty)
    (A : (i : SP) → Finset (F i))
    (hav : E ((j:ℤ)-2000000005*d) ≤ 𝔼 t ∈ S ×ˢ S, ((hit I A z t).card:ℝ)) :
    ((S ×ˢ S).card:ℝ) * E (-3000000000*(d:ℤ)) ≤
      (((S ×ˢ S).filter fun t ↦ E ((j:ℤ)-3000000000*d) ≤ ((hit I A z t).card:ℝ)).card:ℝ) := by
  let u (t : ℕ × ℕ) := ((hit I A z t).card:ℝ)
  let R := E ((j:ℤ)-3000000000*d)
  have hu (t) : u t ≤ E ((j:ℤ)+1) := by
    rw [← Int.natCast_add_one, ← E_natCast]
    exact Nat.cast_le.mpr ((card_filter_le ..).trans hI.card)
  have hle : (𝔼 t ∈ S ×ˢ S, u t) ≤
      𝔼 t ∈ S ×ˢ S, ((if R ≤ u t then (1:ℝ) else 0) * E ((j:ℤ)+1) + R) := by
    refine expect_le_expect fun t _ ↦ ?_
    split
    · rw [one_mul]; exact (hu t).trans (le_add_of_nonneg_right (E_nonneg _))
    · rename_i h
      rw [zero_mul, zero_add]; exact le_of_not_ge h
  rw [expect_add_distrib, expect_const (hne.product hne), ← expect_mul, avg_ind] at hle
  rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (hne.product hne)))]
  by_contra! hc
  have hm := mul_le_mul_of_nonneg_right hc.le (E_nonneg ((j:ℤ)+1))
  rw [E_mul] at hm
  have := p.dh
  have := p.hbig
  exact (hav.trans hle).not_gt ((E_sum_le hm (E_le.mpr (by omega))).trans_lt (E_lt.mpr (by omega)))

theorem crossed (p : Params K j h b d) (hI : Band j I) (hn : E ((j:ℤ)-5*d) ≤ (I.card:ℝ))
    (hne : S.Nonempty) (A : (i : SP) → Finset (F i))
    (ha : ∀ i ∈ I, Short b j d (A i) ∧ E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A i, freq S z i a) :
    ∃ m : ℕ, m ≤ 2^(j+1) ∧ ∃ T ⊆ S ×ˢ S, T.Nonempty ∧ (S.card:ℝ)^2 ≤ E (2*(j:ℤ))*T.card ∧
      ∀ t ∈ T,
        E ((j:ℤ)-5000000000*d) ≤ (((hit I A z t).filter fun i ↦ ((slope (A i) m).card:ℝ) < E ((j:ℤ)-50000000000*d)).card:ℝ) ∧
        E ((j:ℤ)-5000000000*d) ≤ (((hit I A z t).filter fun i ↦ E ((j:ℤ)-50000000000*d) ≤ ((slope (A i) (m+1)).card:ℝ)).card:ℝ) := by
  let U := (S ×ˢ S).filter fun t ↦ E ((j:ℤ)-3000000000*d) ≤ ((hit I A z t).card:ℝ)
  have hU : ((S ×ˢ S).card:ℝ) * E (-3000000000*(d:ℤ)) ≤ (U.card:ℝ) :=
    many_hits p hI hne A (avg_hit hn A fun i hi ↦ (ha i hi).2)
  have adj (t : ℕ × ℕ) (ht : t ∈ U) :=
    adjacent p (I := hit I A z t) (hI.sub (filter_subset ..)) (card_nonempty (mem_filter.mp ht).2)
      A fun i hi ↦ (ha i (mem_filter.mp hi).1).1
  choose! m hm hsmall hlarge using adj
  -- Pigeonhole the chosen slopes, including the right endpoint.
  let C := range (2^(j+1)+1)
  have hC : C.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hmap (t) (ht : t ∈ U) : m t ∈ C := mem_range.mpr (Nat.lt_succ_of_le (hm t ht))
  have hsize : (C.card:ℝ) ≤ E ((j:ℤ)+2) := by
    rw [show (j:ℤ)+2 = ↑(j+2:ℕ) by omega, ← E_natCast]
    apply Nat.cast_le.mpr
    rw [show C.card = 2^(j+1)+1 from card_range _, pow_succ 2 (j+1)]
    have : 0 < 2^(j+1:ℕ) := by positivity
    omega
  have hd := p.dh
  have hh := p.hbig
  have hbound : C.card • (((S ×ˢ S).card:ℝ) / E (2*(j:ℤ))) ≤ (U.card:ℝ) := by
    rw [nsmul_eq_mul, ← mul_div_assoc, mul_comm (C.card:ℝ), mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hU
    refine (div_le_div_of_nonneg_right hsize (E_nonneg _)).trans ?_
    rw [E_div, E_le]
    have := p.dlo
    have := p.bj
    omega
  obtain ⟨n, hn', hT⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hC hbound
  let T := U.filter fun t ↦ m t = n
  have hpos : 0 < ((S ×ˢ S).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hne.product hne))
  have hneT : T.Nonempty := card_pos.mp <| Nat.cast_pos.mp <| (div_pos hpos (E_pos _)).trans_le hT
  refine ⟨n, Nat.le_of_lt_succ (mem_range.mp hn'), T, (filter_subset ..).trans (filter_subset ..),
    hneT, ?_, ?_⟩
  · rw [div_le_iff₀ (E_pos _), card_product, Nat.cast_mul, ← sq, mul_comm _ (E _)] at hT
    exact hT
  intro t ht
  obtain ⟨ht, htn⟩ := mem_filter.mp ht
  have half (D : Finset SP) (hD : (hit I A z t).card ≤ 2 * D.card) :
      E ((j:ℤ)-5000000000*d) ≤ (D.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [E_two_mul]
    refine le_trans ?_ (show ((hit I A z t).card:ℝ) ≤ 2 * D.card by exact_mod_cast hD)
    exact (E_le.mpr (by omega)).trans (mem_filter.mp ht).2
  rw [← htn]
  exact ⟨half _ (hsmall t ht), half _ (hlarge t ht)⟩

end Moat.Inv
