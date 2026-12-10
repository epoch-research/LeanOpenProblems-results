import Submission.ShadowHighFree

/-! Highs for the ordinary tester `J` on the sequence of affine orders
`n = q³`, `q = 2^(2s+1)`. The graph has at least `q-1` neighbors per
vertex and avoids `J` by the characteristic-two polarity calculation. -/

namespace Shadow713

open Filter SimpleGraph

namespace HighPolarity

open Finset

/-- On a star there is a raw neighbor for every first coordinate. Discarding
the old first coordinate suffices to avoid a loop. -/
theorem degree_lower {K : Type*} [Field K] [Finite K] (σ : K →+* K) (p : Label K)
    [Fintype ((host σ).neighborSet p)] : Nat.card K - 1 ≤ (host σ).degree p := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let f : K ↪ Label K :=
    ⟨fun s ↦ (s, s * σ (x p) - t p, x p * σ s - y p), fun _ _ h ↦ congrArg Prod.fst h⟩
  calc Nat.card K - 1 = ((univ.erase (x p)).map f).card := by
         rw [card_map, card_erase_of_mem (mem_univ _), card_univ, Nat.card_eq_fintype_card]
       _ ≤ ((host σ).neighborFinset p).card := by
         apply card_le_card
         intro a ha
         obtain ⟨s, hs, rfl⟩ := mem_map.mp ha
         rw [mem_neighborFinset]
         exact ⟨fun h ↦ ne_of_mem_erase hs (congrArg Prod.fst h).symm,
           add_sub_cancel _ _, add_sub_cancel _ _⟩
       _ = _ := rfl

abbrev Binary (s : ℕ) := GaloisField 2 (2 * s + 1)

def q (s : ℕ) : ℕ := 2 ^ (2 * s + 1)

theorem field_order (s : ℕ) : Nat.card (Binary s) = q s :=
  GaloisField.card 2 _ (Nat.succ_ne_zero _)

/-- The Tits automorphism of the binary field of odd degree. -/
noncomputable def twist (s : ℕ) : Binary s ≃+* Binary s :=
  iterateFrobeniusEquiv (Binary s) 2 (s + 1)

theorem twist_apply (s : ℕ) (a : Binary s) : twist s a = a ^ (2 ^ (s + 1)) := rfl

theorem twist_square (s : ℕ) (a : Binary s) : twist s (twist s a) = a ^ 2 := by
  let _ : Fintype (Binary s) := Fintype.ofFinite _
  have hq : Fintype.card (Binary s) = 2 ^ (2 * s + 1) := Fintype.card_eq_nat_card.trans (field_order s)
  rw [twist_apply, twist_apply, ← pow_mul, ← pow_add, show s + 1 + (s + 1) = (2 * s + 1) + 1 by omega,
    pow_succ (2 : ℕ) (2 * s + 1), pow_mul, ← hq, FiniteField.pow_card]

noncomputable abbrev graph (s : ℕ) := host (twist s).toRingHom

theorem graph_order (s : ℕ) : Nat.card (Label (Binary s)) = (q s) ^ 3 := by
  simp only [Label, Nat.card_prod, field_order]; ring

theorem graph_free (s : ℕ) : J.Free (graph s) := host_free (twist s).toRingHom (twist_square s)

theorem graph_degree (s : ℕ) (p : Label (Binary s)) [Fintype ((graph s).neighborSet p)] :
    q s - 1 ≤ (graph s).degree p := by
  rw [← field_order]
  exact degree_lower (twist s).toRingHom p

end HighPolarity

open HighPolarity

/-- A finite extremal lower bound at each of the affine orders. -/
theorem high_count (s : ℕ) : (q s) ^ 3 * (q s - 1) ≤ 2 * extremalNumber ((q s) ^ 3) J := by
  classical
  let _ : Fintype (Label (Binary s)) := Fintype.ofFinite _
  have hc : Fintype.card (Label (Binary s)) = (q s) ^ 3 := Fintype.card_eq_nat_card.trans (graph_order s)
  have he := card_edgeFinset_le_extremalNumber (graph_free s)
  rw [hc] at he
  calc
    _ = ∑ _p : Label (Binary s), (q s - 1) := by simp [hc]
    _ ≤ ∑ p, (graph s).degree p := Finset.sum_le_sum fun p _ ↦ graph_degree s p
    _ = 2 * (graph s).edgeFinset.card := (graph s).sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left 2 he

/-- Unboundedly many orders attain any coefficient below `1/2` at exponent `4/3`. -/
theorem high (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop,
    (1 / 2 - ε) * (n : ℝ) ^ (4 / 3 : ℝ) ≤ (extremalNumber n J : ℝ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let s := max N M
  let Q := q s
  have hs : s ≤ Q := (show s ≤ 2 * s + 1 by omega).trans Nat.lt_two_pow_self.le
  have hN : N ≤ Q := (Nat.le_max_left _ _).trans hs
  have hMQ : M ≤ Q := (Nat.le_max_right _ _).trans hs
  have hQ : 1 ≤ Q := Nat.two_pow_pos _
  refine ⟨Q ^ 3, hN.trans (Nat.le_self_pow (by decide) _), ?_⟩
  have hεQ : 1 ≤ ε * (Q : ℝ) := by
    have := (div_lt_iff₀ hε).mp (hM.trans_le (Nat.cast_le.mpr hMQ))
    simpa only [mul_comm] using this.le
  have hcount : (Q : ℝ) ^ 3 * ((Q : ℝ) - 1) ≤ 2 * (extremalNumber (Q ^ 3) J : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (high_count s)
    change ((Q ^ 3 * (Q - 1) : ℕ) : ℝ) ≤ _ at hc
    push_cast [Nat.cast_sub hQ] at hc
    exact hc
  have hpow : ((Q ^ 3 : ℕ) : ℝ) ^ (4 / 3 : ℝ) = (Q : ℝ) ^ 4 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (Q : ℝ) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow]
  have hnon : 0 ≤ (Q : ℝ) ^ 3 := by positivity
  nlinarith only [hcount, mul_le_mul_of_nonneg_right hεQ hnon, hnon]

end Shadow713
