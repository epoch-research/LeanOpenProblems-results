import Submission.Upper.AuxiliaryBounds

/-! Summation of endpoint estimates and exact real-power bounds in almost-regular hosts. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function SimpleGraph
open scoped Classical

/-- Sum over all ordered endpoint pairs, including the empty diagonal fibres. -/
theorem card_le_of_endpoint_bounds {n L : ℕ} {G : SimpleGraph (Fin n)}
    (s : Finset (FPath G L)) (B : ℝ)
    (hB : ∀ u v : Fin n,
      ((s.filter (fun p => p.val.start = u ∧ p.val.finish = v)).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ (n : ℝ)^2 * B := by
  have he : s.card = ∑ z : Fin n × Fin n,
      (s.filter (fun p => (p.val.start, p.val.finish) = z)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [he, Nat.cast_sum]
  calc
    _ ≤ ∑ _z : Fin n × Fin n, B := by
      apply sum_le_sum
      rintro ⟨u, v⟩ _
      simpa only [Prod.mk.injEq] using hB u v
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- The clean-path argument gives the exact exponent, not a rounded integer
power: `d^(ell+1-beta) <= B*n`, for every fixed almost-regularity constant. -/
theorem conditional_degree_bound {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {side : W → Bool} {ell : ℕ} (hell : 1 ≤ ell)
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (β : ℝ) (hβ : 0 ≤ β)
    (hupper : HasUpper H (1+β))
    (hcopy : ApexSubdivision.CopyProperty F H side (ell-1))
    (hneg : PathNegligible F ell) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (B : ℝ) (d₀ : ℕ), 0 < B ∧ 1 ≤ d₀ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        0 < n → d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → F.Free G →
        (d : ℝ)^((ell : ℝ)+1-β) ≤ B*(n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell ≠ 0)
  obtain ⟨A, hA, hAupper⟩ := hupper
  obtain ⟨C, d₀, hC, hd₀, hclean⟩ := hneg.many_clean K hK
  let P := cleanPackingConstant C (k+1)
  let B : ℝ := 2^((k+1)+3) * ((P : ℝ)+1) * A * (2*(K : ℝ))^(1+β)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, d₀, hB, by omega, ?_⟩
  intro n G _ d hn hd hdg hfree
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let s := (univ : Finset (FPath G ((k+1)+2))).filter (FPath.Clean C (k+1))
  have hlower : (n : ℝ)*(d : ℝ)^((k+1)+2) ≤ 2^((k+1)+3)*(s.card : ℝ) := by
    exact_mod_cast hclean n G d hd hdg hfree
  have hsum : (s.card : ℝ) ≤ (n : ℝ)^2 * ((P : ℝ)*A*(2*((K*d : ℕ) : ℝ))^(1+β)) := by
    apply card_le_of_endpoint_bounds
    intro u v
    apply clean_endpoint_bound hH hside (by simpa using hcopy) hfree C (K*d)
      (fun w => (hdg w).2) β A hβ hA hAupper u v
    intro p hp
    exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hexp : ((k+1 : ℕ) : ℝ)+1-β = (((k+1)+2 : ℕ) : ℝ)-(1+β) := by push_cast; ring
  have hfactor : (2*((K*d : ℕ) : ℝ))^(1+β) = (2*(K : ℝ))^(1+β)*(d : ℝ)^(1+β) := by
    push_cast
    rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
  rw [hfactor] at hsum
  have htotal : (n : ℝ)*(d : ℝ)^((k+1)+2) ≤ B*(n : ℝ)^2*(d : ℝ)^(1+β) := by
    apply hlower.trans
    apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    dsimp [B]
    have hP : (P : ℝ) ≤ (P : ℝ)+1 := by linarith
    ring_nf
    exact le_add_of_nonneg_right (by positivity)
  have hdiv : (d : ℝ)^((k+1)+2) ≤ (B*(n : ℝ))*(d : ℝ)^(1+β) := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    convert htotal using 1 <;> first | rfl | ring
  rw [hexp, Real.rpow_sub hdR, Real.rpow_natCast]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hdR (1+β))).mpr hdiv

/-- A degree upper bound controls the actual number of edges. -/
theorem card_edges_le_degree_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (D : ℕ) (hD : ∀ v, G.degree v ≤ D) :
    G.edgeFinset.card ≤ n*D := by
  have he := G.sum_degrees_eq_twice_card_edges
  have hs : (∑ v, G.degree v) ≤ n*D := by
    calc
      _ ≤ ∑ _v : Fin n, D := sum_le_sum fun v _ => hD v
      _ = _ := by simp
  omega

/-- Full edge bound within each almost-regular class, including small degrees
and empty hosts. This is proved from the preceding exact power bound. -/
theorem conditional_almost_regular_upper {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {side : W → Bool} {ell : ℕ} (hell : 1 ≤ ell)
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : HasUpper H (1+β))
    (hcopy : ApexSubdivision.CopyProperty F H side (ell-1))
    (hneg : PathNegligible F ell) (K : ℕ) (hK : 1 ≤ K) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → F.Free G →
        (G.edgeFinset.card : ℝ) ≤ A*(n : ℝ)^(1+1/((ell : ℝ)+1-β)) := by
  obtain ⟨B, d₀, hB, hd₀, hbound⟩ := conditional_degree_bound hell hH hside β hβ
    hupper hcopy hneg K hK
  let r : ℝ := (ell : ℝ)+1-β
  let α : ℝ := 1/r
  have hr : 0 < r := by
    dsimp [r]
    have he : (1 : ℝ) ≤ ell := by exact_mod_cast hell
    linarith
  have hα : 0 < α := one_div_pos.mpr hr
  let A : ℝ := (K : ℝ)*((d₀ : ℝ)+B^α+1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro n G _ d hd hfree
  have he : (G.edgeFinset.card : ℝ) ≤ (n : ℝ)*((K : ℝ)*(d : ℝ)) := by
    exact_mod_cast card_edges_le_degree_bound G (K*d) (fun v => (hd v).2)
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, zero_mul] at he
    exact he.trans (by positivity)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hnα : 1 ≤ (n : ℝ)^α := Real.one_le_rpow hn1 hα.le
  have hd' : (d : ℝ) ≤ ((d₀ : ℝ)+B^α+1)*(n : ℝ)^α := by
    by_cases hdd : d₀ ≤ d
    · have hh := hbound n G d (Nat.pos_of_ne_zero hn) hdd hd hfree
      have hroot : (d : ℝ) ≤ (B*(n : ℝ))^α := by
        simpa only [α, one_div] using
          (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hr).mpr hh
      rw [Real.mul_rpow hB.le hnpos.le] at hroot
      apply hroot.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := Real.rpow_nonneg hB.le α
      have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
      linarith
    · have hsmall : (d : ℝ) ≤ d₀ := by exact_mod_cast (show d ≤ d₀ by omega)
      calc
        _ ≤ (d₀ : ℝ) := hsmall
        _ ≤ ((d₀ : ℝ)+B^α+1) := by have := Real.rpow_nonneg hB.le α; linarith
        _ ≤ ((d₀ : ℝ)+B^α+1)*(n : ℝ)^α := le_mul_of_one_le_right (by positivity) hnα
  apply he.trans
  change (n : ℝ)*((K : ℝ)*(d : ℝ)) ≤ A*(n : ℝ)^(1+α)
  rw [Real.rpow_add hnpos, Real.rpow_one]
  dsimp [A]
  calc
    _ ≤ (n : ℝ)*((K : ℝ)*(((d₀ : ℝ)+B^α+1)*(n : ℝ)^α)) := by gcongr
    _ = _ := by ring

end Erdos571.Upper
