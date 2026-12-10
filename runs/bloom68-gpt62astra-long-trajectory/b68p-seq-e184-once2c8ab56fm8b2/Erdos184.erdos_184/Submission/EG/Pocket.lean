import Submission.EG.Traces
import Submission.EG.PocketFrame

/-! # A heavy cycle or an endpoint pocket

All cycle weights and the trapping condition use the ambient graph. Only the
thickness conclusion uses the induced graph; at the trapped vertices these
two degrees agree. -/

namespace EG

/-- Weight at a vertex of ambient degree `d`. -/
noncomputable def wt (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 + (1 : ℝ) / 20000))

theorem wt_nonneg (d : ℕ) : 0 ≤ wt d := Real.rpow_nonneg (Nat.cast_nonneg d) _

/-- Below the thickness threshold, a positive degree gives at least `8/n`
weight once `n` is sufficiently large. The exponent gain absorbs the eight. -/
private theorem weight_of_low_degree {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (hscale : 8 ^ 20000 ≤ n) (hlow : d ^ 10000 ≤ n ^ 9999) : 8 / (n : ℝ) ≤ wt d := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h₈ : (8 : ℝ) ^ (20000 : ℕ) ≤ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hscale
  have hroot : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 20000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 20000) (by decide) (Real.rpow_nonneg hn₀.le _)
    rw [one_div, show ((n : ℝ) ^ (20000 : ℝ)⁻¹) ^ (20000 : ℕ) = n by
      simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 20000) hn₀.le (by decide)]
    exact h₈
  have hdroot : (d : ℝ) ≤ (n : ℝ) ^ (9999 / 10000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 10000) (by decide) (Real.rpow_nonneg hn₀.le _)
    rw [← Real.rpow_mul_natCast hn₀.le, show (9999 / 10000 : ℝ) * (10000 : ℕ) =
      (9999 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hlow
  have hprod : (8 : ℝ) * (d : ℝ) ^ (1 + 1 / 20000 : ℝ) ≤ n := calc
    _ ≤ (n : ℝ) ^ (1 / 20000 : ℝ) * ((n : ℝ) ^ (9999 / 10000 : ℝ)) ^ (1 + 1 / 20000 : ℝ) :=
      mul_le_mul hroot (Real.rpow_le_rpow hd₀.le hdroot (by norm_num))
        (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hn₀.le _)
    _ = (n : ℝ) ^ (1 / 20000 + (9999 / 10000) * (1 + 1 / 20000) : ℝ) := by
      rw [← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
    _ ≤ n := Real.rpow_le_self_of_one_le hn₁ (by norm_num)
  rw [wt, Real.rpow_neg hd₀.le, ← one_div]
  exact (div_le_div_iff₀ hn₀ (Real.rpow_pos_of_pos hd₀ _)).mpr (by simpa using hprod)

private theorem sum_weight_of_low_degrees {S B W : Finset ℕ} {E : Edges} {n : ℕ}
    (hB : B ⊆ S) (hn : 0 < n) (hscale : 8 ^ 20000 ≤ n) (hcount : n ≤ 8 * B.card)
    (hlow : ∀ v ∈ B, 0 < (nbr W E v).card ∧ (nbr W E v).card ^ 10000 ≤ n ^ 9999) :
    1 ≤ ∑ v ∈ S, wt (nbr W E v).card := calc
  (1 : ℝ) ≤ (8 * B.card) / (n : ℝ) := (one_le_div (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
    (by exact_mod_cast hcount)
  _ = ∑ _v ∈ B, 8 / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm]
  _ ≤ ∑ v ∈ B, wt (nbr W E v).card := Finset.sum_le_sum fun v hv =>
    weight_of_low_degree hn (hlow v hv).1 hscale (hlow v hv).2
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB fun v _ _ => wt_nonneg _

/-- A finite graph with an edge has either an ambient-weight-at-least-one
simple cycle, or a nonempty set of trapped endpoints in a pocket of at most
eight times their size. Every large such pocket produced here is thick. -/
theorem endpoint_pocket :
    ∃ N0 : ℕ, ∀ {W : Finset ℕ} {E : Edges}, On W E → E.Nonempty →
      (∃ (a : ℕ) (l : List ℕ), (a :: l).Nodup ∧ 2 ≤ l.length ∧
        edgesOf ((a :: l) ++ [a]) ⊆ E ∧ (a :: l).toFinset ⊆ W ∧
        1 ≤ ∑ v ∈ (a :: l).toFinset, wt (nbr W E v).card) ∨
      ∃ T X : Finset ℕ, T ⊆ W ∧ X ⊆ T ∧ X.Nonempty ∧ T.card ≤ 8 * X.card ∧
        hits X E ⊆ inside T E ∧ (T.card ≤ N0 ∨ Thick T X (inside T E)) := by
  classical
  refine ⟨8 ^ 20000, ?_⟩
  intro W E hO hE
  obtain ⟨a, l, T, A, f⟩ := Pocket.endpoint_frame hO hE
  have hTW := f.trapped.trans f.vertices
  have hpos := Finset.card_pos.mpr (Finset.Nonempty.mono f.subset f.nonempty)
  by_cases hsmall : T.card ≤ 8 ^ 20000
  · exact Or.inr ⟨T, A, hTW, f.subset, f.nonempty,
      f.size.trans (Nat.mul_le_mul_right A.card (by decide)),
      Pocket.hits_inside hO f.subset f.neighbors, Or.inl hsmall⟩
  let X := A.filter fun x => T.card ^ 9999 ≤ (nbr W E x).card ^ 10000
  have hXA : X ⊆ A := Finset.filter_subset ..
  have hXT := hXA.trans f.subset
  by_cases hgood : T.card ≤ 8 * X.card
  · refine Or.inr ⟨T, X, hTW, hXT, Finset.card_pos.mp (by omega), hgood,
      Pocket.hits_inside hO hXT (fun x hx => f.neighbors x (hXA hx)), Or.inr ?_⟩
    intro x hx
    rw [Pocket.nbr_inside_eq hTW (hXT hx) (f.neighbors x (hXA hx))]
    exact (Finset.mem_filter.mp hx).2
  · have hlarge := lt_of_not_ge hsmall
    have htwo : 2 ≤ (8 : ℕ) ^ 20000 := (by decide : 2 ≤ (8 : ℕ) ^ 1).trans
      (pow_le_pow_right' (by decide : 1 ≤ (8 : ℕ)) (by decide : 1 ≤ 20000))
    have hlen : 2 ≤ l.length := by
      have hc := Finset.card_le_card f.trapped
      rw [List.toFinset_card_of_nodup f.nodup, List.length_cons] at hc
      have ht := htwo.trans_lt hlarge
      omega
    refine Or.inl ⟨a, l, f.nodup, hlen, f.edges, f.vertices, ?_⟩
    apply sum_weight_of_low_degrees (B := A \ X) (n := T.card)
      (Finset.sdiff_subset.trans (f.subset.trans f.trapped)) hpos hlarge.le
    · have hsplit := Finset.card_sdiff_add_card_eq_card hXA
      have hsize := f.size
      omega
    · intro v hv
      obtain ⟨hvA, hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨f.positive v hvA, le_of_lt (lt_of_not_ge fun h => hvX (Finset.mem_filter.mpr ⟨hvA, h⟩))⟩

end EG
