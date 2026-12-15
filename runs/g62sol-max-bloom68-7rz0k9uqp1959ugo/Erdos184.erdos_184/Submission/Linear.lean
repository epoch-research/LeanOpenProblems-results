import Submission.DFS
import Submission.Greedy
import Submission.Compact
import Submission.CrossReduction
import Submission.HighMin
import Submission.SmallPower

/-!
# Summable density reduction

At level `j` the density cap is `2 * 2^j`. Remove cycles of length at least
`2^j (j+1)^2` and then partition the remainder by the DFS lemma. The cycle cost
and support inflation are both proportional to `(j+1)^(-2)`. On a dense
compact part, contraction pays for itself by retiring vertices, and passes the
remaining graph to the previous density level.
-/

namespace Erdos184

open SimpleGraph CoreThreshold
universe u

private noncomputable def coefficient (C : ℝ) (j : ℕ) : ℝ :=
  (2 * C + 4) * ((j : ℝ) + 1) / ((j : ℝ) + 2) - 2

private lemma coefficient_lower {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : C ≤ coefficient C j := by
  unfold coefficient
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hh : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ hh).mpr
  nlinarith only [mul_nonneg hC hj, hj]

private lemma coefficient_upper {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : coefficient C j ≤ 2 * C + 2 := by
  unfold coefficient
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hj).mpr
  linarith only [show (2 * C + 2 + 2) * ((j : ℝ) + 2) -
    (2 * C + 4) * ((j : ℝ) + 1) = 2 * C + 4 by ring, hC]

private lemma coefficient_step {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    (1 + 1 / ((j : ℝ) + 2)^2) * coefficient C j + 2 / ((j : ℝ) + 2)^2 ≤
      coefficient C (j + 1) := by
  let x : ℝ := j
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hx₂ : 0 < x + 2 := by linarith
  have hx₃ : 0 < x + 3 := by linarith
  have hh : (1 + 1 / (x + 2)^2) * ((x + 1) / (x + 2)) ≤ (x + 2) / (x + 3) := by
    field_simp
    ring_nf
    norm_num
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * C + 4 by linarith)
  unfold coefficient
  push_cast
  change (1 + 1 / (x + 2)^2) * ((2 * C + 4) * (x + 1) / (x + 2) - 2) +
    2 / (x + 2)^2 ≤ (2 * C + 4) * (x + 1 + 1) / (x + 1 + 2) - 2
  calc
    _ = (2 * C + 4) * ((1 + 1 / (x + 2)^2) * ((x + 1) / (x + 2))) - 2 := by ring
    _ ≤ (2 * C + 4) * ((x + 2) / (x + 3)) - 2 := sub_le_sub_right hh' 2
    _ = _ := by ring

private lemma vertex_lower_of_dense {V : Type u} {G : SimpleGraph V} {s : Finset V}
    (hG : On G s) {d : ℕ} (hd : (d : ℝ) * s.card < edgeCount G) :
    (d : ℝ) + 1 ≤ (s.card : ℝ) := by
  have h := twice_edgeCount_restrict_le G s
  rw [restrict_eq_self hG] at h
  have h' : (2 : ℝ) * edgeCount G ≤ (s.card : ℝ)^2 := by exact_mod_cast h
  have hlt : (d : ℝ) * s.card < (s.card : ℝ) * s.card := by
    nlinarith only [h', hd, Nat.cast_nonneg (α := ℝ) (edgeCount G)]
  have hdn : (d : ℝ) < (s.card : ℝ) := lt_of_mul_lt_mul_right hlt (Nat.cast_nonneg _)
  exact_mod_cast (show d + 1 ≤ s.card by exact Nat.succ_le_iff.mpr (by exact_mod_cast hdn))

open scoped Classical in
private lemma support_on {V : Type u} [Fintype V] (G : SimpleGraph V) :
    On G G.support.toFinset := by
  intro x y h
  exact ⟨Set.mem_toFinset.mpr h.mem_support_left, Set.mem_toFinset.mpr h.mem_support_right⟩

open scoped Classical in
private lemma support_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.support.toFinset.card = G.support.ncard := by
  rw [← Set.ncard_coe_finset, Set.coe_toFinset]

private lemma division_support_estimate (n L f t : ℕ) (hf : 0 < f) (ht : t = L * f) :
    ((n + L * (n / t) : ℕ) : ℝ) ≤ (1 + 1 / (f : ℝ)) * (n : ℝ) := by
  have h := Nat.div_mul_le_self n t
  have h' : (t : ℝ) * ((n / t : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [mul_comm]
    exact_mod_cast h
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hmain : (L : ℝ) * ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / f := by
    apply (le_div_iff₀ hf').mpr
    calc
      _ = (t : ℝ) * ((n / t : ℕ) : ℝ) := by
        rw [show (t : ℝ) = (L : ℝ) * f by exact_mod_cast ht]
        ring
      _ ≤ _ := h'
  push_cast
  calc
    (n : ℝ) + L * (↑(n / t : ℕ) : ℝ) ≤ (n : ℝ) + (n : ℝ) / f := by gcongr
    _ = _ := by ring

private theorem pack_at_level {J : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hcompact : ∀ j ≥ J, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      On G s → (2 : ℝ)^j + 1 ≤ (s.card : ℝ) →
      (s.card : ℝ) ≤ 3 * (2 : ℝ)^j * ((j : ℝ) + 1)^4 →
      (2 : ℝ)^j * (s.card : ℝ) / 2 ≤ (edgeCount G : ℝ) →
      ∃ (s' : Finset V) (R : SimpleGraph V), s' ⊆ s ∧ On R s' ∧
        (edgeCount R : ℝ) ≤ (2 : ℝ)^j * (s'.card : ℝ) ∧
        ∀ k : ℝ, Packed R k → Packed G (k + K * ((s.card : ℝ) - s'.card)))
    {C : ℝ} (hCK : K ≤ C) (hCJ : 2 * (2 : ℝ)^J ≤ C) (j : ℕ)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V) (hG : On G s)
    (he : (edgeCount G : ℝ) ≤ 2 * (2 : ℝ)^j * s.card) :
    Packed G (coefficient C j * s.card) := by
  classical
  have hC : 0 ≤ C := hK.trans hCK
  have base (i : ℕ) (hi : i ≤ J) (F : SimpleGraph V) (S : Finset V)
      (heF : (edgeCount F : ℝ) ≤ 2 * (2 : ℝ)^i * S.card) :
      Packed F (coefficient C i * S.card) := by
    apply (Packed.singletons F).mono (heF.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      2 * (2 : ℝ)^i ≤ 2 * (2 : ℝ)^J :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by norm_num)
      _ ≤ C := hCJ
      _ ≤ _ := coefficient_lower hC i
  induction j generalizing G s with
  | zero => exact base 0 (Nat.zero_le _) G s he
  | succ j ih =>
    by_cases hj : j + 1 ≤ J
    · exact base (j + 1) hj G s he
    let d : ℕ := 2^(j + 1)
    let f : ℕ := (j + 2)^2
    let L := d * f
    let t := L * f
    have hd : (d : ℝ) = (2 : ℝ)^(j + 1) := by simp [d]
    have hf : (f : ℝ) = ((j : ℝ) + 2)^2 := by simp [f]
    have hd2 : 2 ≤ d := by
      dsimp [d]
      rw [pow_succ]
      have : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      omega
    have hf2 : 2 ≤ f := by simp [f, pow_two]; nlinarith
    have hL : 3 ≤ L := by dsimp [L]; nlinarith only [hd2, hf2, Nat.mul_le_mul hd2 hf2]
    have hLt : L ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hLc : (L : ℝ) = (d : ℝ) * (f : ℝ) := by simp [L]
    have htc : (t : ℝ) = (2 : ℝ)^(j + 1) * (((j + 1 : ℕ) : ℝ) + 1)^4 := by
      simp only [t, Nat.cast_mul, hLc, hd, hf, Nat.cast_add, Nat.cast_one]
      ring
    have hj₀ : J ≤ j + 1 := by omega
    obtain ⟨H, hHG, hpacked, hsplit⟩ := exists_low_or_short G s hG (L := L)
      (by omega) ((d : ℝ) * s.card)
    have hHs : On H s := hG.mono_graph hHG
    have hfpos : 0 < f := by omega
    have hc0 : 0 ≤ coefficient C j := hC.trans (coefficient_lower hC j)
    have hcycleCost : Packed (G \ H) (2 * (s.card : ℝ) / f) := by
      apply hpacked.mono
      have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hfpos
      apply (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < L by omega))).mpr
      calc
        (edgeCount G : ℝ) - edgeCount H ≤ (edgeCount G : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
        _ ≤ 2 * (2 : ℝ)^(j + 1) * s.card := he
        _ = _ := by rw [hLc, hd]; field_simp
    have hHbudget : Packed H ((1 + 1 / (f : ℝ)) * coefficient C j * (s.card : ℝ)) := by
      have hpass {Q : SimpleGraph V} {W : Finset V} (hQ : On Q W)
          (heQ : (edgeCount Q : ℝ) ≤ (d : ℝ) * W.card) :
          Packed Q (coefficient C j * (W.card : ℝ)) := by
        apply ih Q W hQ
        simpa only [hd, pow_succ, mul_comm ((2 : ℝ)^j) (2 : ℝ)] using heQ
      rcases hsplit with hlo | hshort
      · apply (hpass hHs hlo).mono
        have hh : 1 ≤ 1 + 1 / (f : ℝ) := le_add_of_nonneg_right (by positivity)
        have := mul_le_mul_of_nonneg_right hh (mul_nonneg hc0 (Nat.cast_nonneg (α := ℝ) s.card))
        simpa only [mul_assoc, one_mul] using this
      obtain ⟨D, hD, hdis, hsize, hsum⟩ := DFS.exists_edge_partition_on H s hL
        (hL.trans hLt |> lt_of_lt_of_le (by decide : 0 < (3 : ℕ))) hshort
      rw [restrict_eq_self hHs] at hD
      have hpart (Q : SimpleGraph V) (hQ : Q ∈ D) :
          Packed Q (coefficient C j * (Q.support.ncard : ℝ)) := by
        let W := Q.support.toFinset
        have hW : W.card = Q.support.ncard := support_card Q
        have hQW : On Q W := support_on Q
        rw [← hW]
        by_cases hl : (edgeCount Q : ℝ) ≤ (d : ℝ) * W.card
        · exact hpass hQW hl
        have hhi : (W.card : ℝ) ≤ 3 * (2 : ℝ)^(j + 1) * (((j + 1 : ℕ) : ℝ) + 1)^4 := by
          have h := (hsize Q hQ).2
          rw [← hW] at h
          have ht3 : W.card ≤ 3 * t := by omega
          calc
            (W.card : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast ht3
            _ = _ := by rw [htc]; ring
        have hlow := vertex_lower_of_dense hQW (lt_of_not_ge hl)
        rw [hd] at hlow
        have heQ : (2 : ℝ)^(j + 1) * (W.card : ℝ) / 2 ≤ edgeCount Q := by
          rw [← hd]
          have hh := lt_of_not_ge hl
          have hh0 : 0 ≤ (d : ℝ) * (W.card : ℝ) := by positivity
          linarith only [hh, hh0]
        obtain ⟨W', R, hsub, hR, heR, hlift⟩ :=
          hcompact (j + 1) hj₀ Q W hQW hlow hhi heQ
        have hRpack : Packed R (coefficient C j * (W'.card : ℝ)) := by
          apply hpass hR
          simpa only [hd] using heR
        have hW' : (W'.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hsub
        have hmul := mul_le_mul_of_nonneg_right (hCK.trans (coefficient_lower hC j))
          (sub_nonneg.mpr hW')
        exact (hlift _ hRpack).mono (by linarith only [hmul])
      have h := Packed.of_parts hdis hpart
      rw [hD, ← Finset.mul_sum] at h
      apply h.mono
      have hsupport : (∑ Q ∈ D, (Q.support.ncard : ℝ)) ≤ (1 + 1 / (f : ℝ)) * (s.card : ℝ) := by
        calc
          _ ≤ ((s.card + L * (s.card / t) : ℕ) : ℝ) := by exact_mod_cast hsum
          _ ≤ _ := division_support_estimate s.card L f t hfpos rfl
      exact (mul_le_mul_of_nonneg_left hsupport hc0).trans_eq (by ring)
    apply (Packed.sdiff_sup hHG hcycleCost hHbudget).mono
    rw [hf]
    calc
      _ = ((1 + 1 / ((j : ℝ) + 2)^2) * coefficient C j + 2 / ((j : ℝ) + 2)^2) * (s.card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_step hC j) (Nat.cast_nonneg _)

/-- A uniform bound on the number of pieces. The finite support can include isolated vertices. -/
theorem exists_linear_bound_of (h : CompactPrinciple.{u}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      On G s → Packed G (C * (s.card : ℝ)) := by
  obtain ⟨J, K, hK, hcompact⟩ := h
  let C := max K (2 * (2 : ℝ)^J)
  have hCK : K ≤ C := le_max_left _ _
  have hCJ : 2 * (2 : ℝ)^J ≤ C := le_max_right _ _
  have hC : 0 ≤ C := hK.trans hCK
  refine ⟨2*C+2, by positivity, ?_⟩
  intro V _ G s hG
  let j := Nat.log 2 s.card
  have htwo := twice_edgeCount_restrict_le G s
  rw [restrict_eq_self hG] at htwo
  have hquad : (2 : ℝ) * edgeCount G ≤ (s.card : ℝ)^2 := by exact_mod_cast htwo
  have hq : (s.card : ℝ) ≤ 2 * (2 : ℝ)^j := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s.card).le
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh
  have he : (edgeCount G : ℝ) ≤ 2 * (2 : ℝ)^j * s.card := by
    have hh := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) s.card)
    nlinarith only [hquad, hh, Nat.cast_nonneg (α := ℝ) (edgeCount G)]
  exact (pack_at_level hK hcompact hCK hCJ j G s hG he).mono
    (mul_le_mul_of_nonneg_right (coefficient_upper hC j) (Nat.cast_nonneg _))

/-- The Erdős–Gallai linear packing bound in ambient edge-set form. -/
theorem exists_linear_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      On G s → Packed G (C * (s.card : ℝ)) :=
  exists_linear_bound_of (compactPrinciple_of crossingPrinciple (highMinBound_of crossingPrinciple smallPowerBound))

end Erdos184
