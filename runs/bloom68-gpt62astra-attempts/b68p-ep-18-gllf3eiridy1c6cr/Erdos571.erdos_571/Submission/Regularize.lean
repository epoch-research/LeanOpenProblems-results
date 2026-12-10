import Submission.RegularizeCore

/-! Reduction of a global extremal upper bound to almost-regular graphs. -/

namespace E571
open SimpleGraph Finset
open scoped Classical

namespace RegularizeTools

/-- Bound every induced edge count by passing to a subset of maximum normalized
density, then applying the almost-regular bound just to its nonempty core. -/
theorem bound_mass {V : Type} (G : SimpleGraph V) {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {q : ℕ} (hq : 0 < q) (hqs : 4 * (3:ℝ)^(1+s) ≤ (q:ℝ)^s)
    (hsub : ∀ (U : Finset V) (d : ℕ), U.Nonempty →
      (∀ x ∈ U, d ≤ degOn G U x ∧ degOn G U x ≤ (8*q)*d) →
      (d:ℝ) ≤ c * (U.card:ℝ)^s) (T : Finset V) :
    (mass G T T : ℝ) ≤ (8*c) * (T.card:ℝ)^(1+s) := by
  let f (S : Finset V) : ℝ := mass G S S / (S.card:ℝ)^(1+s)
  have eqn (S : Finset V) : (mass G S S : ℝ) = f S * (S.card:ℝ)^(1+s) := by
    rcases S.eq_empty_or_nonempty with rfl | hSn
    · simp [f, mass]
    · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hSn.card_pos) _).ne').symm
  obtain ⟨S, hST, hmax⟩ := exists_max_image T.powerset f ⟨T, mem_powerset_self T⟩
  have hbound : f S ≤ 8*c := by
    by_cases he : mass G S S = 0
    · simpa [f, he] using mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hc
    have ha : 0 ≤ f S := div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hmaxS (U : Finset V) (hU : U ⊆ S) : (mass G U U : ℝ) ≤ f S * (U.card:ℝ)^(1+s) :=
      (eqn U).le.trans <| mul_le_mul_of_nonneg_right
        (hmax U (mem_powerset.mpr (hU.trans (mem_powerset.mp hST))))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨U, d, hUS, hUn, hlo, hdeg⟩ := regular_core G (by linarith : 0 ≤ 1+s) ha hq hqs
      S (Nat.pos_of_ne_zero he) (eqn S) hmaxS
    have hd : (d:ℝ) ≤ c * (S.card:ℝ)^s := (hsub U d hUn hdeg).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card hUS)) hs.le) hc
    have hpow : 0 < (S.card:ℝ)^s := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (hUn.mono hUS).card_pos) _
    apply le_of_mul_le_mul_right _ hpow
    linarith only [hd, hlo]
  exact (eqn T).le.trans <| mul_le_mul_of_nonneg_right
    ((hmax T (mem_powerset_self T)).trans hbound) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end RegularizeTools

open RegularizeTools

/-- A minimum-degree upper bound in `K`-almost-regular `H`-free graphs for
every fixed `K` implies the global extremal-number upper bound. -/
theorem regularize {W : Type} (H : SimpleGraph W) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ K : ℕ, 0 < K → ∃ c : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) (d : ℕ), H.Free G →
      (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → (d:ℝ) ≤ c * (Fintype.card V : ℝ)^s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ c * (n:ℝ)^(1+s) := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((36:ℝ)^s⁻¹)
  have hqpos : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 36) _).trans hq)
  have hqpow : (36:ℝ) ≤ (q:ℝ)^s :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg _) hs).mp hq.le
  have hthree : (3:ℝ)^(1+s) ≤ 9 := calc
    _ ≤ (3:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  have hqs : 4 * (3:ℝ)^(1+s) ≤ (q:ℝ)^s := by linarith
  obtain ⟨c, hc⟩ := h (8*q) (by positivity)
  let C := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨8*C, by positivity, ?_⟩
  intro n
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  have hsub (U : Finset (Fin n)) (d : ℕ) (hUn : U.Nonempty)
      (hd : ∀ x ∈ U, d ≤ degOn G U x ∧ degOn G U x ≤ (8*q)*d) :
      (d:ℝ) ≤ C * (U.card:ℝ)^s := by
    let J := G.induce (U : Set (Fin n))
    have : Nonempty (↥U) := hUn.to_subtype
    have hf : H.Free J := fun hcopy => hfree (hcopy.trans ⟨Copy.induce G _⟩)
    have hmain := hc (V := ↥U) J d hf fun x => by
      have heq : J.degree x = degOn G U x := by convert! degree_on_induce G U x
      have hb := hd x x.property
      rw [← heq] at hb
      convert! hb
    have hd' : (d:ℝ) ≤ c * (U.card:ℝ)^s := by simpa only [Fintype.card_coe] using hmain
    exact hd'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hmass := bound_mass G hs hC.le hqpos hqs hsub univ
  rw [mass_univ, card_univ, Nat.cast_mul, Nat.cast_ofNat] at hmass
  linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]

end E571
