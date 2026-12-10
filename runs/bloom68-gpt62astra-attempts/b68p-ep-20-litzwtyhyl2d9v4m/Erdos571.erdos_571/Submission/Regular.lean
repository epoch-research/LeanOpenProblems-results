import Submission.RegularSpec
import Submission.RegularHelper

/-! Reduction to almost-regular hosts. Among the subsets violating the desired
edge bound, take an inclusion-minimal one. Its high-degree vertices account for
few edges, since adjoining them to each part of an equipartition gives strictly
smaller subsets. Removing them and peeling low degrees gives the forcing host. -/

namespace E571
open Finset SimpleGraph Filter Asymptotics

namespace Regular

/-- The gain `k ^ z` from partitioning beats the constant loss from taking unions. -/
private theorem exists_scale {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    ∃ k : ℕ, 3 < k ∧ 4 * (k : ℝ) * (3 / k) ^ (1 + z) ≤ 1 := by
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ z) atTop atTop :=
    (tendsto_rpow_atTop hz).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hpow⟩ := ((eventually_gt_atTop (3 : ℕ)).and
    (hlim.eventually_ge_atTop 36)).exists
  refine ⟨k, hk, ?_⟩
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast lt_trans (by decide : 0 < 3) hk
  rw [Real.div_rpow (by norm_num) hk₀.le, Real.rpow_add hk₀, Real.rpow_one]
  rw [mul_div_assoc', div_le_one (mul_pos hk₀ (Real.rpow_pos_of_pos hk₀ _))]
  have h₃ : (3 : ℝ) ^ (1 + z) ≤ 9 := calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  change 36 ≤ (k : ℝ) ^ z at hpow
  have hbound : 4 * (3 : ℝ) ^ (1 + z) ≤ (k : ℝ) ^ z := by linarith
  linarith only [mul_le_mul_of_nonneg_left hbound hk₀.le]

/-- A minimal violation yields an almost-regular induced subgraph. Rounding up
its real degree floor is harmless, since all graph degrees are integers. -/
private theorem core_of_violation {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z C : ℝ} (hz : 0 < z) (hC : 0 < C) {k : ℕ} (hk : 3 < k)
    (hscale : 4 * (k : ℝ) * (3 / k) ^ (1 + z) ≤ 1) {s : Finset V}
    (ih : ∀ u ⊂ s, mass G u u ≤ 8 * C * (u.card : ℝ) ^ (1 + z))
    (hviol : 8 * C * (s.card : ℝ) ^ (1 + z) < mass G s s) :
    ∃ (t : Finset V) (d : ℕ), t.Nonempty ∧ C * (t.card : ℝ) ^ z ≤ d ∧
      ∀ v : t, d ≤ (G.induce (t : Set V)).degree v ∧ (G.induce (t : Set V)).degree v ≤ 8 * k * d := by
  have hpos : 0 < mass G s s := lt_of_le_of_lt (by positivity) hviol
  have hs : s.Nonempty := by
    by_contra! he
    simp [he, mass] at hpos
  have hm : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  obtain ⟨t, ht, htne, hdeg⟩ := degree_core G s k hs hpos fun X hX hc =>
    (small_set_mass G (by positivity) (by linarith) hk hscale ih hX hc).trans hviol.le
  let r := (mass G s s / s.card) / 8
  refine ⟨t, ⌈r⌉₊, htne, ?_, ?_⟩
  · have hc : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card ht
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc hz.le) hC.le).trans
    apply le_trans _ (Nat.le_ceil r)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    apply (le_div_iff₀ hm).mpr
    rw [Real.rpow_add hm, Real.rpow_one] at hviol
    linarith only [hviol]
  · intro v
    obtain ⟨hlo, hhi⟩ := hdeg v v.2
    rw [degOn_induce G t v] at hlo hhi
    refine ⟨Nat.ceil_le.mpr hlo, ?_⟩
    have hi : ((G.induce (t : Set V)).degree v : ℝ) ≤ (8 * (k : ℝ)) * (⌈r⌉₊ : ℝ) := calc
      _ ≤ k * (mass G s s / s.card) := hhi
      _ = (8 * (k : ℝ)) * r := by dsimp only [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by positivity)
    exact_mod_cast hi

end Regular

/-- Almost-regular forcing at positive exponent implies the unrestricted upper bound. -/
theorem upper_of_regular {W : Type} (H : SimpleGraph W) {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (h : RegularForcing H z) : Upper H z := by
  obtain ⟨k, hk, hscale⟩ := Regular.exists_scale hz hz'
  obtain ⟨C, hC, hforce⟩ := h (8 * k) (by omega)
  apply isBigO_iff.mpr
  refine ⟨8 * C, Eventually.of_forall ?_⟩
  intro n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  have bound (s : Finset (Fin n)) : Regular.mass G s s ≤ 8 * C * (s.card : ℝ) ^ (1 + z) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_contra! hviol
      obtain ⟨t, d, ht, hd, hdeg⟩ := Regular.core_of_violation G hz hC hk hscale ih hviol
      have hn : 0 < Fintype.card t := by simpa only [Fintype.card_coe] using card_pos.mpr ht
      have hd' : C * (Fintype.card t : ℝ) ^ z ≤ d := by simpa only [Fintype.card_coe] using hd
      exact hfree ((hforce t (G.induce (t : Set (Fin n))) d hn hd' hdeg).trans ⟨Copy.induce G t⟩)
  have hh := bound univ
  rw [Regular.mass_univ, card_univ] at hh
  linarith only [hh, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]

end E571
