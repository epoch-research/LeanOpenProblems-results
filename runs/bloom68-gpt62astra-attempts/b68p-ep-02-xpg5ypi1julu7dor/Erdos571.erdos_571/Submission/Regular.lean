import Submission.RegularCapture

/-! # Almost-regularization

We use the high-degree-set/partition argument of Erdős–Simonovits and Jiang–Seiver
(cf. Jiang–Qiu, arXiv:1908.02385, and the proof in Conlon–Janzer–Lee, arXiv:1903.10631).
Here we first maximize the directed edge count divided by the vertex count to the power `1+x`.
This rules out concentration on a high-degree set in one step: every union of that set and
one partition class is subject to the same normalized edge bound.
-/

namespace E571
open Finset SimpleGraph

namespace Regular

/-- A maximizer of the normalized edge count and its common upper bound on all vertex sets. -/
private lemma density_max {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x C : ℝ) (hx : 0 < x) (hC : 0 < C)
    (he : C * (Fintype.card V : ℝ) ^ (1 + x) < G.edgeFinset.card) :
    ∃ s : Finset V, s.Nonempty ∧ ∃ w : ℝ, C < w ∧
      mass G s s = w * (s.card : ℝ) ^ (1 + x) ∧
      ∀ t : Finset V, mass G t t ≤ w * (t.card : ℝ) ^ (1 + x) := by
  classical
  have hp : 1 + x ≠ 0 := by linarith
  have hu : C * ((univ : Finset V).card : ℝ) ^ (1 + x) < mass G univ univ := by
    rw [card_univ, mass_univ]
    linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  have hun : (univ : Finset V).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hz
    simp [hz, Real.zero_rpow hp] at hu
  let f (t : Finset V) := mass G t t / (t.card : ℝ) ^ (1 + x)
  obtain ⟨s, _, hs⟩ := exists_max_image (univ : Finset (Finset V)) f univ_nonempty
  have posDen {t : Finset V} (ht : t.Nonempty) : 0 < (t.card : ℝ) ^ (1 + x) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht.card_pos) _
  have hw : C < f s := ((lt_div_iff₀ (posDen hun)).mpr hu).trans_le (hs univ (mem_univ _))
  have hsne : s.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [f] at hw
    linarith
  refine ⟨s, hsne, f s, hw, (div_mul_cancel₀ _ (posDen hsne).ne').symm, ?_⟩
  intro t
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp [Real.zero_rpow hp]
  exact (div_le_iff₀ (posDen ht)).mp (hs t (mem_univ _))

/-- Shrinking the vertex count by `b` shrinks the normalized mass bound by `b^(1+x)`.
We use `q=4*b` parts and need this factor to be at least `4*q`. -/
private lemma small_power {x b n u : ℝ} (hx : 0 < x) (hb : 0 < b) (hbpow : 16 ≤ b ^ x)
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hsize : u ≤ 4 * (n / (4 * b))) :
    u ^ (1 + x) ≤ n ^ (1 + x) / (4 * (4 * b)) := by
  have hub : u ≤ n / b := hsize.trans_eq (by field_simp)
  have hscale : 4 * (4 * b) ≤ b ^ (1 + x) := by
    rw [Real.rpow_add hb, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hbpow hb.le]
  calc
    _ ≤ (n / b) ^ (1 + x) := Real.rpow_le_rpow hu hub (by linarith)
    _ = _ / b ^ (1 + x) := Real.div_rpow hn hb.le _
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hn _) (by positivity) hscale

end Regular
open Regular

open scoped Classical in
-- The extraction only uses `0 < x`; the stated range is the one needed for extremal estimates.
set_option linter.unusedVariables false in
theorem regularize (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ K : ℕ, 0 < K ∧ ∀ (D : ℕ) (U : ℝ), 0 < U → ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      C * (Fintype.card V : ℝ) ^ (1 + x) < G.edgeFinset.card →
        ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), ∃ d : ℕ,
          0 < m ∧ D ≤ d ∧ U * (m : ℝ) ^ x ≤ d ∧
          (∀ v, d ≤ H.degree v ∧ H.degree v ≤ K * d) ∧ H ⊑ G := by
  classical
  let b := ⌈(16 : ℝ) ^ x⁻¹⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbpow : 16 ≤ (b : ℝ) ^ x := calc
    16 = ((16 : ℝ) ^ x⁻¹) ^ x := (Real.rpow_inv_rpow (by norm_num) hx.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hx.le
  let q := 4*b
  have hq : 0 < q := Nat.mul_pos (by decide) hb
  have hqR : (q : ℝ) = 4*(b : ℝ) := by simp [q]
  refine ⟨8*q, Nat.mul_pos (by decide) hq, ?_⟩
  intro D U hU
  let C := 8 * ((q : ℝ) + D + U + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ G _ he
  obtain ⟨s, hs, w, hw, hm, hmax⟩ := density_max G x C hx hC he
  have hwpos := hC.trans hw
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hpow : 1 ≤ (s.card : ℝ) ^ x := Real.one_le_rpow (by exact_mod_cast one_le_card.mpr hs) hx.le
  let a := w * (s.card : ℝ) ^ x
  have ha : 0 < a := mul_pos hwpos (Real.rpow_pos_of_pos hn _)
  have hwa : w ≤ a := le_mul_of_one_le_right hwpos.le hpow
  have havg : mass G s s = s.card * a := by
    rw [hm, Real.rpow_add hn, Real.rpow_one]
    dsimp only [a]
    ring
  have han : a ≤ s.card := by
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [← havg]
    exact mass_le_mul G s s
  have hqC : (q : ℝ) ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) q]
  have hqn : q ≤ s.card := by exact_mod_cast hqC.trans ((hw.le.trans hwa).trans han)
  have hsmall (u : Finset V) (hu : (u.card : ℝ) ≤ 4 * ((s.card : ℝ) / q)) :
      mass G u u ≤ mass G s s / (4 * q) := by
    rw [hqR] at hu ⊢
    have h := small_power hx hbR hbpow hn.le (Nat.cast_nonneg u.card) hu
    calc
      _ ≤ w * (u.card : ℝ) ^ (1 + x) := hmax u
      _ ≤ _ := (mul_le_mul_of_nonneg_left h hwpos.le).trans_eq (by rw [hm, mul_div_assoc])
  obtain ⟨t, hts, ht, hdeg⟩ := extract_core G s q hq hqn a ha havg hsmall
  obtain ⟨H, hcopy, hlabel⟩ := relabel G t
  let d := ⌈a / 8⌉₊
  have hd : a / 8 ≤ (d : ℝ) := Nat.le_ceil _
  have hD : (D : ℝ) ≤ (d : ℝ) := by
    dsimp only [C] at hw
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hU' : 8*U ≤ w := by
    dsimp only [C] at hw
    linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) q]
  have hUt : U * (t.card : ℝ) ^ x ≤ d := calc
    _ ≤ U * (s.card : ℝ) ^ x := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hts) hx.le) hU.le
    _ ≤ a / 8 := by
      dsimp only [a]
      linarith [mul_le_mul_of_nonneg_right hU' (Real.rpow_nonneg (Nat.cast_nonneg s.card) x)]
    _ ≤ _ := hd
  refine ⟨t.card, H, d, ht.card_pos, by exact_mod_cast hD, hUt, ?_, hcopy⟩
  intro v
  rw [hlabel v]
  have hv := hdeg _ (t.equivFin.symm v).property
  refine ⟨Nat.ceil_le.mpr hv.1, ?_⟩
  have hda : a ≤ 8 * (d : ℝ) := by linarith
  have hupper : (degIn G t (t.equivFin.symm v) : ℝ) ≤ 8 * (q : ℝ) * d := by
    linarith [hv.2, mul_le_mul_of_nonneg_left hda (Nat.cast_nonneg q)]
  exact_mod_cast hupper

end E571
