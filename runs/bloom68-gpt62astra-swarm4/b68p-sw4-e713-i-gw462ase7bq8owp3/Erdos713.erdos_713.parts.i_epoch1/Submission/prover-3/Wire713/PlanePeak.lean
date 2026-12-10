import Submission.Wire713.Common
import Mathlib

/-!
# Peaks of the affine polarity construction

If the `s`-folds of the binary affine polarity graphs are `H`-free, then at
`n = s * 4^j` their edges give asymptotic coefficient at least `√s / 2` on
scale `n^(3/2)`. A fixed strictly smaller coefficient on arbitrarily large
midpoints `n = 2 * s * 4^j` rules out *every* pure-power equivalent
for the extremal number of `H`. The midpoint bound is a hypothesis; no global
extremal upper bound is required.
-/

namespace Wire713

open SimpleGraph Filter Asymptotics
open scoped Classical Topology

section Host

variable (K : Type*) [Field K] [Fintype K] (s : ℕ)

/-- Every slope other than the abscissa of the given pole gives a distinct
neighboring pole, with all `s` sheets usable. -/
theorem affineBlow_degree_lower (p : (K × K) × Fin s) :
    (Fintype.card K - 1) * s ≤ (affineBlow K s).degree p := by
  let f : K × Fin s → (K × K) × Fin s := fun x ↦ ((x.1, p.1.1 * x.1 - p.1.2), x.2)
  let t := (Finset.univ.erase p.1.1) ×ˢ (Finset.univ : Finset (Fin s))
  have h : t.card ≤ ((affineBlow K s).neighborFinset p).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have hn := (Finset.mem_erase.mp (Finset.mem_product.mp hx).1).1
      apply ((affineBlow K s).mem_neighborFinset p _).mpr
      exact ⟨fun he ↦ hn (congrArg Prod.fst he).symm, by change _ + (_ - _) = _; abel⟩
    · intro x _ y _ hxy
      exact Prod.ext (congrArg (fun z : (K × K) × Fin s ↦ z.1.1) hxy)
        (congrArg (fun z : (K × K) × Fin s ↦ z.2) hxy)
  simpa only [t, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] using h

omit [Field K] in
/-- The number of vertices in the `s`-fold. -/
theorem affineBlow_card_vertices : Fintype.card ((K × K) × Fin s) = s * Fintype.card K ^ 2 := by
  simp [pow_two, mul_comm]

/-- Twice the edge count is at least `n * s * (q - 1)`, where `q = |K|` and
`n = s * q²`. The natural-number statement avoids rounding a quotient. -/
theorem affineBlow_twice_edges_lower :
    (s * Fintype.card K ^ 2) * s * (Fintype.card K - 1) ≤
      2 * (affineBlow K s).edgeFinset.card := by
  calc
    _ = ∑ _p : (K × K) × Fin s, (Fintype.card K - 1) * s := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        affineBlow_card_vertices]
      ac_rfl
    _ ≤ ∑ p, (affineBlow K s).degree p := Finset.sum_le_sum fun p _ ↦ affineBlow_degree_lower K s p
    _ = _ := (affineBlow K s).sum_degrees_eq_twice_card_edges

end Host

variable {V : Type*} (H : SimpleGraph V) {s : ℕ}

/-- The extremal lower bound from one `H`-free finite-field host. -/
theorem affineBlow_extremal_lower (K : Type*) [Field K] [Fintype K]
    (hfree : H.Free (affineBlow K s)) :
    (s * Fintype.card K ^ 2) * s * (Fintype.card K - 1) ≤
      2 * extremalNumber (s * Fintype.card K ^ 2) H := by
  apply (affineBlow_twice_edges_lower K s).trans
  apply Nat.mul_le_mul_left
  simpa only [affineBlow_card_vertices] using card_edgeFinset_le_extremalNumber hfree

private theorem four_pow (j : ℕ) : (4 : ℕ) ^ j = (2 ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm j, pow_mul]
  rfl

/-- At the characteristic-two peak sizes, take `K = GaloisField 2 j`. -/
theorem peak_extremal_lower {j : ℕ} (hj : 0 < j)
    (hfree : H.Free (affineBlow (GaloisField 2 j) s)) :
    (s * 4 ^ j) * s * (2 ^ j - 1) ≤ 2 * extremalNumber (s * 4 ^ j) H := by
  let := Fintype.ofFinite (GaloisField 2 j)
  have hcard : Fintype.card (GaloisField 2 j) = 2 ^ j :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 j hj.ne')
  simpa only [hcard, ← four_pow] using affineBlow_extremal_lower H (GaloisField 2 j) hfree

/-- Conversion between the `n^(3/2)` and `n * √n` normalizations. -/
theorem rpow_three_halves_eq_mul_sqrt (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_one_add' hx (by norm_num),
    Real.sqrt_eq_rpow]

/-- Explicit normalized lower bound; the relative loss is just `2⁻ʲ`. -/
theorem peak_normalized_lower (hs : 0 < s) {j : ℕ} (hj : 0 < j)
    (hfree : H.Free (affineBlow (GaloisField 2 j) s)) :
    Real.sqrt s / 2 * (1 - 1 / (2 : ℝ) ^ j) ≤
      (extremalNumber (s * 4 ^ j) H : ℝ) / (↑(s * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  let n := s * 4 ^ j
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  have hroot : Real.sqrt (n : ℝ) = Real.sqrt s * (2 : ℝ) ^ j := by
    dsimp only [n]
    rw [four_pow, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _) _,
      Real.sqrt_sq (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
  have hq₁ : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow j 2 (by decide)
  have he : ((n * s * (2 ^ j - 1) : ℕ) : ℝ) ≤ ((2 * extremalNumber n H : ℕ) : ℝ) :=
    Nat.cast_le.mpr (peak_extremal_lower H hj hfree)
  simp only [Nat.cast_mul, Nat.cast_sub hq₁, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  rw [rpow_three_halves_eq_mul_sqrt _ hn.le, hroot]
  calc
    _ = (n : ℝ) / 2 * Real.sqrt s ^ 2 * ((1 - 1 / (2 : ℝ) ^ j) * (2 : ℝ) ^ j) := by ring
    _ = (n : ℝ) * s * ((2 : ℝ) ^ j - 1) / 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg s), sub_mul, one_mul, one_div_mul_cancel hq.ne']
      ring
    _ ≤ _ := by linarith

/-- The normalized extremal number along all sufficiently large peaks exceeds
any prescribed coefficient strictly below `√s / 2`. This formulation of a
liminf lower bound does not require boundedness of the normalized sequence. -/
theorem eventually_peak_lower (hs : 0 < s)
    (hfree : ∀ j : ℕ, 0 < j → H.Free (affineBlow (GaloisField 2 j) s))
    {a : ℝ} (ha : a < Real.sqrt s / 2) :
    ∀ᶠ j : ℕ in atTop, a <
      (extremalNumber (s * 4 ^ j) H : ℝ) / (↑(s * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have ht : Tendsto (fun j : ℕ ↦ 1 / (2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl : Tendsto (fun j : ℕ ↦ Real.sqrt s / 2 * (1 - 1 / (2 : ℝ) ^ j)) atTop
      (𝓝 (Real.sqrt s / 2)) := by
    simpa using (ht.const_sub 1).const_mul (Real.sqrt s / 2)
  filter_upwards [hl.eventually_const_lt ha, eventually_gt_atTop (0 : ℕ)] with j ha' hj
  exact ha'.trans_le (peak_normalized_lower H hs hj (hfree j hj))

/-! ### Subsequence obstruction for an exact power law -/

/-- If the normalized values of `f` frequently approach a positive lower
benchmark, and are frequently bounded above, the exponent of an exact power
law is forced. The two frequency hypotheses need not hold on the same sizes. -/
theorem rpow_parameters_of_normalized_bounds {f : ℕ → ℝ} {α β c A B : ℝ}
    (hA : 0 < A)
    (hlo : ∀ a < A, ∃ᶠ n : ℕ in atTop, a ≤ f n / (n : ℝ) ^ β)
    (hhi : ∃ᶠ n : ℕ in atTop, f n / (n : ℝ) ^ β ≤ B)
    (heq : f ~[atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ α)) :
    α = β ∧ A ≤ c ∧ c ≤ B := by
  let F (n : ℕ) := f n / (n : ℝ) ^ β
  have hnrm : F ~[atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ (α - β)) := by
    apply (heq.div (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ β))).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change c * (n : ℝ) ^ α / (n : ℝ) ^ β = c * (n : ℝ) ^ (α - β)
    rw [Real.rpow_sub (Nat.cast_pos.mpr hn), mul_div_assoc]
  obtain ⟨a, ha, haA⟩ := exists_between hA
  have hpos : ∃ᶠ n in atTop, a ≤ F n := hlo a haA
  have hc : 0 < c := by
    by_contra! hc'
    have hle : ∀ᶠ n in atTop, F n ≤ 0 := hnrm.eventually_nonpos <| .of_forall fun n ↦
      mul_nonpos_of_nonpos_of_nonneg hc' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨_, hl, hu⟩ := (hpos.and_eventually hle).exists
    exact ha.not_ge (hl.trans hu)
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · -- `α < β` makes the normalized peak tend to zero.
    have hz : Tendsto F atTop (𝓝 0) := hnrm.tendsto_nhds_iff.mpr <| by
      simpa [neg_sub, Function.comp_def] using
        (((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop).const_mul c)
    exact (ha.not_ge (ge_of_tendsto_of_frequently hz hpos)).elim
  · have hlim : Tendsto F atTop (𝓝 c) := hnrm.tendsto_nhds_iff.mpr (by simp)
    exact ⟨rfl, le_of_forall_lt_imp_le_of_dense fun a ha ↦
      ge_of_tendsto_of_frequently hlim (hlo a ha), le_of_tendsto_of_frequently hlim hhi⟩
  · -- `β < α` makes even the normalized midpoints tend to infinity.
    have ht : Tendsto F atTop atTop := hnrm.tendsto_atTop_iff.mpr <| Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨_, hu, hl⟩ := (hhi.and_eventually (ht.eventually_gt_atTop B)).exists
    exact (hl.not_ge hu).elim

private theorem tendsto_peak_sizes {s : ℕ} (hs : 0 < s) :
    Tendsto (fun j : ℕ ↦ s * 4 ^ j) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left (4 ^ j) hs)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))

/-- For a forbidden graph absent from the binary hosts, a finite upper
coefficient `b` on arbitrarily large midpoints forces `α = 3/2` and traps the
leading coefficient in `[√s/2, b]`. No global `O(n^(3/2))` is used. -/
theorem power_parameters_of_midpoint_upper (hs : 0 < s)
    (hfree : ∀ j : ℕ, 0 < j → H.Free (affineBlow (GaloisField 2 j) s))
    {b : ℝ} (hmid : ∃ᶠ j : ℕ in atTop, (extremalNumber (2 * s * 4 ^ j) H : ℝ) ≤
      b * (↑(2 * s * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    {α c : ℝ} (heq : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop]
      (fun n ↦ c * (n : ℝ) ^ α)) : α = 3 / 2 ∧ Real.sqrt s / 2 ≤ c ∧ c ≤ b := by
  apply rpow_parameters_of_normalized_bounds (by positivity) _ _ heq
  · intro a ha
    apply (tendsto_peak_sizes hs).frequently
    exact ((eventually_peak_lower H hs hfree ha).mono fun _ h ↦ h.le).frequently
  · apply (tendsto_peak_sizes (Nat.mul_pos (by decide : 0 < 2) hs)).frequently
    exact hmid.mono fun _ h ↦ (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr h

/-- A *uniform* strict gap below the peak coefficient on arbitrarily large
midpoints rules out a pure-power equivalent, for all real `α` and `c`. -/
theorem not_exists_power_of_midpoint_gap (hs : 0 < s)
    (hfree : ∀ j : ℕ, 0 < j → H.Free (affineBlow (GaloisField 2 j) s))
    {b : ℝ} (hb : b < Real.sqrt s / 2)
    (hmid : ∃ᶠ j : ℕ in atTop, (extremalNumber (2 * s * 4 ^ j) H : ℝ) ≤
      b * (↑(2 * s * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ¬ ∃ α c : ℝ, (fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop]
      (fun n ↦ c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, heq⟩
  obtain ⟨_, hl, hu⟩ := power_parameters_of_midpoint_upper H hs hfree hmid heq
  exact hb.not_ge (hl.trans hu)

/-- Conditional disproof in the `Fin q` formulation of Erdős 713(i). `H`
itself may be given on any finite vertex type. -/
theorem not_parts_i_of_midpoint_gap [Fintype V] (hbi : H.IsBipartite)
    (hedges : 2 ≤ H.edgeFinset.card) (hs : 0 < s)
    (hfree : ∀ j : ℕ, 0 < j → H.Free (affineBlow (GaloisField 2 j) s))
    {b : ℝ} (hb : b < Real.sqrt s / 2)
    (hmid : ∃ᶠ j : ℕ in atTop, (extremalNumber (2 * s * 4 ^ j) H : ℝ) ≤
      b * (↑(2 * s * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
        ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
          (fun n : ℕ ↦ (extremalNumber n G : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ α)) := by
  intro hall
  let e := Iso.map (Fintype.equivFin V) H
  obtain ⟨α, c, _, _, hG⟩ := hall _ _ (Colorable.of_hom e.symm.toHom hbi)
    (by convert! hedges.trans_eq e.card_edgeFinset_eq)
  apply not_exists_power_of_midpoint_gap H hs hfree hb hmid
  refine ⟨α, c, hG.congr_left <| .of_forall fun n ↦ ?_⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (extremalNumber_congr_right (n := n) e.symm)

end Wire713
