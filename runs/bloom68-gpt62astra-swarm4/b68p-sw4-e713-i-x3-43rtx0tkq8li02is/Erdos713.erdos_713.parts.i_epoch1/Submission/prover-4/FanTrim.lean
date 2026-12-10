import Submission.FanFree
import Submission.FanTrimThin

/-!
# Dense fan-free hosts with a square-root degree bound

The conjectural power law gives a hereditary envelope on *all* orders by
boundedness of a convergent sequence. At exponent `3/2`, cheaply trimming an
extremizer suffices. Above `3/2`, apply deterministic degree-budget thinning
with cap `⌈C √n⌉`; any fixed target coefficient can be reached in this case.
-/

namespace Erdos713.Fan
open SimpleGraph Filter Asymptotics
open scoped Topology

namespace Trim
variable {W : Type*} {F : SimpleGraph W} {α c : ℝ}

private theorem ratio_limit
    (he : (fun n : ℕ => (extremalNumber n F : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ => (extremalNumber n F : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c) := by
  apply (he.div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ α))).tendsto_nhds_iff.mpr
  apply Tendsto.congr' _ (tendsto_const_nhds (x := c))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (mul_div_cancel_right₀ c (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne').symm

/-- The implied constant controls every positive order, not just sufficiently large ones. -/
theorem power_envelope
    (he : (fun n : ℕ => (extremalNumber n F : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k → (extremalNumber k F : ℝ) ≤ A * (k : ℝ) ^ α := by
  obtain ⟨a, ha⟩ := (ratio_limit he).bddAbove_range
  refine ⟨max 1 a, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun k hk => ?_⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) α)).mp
    ((ha (Set.mem_range_self k)).trans (le_max_right ..))

open scoped Classical in
private theorem attain (hF : F ≠ ⊥) (n : ℕ) : ∃ Q : SimpleGraph (Fin n),
    F.Free Q ∧ Q.edgeFinset.card = extremalNumber n F := by
  obtain ⟨Q, dec, hQ⟩ := exists_isExtremal_free (V := Fin n) hF
  let : DecidableRel Q.Adj := dec
  obtain ⟨hq, h⟩ := isExtremal_free_iff.mp hQ
  rw [Fintype.card_fin] at h
  exact ⟨Q, hq, by convert! h⟩

open scoped Classical in
/-- Truncated extremizers at their natural degree scale. There is only an additive
`δ` loss in the coefficient of the power law. -/
theorem power_trim (hF : F ≠ ⊥) (hα : 1 < α) (hα₂ : α ≤ 2)
    (he : (fun n : ℕ => (extremalNumber n F : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), F.Free J ∧
      (∀ v, (J.degree v : ℝ) ≤ B * (n : ℝ) ^ (α - 1)) ∧
      (c - δ) * (n : ℝ) ^ α ≤ (J.edgeFinset.card : ℝ) := by
  obtain ⟨A, hA, henv⟩ := power_envelope he
  obtain ⟨B, hB, htrim⟩ := cheap_trim hα hα₂ hA (half_pos hδ) henv
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (ratio_limit he).eventually_const_lt (show c - δ / 2 < c by linarith)] with n hn hl
  have hlo := (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α)).mp hl.le
  obtain ⟨Q, hf, hQ⟩ := attain hF n
  obtain ⟨J, hJ, hcap, hcost⟩ := htrim hn Q hf
  rw [hQ] at hcost
  exact ⟨J, fun h => hf (h.trans (.of_le hJ)), hcap, by linarith⟩

open scoped Classical in
/-- Above exponent `3/2`, any fixed positive edge coefficient is achievable with
some fixed multiple of `√n` as the maximum degree. -/
theorem supercritical_trim (hF : F ≠ ⊥) (hc : 0 < c) (hα : 3 / 2 < α) (hα₂ : α ≤ 2)
    (he : (fun n : ℕ => (extremalNumber n F : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    {tgt : ℝ} (ht : 0 < tgt) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), F.Free J ∧
      (∀ v, (J.degree v : ℝ) ≤ D * Real.sqrt n) ∧
      tgt * (n : ℝ) * Real.sqrt n ≤ (2 : ℝ) * J.edgeFinset.card := by
  obtain ⟨B, hB, hreg⟩ := power_trim hF (by linarith) hα₂ he (half_pos hc)
  let C := (1 + 2 * B) * tgt / c
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C + 1, by positivity, ?_⟩
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 3 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hreg, eventually_gt_atTop (0 : ℕ), hg.eventually_ge_atTop (C + 1)] with n h hn hgrow
  obtain ⟨Q, hf, hdeg, heQ⟩ := h
  let L := ⌈C * Real.sqrt n⌉₊
  let p := (n : ℝ) ^ (α - 1)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < p := Real.rpow_pos_of_pos hnR _
  have hroot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hL : C * Real.sqrt n ≤ (L : ℝ) := Nat.le_ceil _
  have hL' : (L : ℝ) ≤ (C + 1) * Real.sqrt n := calc
    _ ≤ C * Real.sqrt n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith
  have hLp : (L : ℝ) ≤ p := hL'.trans <| calc
    _ ≤ (n : ℝ) ^ (α - 3 / 2) * Real.sqrt n := by gcongr
    _ = p := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR]; congr 1; ring
  have hpow : (n : ℝ) ^ α = n * p := by
    rw [show α = 1 + (α - 1) by ring, Real.rpow_add hnR, Real.rpow_one]
  obtain ⟨J, hJ, hjdeg, hjcost⟩ := thin Q L (Δ := B * p) (mul_pos hB hp).le hdeg
  refine ⟨J, fun h => hf (h.trans (.of_le hJ)), fun v => (Nat.cast_le.mpr (hjdeg v)).trans hL', ?_⟩
  have hhalf : tgt / 2 * n * Real.sqrt n ≤ (J.edgeFinset.card : ℝ) := by
    apply le_of_mul_le_mul_right (a := (1 + 2 * B) * p) _ (by positivity)
    calc
      _ = ((c - c / 2) * (n : ℝ) ^ α) * (C * Real.sqrt n) := by
        rw [hpow]; dsimp only [C]; field_simp; ring
      _ ≤ (Q.edgeFinset.card : ℝ) * L := mul_le_mul heQ hL (by positivity) (by positivity)
      _ ≤ _ := hjcost
      _ ≤ _ := by gcongr; linarith
  linarith

end Trim

open scoped Classical in
/-- The all-orders bounded-degree conclusion at one geometrically free parameter. -/
theorem conjecture_trim (H : FinConjecture) {r : ℕ} (hf : CoordinateFree r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), (G r).Free J ∧
      (∀ v, (J.degree v : ℝ) ≤ D * Real.sqrt n) ∧
      (1 - ε) * Real.sqrt (s r) * (n : ℝ) * Real.sqrt n ≤ (2 : ℝ) * J.edgeFinset.card := by
  have hr : 0 < s r := by unfold s; positivity
  have hs : 0 < Real.sqrt (s r) := by positivity
  have hF : G r ≠ ⊥ := edgeFinset_nonempty.mp (Finset.card_pos.mp (lt_of_lt_of_le
    (by decide : 0 < 2) (fan_two_edges r)))
  obtain ⟨α, c, hα, hc, he⟩ := fan_power_of_conjecture H r
  obtain ⟨hlo, hcrit⟩ := coordinate_peak hr hf hc he
  rcases hlo.eq_or_lt with h | h
  · subst α
    obtain ⟨B, hB, hreg⟩ := Trim.power_trim hF (by norm_num) hα.2.le he
      (show 0 < ε * Real.sqrt (s r) / 2 by positivity)
    refine ⟨B, hB, ?_⟩
    filter_upwards [hreg, eventually_gt_atTop (0 : ℕ)] with n hj hn
    obtain ⟨J, hJ, hdeg, heJ⟩ := hj
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hn),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hpow] at heJ
    refine ⟨J, hJ, fun v => ?_, ?_⟩
    · simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] using hdeg v
    · have hb := mul_le_mul_of_nonneg_right (hcrit rfl) (show 0 ≤ n * Real.sqrt n by positivity)
      linarith
  · obtain ⟨D, hD, hreg⟩ := Trim.supercritical_trim hF hc h hα.2.le he hs
    refine ⟨D, hD, ?_⟩
    filter_upwards [hreg] with n hj
    obtain ⟨J, hJ, hdeg, hedges⟩ := hj
    refine ⟨J, hJ, hdeg, le_trans ?_ hedges⟩
    calc
      _ ≤ 1 * Real.sqrt (s r) * (n : ℝ) * Real.sqrt n := by gcongr; linarith
      _ = _ := by rw [one_mul]

open scoped Classical in
/-- From the conjecture, dense bounded-degree fan-free hosts exist at every
sufficiently large host order, for each sufficiently large fan parameter. -/
theorem eventually_conjecture_trim (H : FinConjecture) :
    ∀ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), (G r).Free J ∧
        (∀ v, (J.degree v : ℝ) ≤ D * Real.sqrt n) ∧
        (1 - ε) * Real.sqrt (s r) * (n : ℝ) * Real.sqrt n ≤ (2 : ℝ) * J.edgeFinset.card :=
  eventually_coordinate_free.mono fun _ hf _ hε => conjecture_trim H hf hε

end Erdos713.Fan

