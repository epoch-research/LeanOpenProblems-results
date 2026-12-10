import Submission.Proof.CriticalTransfer
import Submission.Proof.EdgeDiscrete

/-! # Completing the square-root prefix on arbitrary interval lengths

At length `m` use the *real* common row level `X = √m` for every prime above
`⌊√m⌋₊`, even the largest. The main term then costs four primary units times
the reciprocal mass of the used tail. `Sharp.log_tail_cost` bounds this mass
after splitting at a cutoff depending only on the number of labels. The
additive row errors cost at most `1024 / log m` primary units in total.
-/

namespace Erdos970.Research.Brun.Edge.CubeTail
open Finset Filter Real
open scoped Topology
noncomputable section

/-- A budget of `x` distinct primes above `x` has vanishing reciprocal mass,
with no upper bound on the largest prime. -/
theorem eventually_tail_mass (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℕ in atTop,
    ∀ {t : Finset ℕ}, t.card ≤ x → (∀ p ∈ t, p.Prime ∧ x < p) →
      ∑ p ∈ t, (p : ℝ)⁻¹ ≤ ε := by
  have hlim : Tendsto (fun y : ℝ => (log y + (log 4 + 6)) / y) atTop (𝓝 0) := by
    simpa only [add_div, id_eq, add_zero] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      (tendsto_id.const_div_atTop (log 4 + 6))
  have hL : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(hlim.comp hL).eventually_lt_const hε, hL.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℕ)] with x hsmall hlog hx
  intro t ht hp
  have hx₀ : 0 < (x : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hx)
  have hlog₀ : 0 < log x := zero_lt_one.trans_le hlog
  have hr : t.card * log x / x ≤ log x := (div_le_iff₀ hx₀).mpr (by
    rw [mul_comm (log x)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hlog₀.le)
  have hb := log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le hlog hr)
  calc
    _ ≤ (log (log x) + (log 4 + 6)) / log x := by
      rw [le_div_iff₀ hlog₀, mul_comm]
      exact (Sharp.log_tail_cost hx hp).trans (add_le_add hb le_rfl)
    _ ≤ ε := hsmall.le

/-- Completion bound in primary units. Only the number of labels strictly
above the square-root prefix is restricted. No square-length or full-cover
hypothesis is needed in this finite comparison. -/
theorem sqrt_prefix_loss {m : ℕ} (hm : 1 < m) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ht : (P.filter (m.sqrt < ·)).card ≤ m.sqrt) (a : ℤ) :
    ((liv (Nat.primesLE ⌊sqrt (m : ℝ)⌋₊) 1 a m).card : ℝ) ≤ ((liv P 1 a m).card : ℝ) +
      (4 * (∑ p ∈ P.filter (m.sqrt < ·), (p : ℝ)⁻¹) + 1024 / log m) * primaryUnit m := by
  let x := sqrt (m : ℝ)
  let s := Nat.primesLE m.sqrt
  let t := P.filter (m.sqrt < ·)
  have hm' : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
  have hx : 1 < x := by simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one hm'
  have hfull : Nat.primesLE ⌊sqrt x⌋₊ ⊆ s := Nat.primesLE_mono
    ((Nat.floor_mono (sqrt_le_self_iff.mpr (Or.inr hx.le))).trans_eq nat_floor_real_sqrt_eq_nat_sqrt)
  have hdis : Disjoint s t := disjoint_left.mpr fun p hps hpt =>
    (not_lt_of_ge (Nat.mem_primesLE.mp hps).1) (mem_filter.mp hpt).2
  have hcap := Sharp.common_level_loss (fun _ => Nat.prime_of_mem_primesLE)
    (fun p hpt => hP p (mem_filter.mp hpt).1) hdis hx hfull a m
  have hsub : liv (s ∪ t) 1 a m ⊆ liv P 1 a m := by
    intro v hv
    obtain ⟨hI, hd, hav⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hI, hd, fun p hp => hav p ?_⟩
    by_cases hpx : p ≤ m.sqrt
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpx, hP p hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, lt_of_not_ge hpx⟩)
  have htX : (t.card : ℝ) ≤ x := (Nat.cast_le.mpr ht).trans nat_sqrt_le_real_sqrt
  rw [nat_floor_real_sqrt_eq_nat_sqrt]
  refine hcap.trans (add_le_add (Nat.cast_le.mpr (card_le_card hsub)) ?_)
  calc
    _ ≤ (2*m / log x) * (∑ p ∈ t, (p : ℝ)⁻¹) + x * (256*x / (log x)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right htX (by positivity [sqrt_nonneg (m : ℝ)]))
    _ = _ := by
      have hxx : x^2 = m := sq_sqrt m.cast_nonneg
      rw [show log x = log m / 2 from log_sqrt m.cast_nonneg, primaryUnit]
      field_simp [(log_pos hm').ne']
      nlinarith only [hxx]

/-- Uniform loss relative to any prime pool, at every sufficiently large
length. The threshold comes before the choice of the pool and the shift. -/
theorem sqrt_prefix_loss_uniform (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) → (P.filter (m.sqrt < ·)).card ≤ m.sqrt →
    ∀ a : ℤ, ((liv (Nat.primesLE ⌊sqrt (m : ℝ)⌋₊) 1 a m).card : ℝ) ≤
      ((liv P 1 a m).card : ℝ) + δ * primaryUnit (m : ℝ) := by
  have hx : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (b^2)).mono fun _ h => Nat.le_sqrt'.mpr h
  have hL : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_tail_mass (δ/8) (by positivity)),
    (hL.const_div_atTop 1024).eventually_lt_const (half_pos hδ),
    eventually_gt_atTop (1 : ℕ)] with m hmass hrow hm
  intro P hP ht a
  have he := hmass ht (fun p hp => ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hG : 0 ≤ primaryUnit m := div_nonneg m.cast_nonneg (log_pos (Nat.one_lt_cast.mpr hm)).le
  exact (sqrt_prefix_loss hm hP ht a).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [he, hrow]) hG))

private theorem liv_primeFactors_eq_empty {n m : ℕ} (hn : 0 < n) {a : ℤ}
    (hh : Sharp.Covered n a m) : liv n.primeFactors 1 a m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hI, -, hav⟩ := mem_filter.mp hv
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
  have hv' : (↑((v - a).toNat) : ℤ) = v - a := Int.toNat_of_nonneg (by omega)
  have hbad := hh (v - a).toNat (by omega)
  rw [hv', add_sub_cancel] at hbad
  obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  exact hav p (hp.mem_primeFactors hpn hn.ne') hd

/-- On a fully covered interval with at most `√m` prime factors in the
modulus, the full square-root prefix has `o(m / log m)` survivors. Uniform
in the modulus, the budget, and the starting integer, not just on squares. -/
theorem covered_sqrt_prefix_uniform (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    ∀ {k n : ℕ}, k ≤ m.sqrt → 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, Sharp.Covered n a m →
      ((liv (Nat.primesLE ⌊sqrt (m : ℝ)⌋₊) 1 a m).card : ℝ) ≤ δ * primaryUnit (m : ℝ) := by
  filter_upwards [sqrt_prefix_loss_uniform δ hδ] with m hm
  intro k n hk hn hc a hh
  have ht : (n.primeFactors.filter (m.sqrt < ·)).card ≤ m.sqrt :=
    (card_filter_le ..).trans (hc.trans hk)
  simpa only [liv_primeFactors_eq_empty hn hh, card_empty, Nat.cast_zero, zero_add] using
    hm (fun _ => Nat.prime_of_mem_primeFactors) ht a

end
end Erdos970.Research.Brun.Edge.CubeTail
